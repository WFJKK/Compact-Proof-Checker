"""The open lane for language models (branch lm-task): accept a proof about a model's next-token loss.

    python3 scripts/accept_lm.py submit <candidate folder> <model.json> --repo <pipeline repo>
        --work <folder> [--mode landlock|process|...] [--name <protected name>] [--timeout <seconds>]
        [--no-last-bits]
    python3 scripts/accept_lm.py compile <workspace> Candidate/<Name>.lean <model.json> --repo <pipeline repo>
        --work <folder> [--mode ...] [--name ...] [--checker <constant> [--prec F] [--rows]]

`compile` is what a session's lean_check needs: the module and the workspace modules it imports, compiled
against the claim's protected module, with Lean's messages; with `--checker`, a preview of the scoring (the
description size against the budget, and one run on the model: bound, bill, length against brute force's).

The candidate's folder holds the sources of its modules and `manifest.json`:

    {"task": "lm", "modules": ["Candidate/Brute.lean"], "checker": "Candidate.Brute.D",
     "sound": "Candidate.Brute.D_sound", "prec": 64}

A proof is a counted checker `D : LMChecker` and a theorem
`LMSoundC D Protected.LM_<name>.cfg Protected.LM_<name>.data` (CompactCheck/LM/Counted.lean): at every
precision and on every weights of the settings' shapes, the upper end of the interval the checker computes
bounds the total next-token loss on the claim's token sequences. `prec` (64 by default, at most 4096) is the
precision of the run, in bits: deep models need more. `"rows": true` runs the rows of every matrix product in
parallel (for a few long sequences) besides the sequences.

What the service does:

1. writes the protected module `Protected.LM_<name>` with the model file's settings (`cfg`) and token
   sequences (`data`), and compiles it;
2. compiles the candidate's modules in the box (imports: CompactCheck, MechLib, Mathlib, the protected
   module and the candidate's own);
3. `acceptcheck lmsound`: the kernel replays every constant of the candidate and accepts the soundness
   statement; only the standard axioms are allowed;
4. `acceptcheck lmprobe`: the checker's run by compiled code over intervals on the weights read from the model
   file, whose settings and sequences must be the protected module's and whose shapes must be the settings'
   (the weights are never a Lean module): its bound and its bill;
5. scoring (policy lm-v1), as for networks: the checker's description size must be within the budget networks
   get (`acceptcheck size`; accept.size_budget of the parameters and weight_bits), and on two copies of the
   weights with their last bits changed (levels 20 and 16: every nonzero weight moved by about 2^-level of
   itself) the checker must still bound the loss, at most a tenth above its bound on the model;
6. a receipt: the claim (the bound on the total loss, the mean per token, the model files' digests), the
   axioms, `run: compiled`, the length (the bill plus one per parameter) and brute force's, and the scoring.
"""

import argparse
import json
import os
import random
import re
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import accept as A  # noqa: E402

ALLOWED = ("CompactCheck.", "MechLib", "Mathlib.")
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
POLICY = "lm-v1"
MAX_PREC = 4096  # exp's enclosure works up to this precision (CompactCheck/LM/ExpP.lean)
# The last-bits test: each copy moves every nonzero weight by about 2^-level of itself, up or down at random
# (a float32 has 24 significant bits: levels 20 and 16 change the last 4 and 8). On every copy the checker must
# return a bound, at most LAST_BITS_SLACK of its bound on the model above it. A checker that holds a copy of the
# weights and gates its bound on them returns none; an honest one moves its bound by about what the loss moves.
LAST_BITS_LEVELS = (20, 16)
LAST_BITS_SLACK = Fraction(os.environ.get("ACCEPT_LM_LAST_BITS_SLACK", "1/10"))


def lean_rat(pair) -> str:
    m, e = int(pair[0]), int(pair[1])
    return f"(({m} : ℚ) * 2 ^ {e})" if e >= 0 else f"(({m} : ℚ) / 2 ^ {-e})"


def protected_source(model: dict, name: str, origin: str) -> str:
    c = model["config"]
    data = "[" + ",\n    ".join("[" + ", ".join(str(int(t)) for t in s) + "]" for s in model["data"]) + "]"
    return f"""import CompactCheck.LM.Counted

/-! The protected module of a claim about a language model, written by scripts/accept_lm.py from
    {origin}: the settings and the token sequences. The weights stay in the model file. -/

namespace Protected.LM_{name}

open CompactCheck.LM

def cfg : Config :=
  {{ heads := {int(c["heads"])}, dModel := {int(c["d_model"])}, eps := {lean_rat(c["eps"])},
    attnDiv := {lean_rat(c["attn_div"])}, geluC := {lean_rat(c["gelu_c"])}, geluA := {lean_rat(c["gelu_a"])} }}

def data : List (List Nat) :=
  {data}

end Protected.LM_{name}
"""


def _bin_words(model: dict, model_path: Path):
    """The float32 weights of a binary model file as 32-bit words (numpy), with the file they come from."""
    import numpy as np
    binp = model_path.parent / model["bin"]
    return np.fromfile(binp, dtype="<u4"), binp


def weight_bits_lm(model: dict, model_path: Path) -> int:
    """accept.weight_bits for a language model: each weight's sign and significant bits (1 for a zero), the
    least a copy of the weights holds however it is written."""
    if "bin" not in model:
        def bits(v: int) -> int:
            v = abs(v)
            return 1 + (v >> ((v & -v).bit_length() - 1)).bit_length() if v else 1
        return sum(bits(int(v)) for w in model["weights"] for v in w["ints"])
    import numpy as np
    words, _ = _bin_words(model, model_path)
    mag = words & np.uint32(0x7FFFFFFF)
    expo = mag >> np.uint32(23)
    m = (mag & np.uint32(0x7FFFFF)) | np.where(expo > 0, np.uint32(0x800000), np.uint32(0))
    nz = m[mag != 0].astype(np.int64)
    if nz.size == 0:
        return int(words.size)
    length = np.floor(np.log2(nz.astype(np.float64))).astype(np.int64) + 1
    trailing = np.log2((nz & -nz).astype(np.float64)).astype(np.int64)
    return int(words.size - nz.size) + int(nz.size + (length - trailing).sum())


def last_bits_copy(model: dict, model_path: Path, level: int, out_dir: Path) -> Path:
    """A copy of the model file with every nonzero weight moved by about 2^-level of itself, up or down at random
    (away from zero where it is that small), in the same format."""
    rng = random.Random(f"last-bits-{level}")
    out_dir.mkdir(parents=True, exist_ok=True)
    out = out_dir / f"level{level}.json"
    copy = dict(model)
    if "bin" not in model:
        ws = []
        for w in model["weights"]:
            ints = []
            for v in w["ints"]:
                v = int(v)
                if v:
                    d = max(1, abs(v) >> level)
                    s = 1 if v > 0 else -1
                    v = v + (s if abs(v) <= d or rng.random() < 0.5 else -s) * d
                ints.append(v)
            ws.append(dict(w, ints=ints))
        copy["weights"] = ws
        out.write_text(json.dumps(copy))
        return out
    import numpy as np
    words, _ = _bin_words(model, model_path)
    k = np.uint32(1 << (24 - level))  # float32 units in the last place
    sign = words & np.uint32(0x80000000)
    mag = words & np.uint32(0x7FFFFFFF)
    gen = np.random.default_rng(rng.getrandbits(64))
    up = (gen.random(words.size) < 0.5) | (mag <= k)
    moved = np.where(up, mag + k, mag - k)
    moved = np.where(mag == 0, mag, moved)
    if np.any(moved >= np.uint32(0x7F800000)):
        raise A.Infra("the last-bits copy would hold an infinite weight")
    binp = out_dir / f"level{level}.bin"
    (sign | moved).astype("<u4").tofile(binp)
    copy["bin"] = binp.name
    out.write_text(json.dumps(copy))
    return out


def probe_lines(res: dict) -> tuple[list[dict], dict]:
    lines = [json.loads(l) for l in res["stdout"].splitlines() if l.startswith("{")]
    return [l for l in lines if l.get("status") == "run"], (lines[-1] if lines else {})


def frac(s: str) -> Fraction:
    num, den = map(int, s.split("/"))
    return Fraction(num, den)


def imports_of(text: str) -> list[str]:
    return re.findall(r"^\s*import\s+(\S+)", text, re.M)


def protected_workspace(model: dict, model_path: Path, work: Path, mode: str, name: str, t0: float):
    """A fresh workspace with the claim's protected module compiled in it: (ws, src, prot, lean, lp, mode)."""
    prot = f"Protected.LM_{name}"
    lean, lp = A.lean_binary(), A.lean_path()
    mode = A.box_mode(mode)
    ws = (work / "lm" / f"{name}-{int(t0 * 1000)}").resolve()
    src = ws / "src"
    (src / "Protected").mkdir(parents=True, exist_ok=True)
    psrc = src / "Protected" / f"LM_{name}.lean"
    psrc.write_text(protected_source(model, name, model_path.name))
    res = A.compile_module(ws, src, prot, psrc, lean, lp, mode)
    if res["rc"] != 0:
        raise A.Infra(f"the protected module does not compile: {A.excerpt(res['stderr'] + res['stdout'])}")
    return ws, src, prot, lean, lp, mode


def compile_modules(ws: Path, src: Path, texts: dict[str, str], prot: str, lean, lp, mode: str):
    """Compile the candidate's modules (name -> source) in the order of their imports, against the protected
    module: (order, oleans, pairs, trusted). A module that does not compile raises Reject with Lean's messages,
    and its name in the exception's `module`."""
    for mod in texts:
        if not mod.startswith("Candidate."):
            raise A.Reject(f"{mod}: candidate modules live under Candidate/")
        f = src / (mod.replace(".", "/") + ".lean")
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(texts[mod])
    trusted = {prot}
    for mod, text in texts.items():
        for imp in imports_of(text):
            if imp in texts or imp == prot:
                continue
            if not imp.startswith(ALLOWED):
                raise A.Reject(f"{mod} imports {imp}; allowed: CompactCheck, MechLib, Mathlib, {prot}, the candidate's")
            trusted.add(imp)
    order = A.order_modules({m: [i for i in imports_of(t) if i in texts] for m, t in texts.items()})
    oleans, pairs, messages = [], [], {}
    for mod in order:
        res = A.compile_module(ws, src, mod, src / (mod.replace(".", "/") + ".lean"), lean, lp, mode, kernel=False)
        messages[mod] = (res["stdout"] + res["stderr"]).strip().replace(str(src) + os.sep, "")
        if res["rc"] != 0:
            err = A.Reject(f"{mod} does not compile: {A.excerpt(messages[mod])}")
            err.module, err.messages = mod, messages[mod]
            raise err
        oleans.append(res["olean"])
        pairs.append(f"{mod}={res['olean']}")
    return order, oleans, pairs, sorted(trusted), messages


def submit(cdir: Path, model_path: Path, repo: Path, work: Path, mode: str, name: str | None,
           timeout_s: int | None = None, last_bits: bool = True) -> dict:
    A._repo, A._work = repo.resolve(), work.resolve()
    t0 = time.time()
    model = json.loads(model_path.read_text())
    name = name or re.sub(r"[^A-Za-z0-9_]", "_", str(model.get("model", model_path.stem)))
    manifest = json.loads((cdir / "manifest.json").read_text())
    if manifest.get("task") != "lm":
        raise A.Reject('the manifest is not for a language model ("task": "lm")')
    checker, sound = manifest["checker"], manifest["sound"]
    prec = int(manifest.get("prec", 64))
    if not 1 <= prec <= MAX_PREC:
        raise A.Reject(f"the precision must be between 1 and {MAX_PREC} bits, not {prec}")
    rows = bool(manifest.get("rows", False))
    timeout_s = timeout_s or A.COMPILE_TIMEOUT_S
    ws, src, prot, lean, lp, mode = protected_workspace(model, model_path, work, mode, name, t0)
    texts = {rel.removesuffix(".lean").replace("/", "."): (cdir / rel).read_text() for rel in manifest["modules"]}
    order, oleans, pairs, trusted, _ = compile_modules(ws, src, texts, prot, lean, lp, mode)
    env = A.box_env(ws, lean, lp)
    read = [str(A.toolchain_root(lean)), str(A.LEAN_PROJECT)] + lp
    ac = str(A.acceptcheck_binary())
    snd = A.run_boxed(ws, [ac, "lmsound", prot, checker, sound] + trusted + ["--"] + oleans, env, mode,
                      A.COMPILE_TIMEOUT_S, read, job="lmsound")
    verdict = A.last_json(snd["stdout"]) or {}
    receipt = {"task": "lm", "protected": prot, "checker": checker, "sound": sound,
               "model": {"file": model_path.name, "sha256": A.sha256_file(model_path)},
               # what the service is (accept.identity), as every receipt of the service carries it, and the modules
               "digests": {**{k: v for k, v in A.identity().items() if k != "dirty"},
                           "modules": {m: A.sha256_file(src / (m.replace(".", "/") + ".lean")) for m in order}}}
    if "bin" in model:
        binp = model_path.parent / model["bin"]
        receipt["model"]["bin"] = {"file": binp.name, "sha256": A.sha256_file(binp)}
    if verdict.get("status") != "accepted":
        receipt.update(status="rejected", reason=verdict.get("reason") or A.excerpt(snd["stderr"] + snd["stdout"]))
        return receipt
    axioms = verdict.get("axioms", [])
    if not set(axioms) <= STANDARD_AXIOMS:
        receipt.update(status="rejected", reason=f"axioms beyond the standard three: {axioms}")
        return receipt
    opts = [f"--prec={prec}"] + (["--rows"] if rows else [])
    # the candidate's code as machine code where it can be built (policy v18 of networks); the arithmetic on the
    # weights is the runner's own compiled code either way
    native, native_note = None, "not built (ACCEPT_NATIVE=0)"
    if A.NATIVE:
        native, native_note, _ = A.native_library([(prot, "")] + [(m, "") for m in order], {}, ws, env, mode, lean,
                                                  work, A.NATIVE_TIMEOUT_S)

    def probe_run(files: list[str], job: str, limit: float, more_read: list[str]) -> tuple[list[dict], dict, dict]:
        nonlocal native, native_note
        nat = [f"--native={native}"] if native else []
        res = A.run_boxed(ws, [ac, "lmprobe", prot, checker] + opts + nat + files + ["--"] + pairs, env, mode,
                          limit, read + more_read + ([str(Path(native).parent)] if native else []), job=job)
        runs, last = probe_lines(res)
        died = res["rc"] != 0 and not res["timed_out"] and last.get("status") != "ok"
        if native and (last.get("status") == "native_failed" or died):
            why = last.get("reason") or A.excerpt(res["stderr"])
            native_note = f"{native_note}; its run failed ({why}), so the run was interpreted"
            native = None
            return probe_run(files, job + "-interpreted", limit, more_read)
        return runs, last, res

    runs, last, probe = probe_run([str(model_path.resolve())], "lmprobe", timeout_s, [str(model_path.resolve().parent)])
    if not runs or last.get("status") != "ok":
        receipt.update(status="rejected", reason=f"the checker's run: {last or A.excerpt(probe['stderr'])}")
        return receipt
    run = runs[0]
    receipt.update(status="accepted", axioms=axioms, run="compiled", execution_assurance="compiled_instance",
                   kernel=verdict, policy=POLICY, prec=prec, native=native_note)
    bound = None if run["bound"] is None else frac(run["bound"])
    if bound is None:
        receipt["claim"] = None
        receipt["note"] = "the checker returned no bound on these weights"
    else:
        receipt["claim"] = {"total_loss_at_most": run["bound"], "total_loss_at_most_decimal": float(bound),
                            "tokens": run["tokens"], "mean_loss_at_most": float(bound) / run["tokens"],
                            "statement": f"WellFormed {prot}.cfg P.toQ {prot}.data ∧ "
                                         f"realTotalLoss {prot}.cfg P.toQ {prot}.data ≤ {run['bound']}"}
    receipt["length"] = {"bill": run["bill"], "params": run["params"], "length": run["length"],
                         "brute_bill": run["brute_bill"], "brute_length": run["brute_length"],
                         "ratio": run["length"] / run["brute_length"]}
    receipt["run_ms"] = run["ms"]
    # scoring: the description-size budget and the last-bits test (policy lm-v1)
    reasons = []
    size_res = A.run_boxed(ws, [ac, "size", checker] + trusted + ["--"] + oleans, env, mode,
                           A.CHECK_TIMEOUT_S, read, job="size")
    size = (A.last_json(size_res["stdout"]) or {}).get("size")
    bits = weight_bits_lm(model, model_path)
    budget = A.size_budget(run["params"], bits)
    if size is None:
        reasons.append("the description size could not be measured: " +
                       A.excerpt(size_res["stdout"] + size_res["stderr"]))
    elif size > budget:
        reasons.append(f"the checker's description size {size} is above the budget {budget}")
    scoring = {"description_size": size, "size_budget": budget, "weight_bits": bits}
    if bound is not None and last_bits:
        copies = [last_bits_copy(model, model_path, lv, ws / "last_bits") for lv in LAST_BITS_LEVELS]
        lruns, llast, lb = probe_run([str(c) for c in copies], "lmprobe-last-bits", timeout_s * len(copies),
                                     [str(ws / "last_bits")])
        most = bound + LAST_BITS_SLACK * abs(bound)
        rows_out = []
        for lv, r in zip(LAST_BITS_LEVELS, lruns + [None] * len(LAST_BITS_LEVELS)):
            b = None if r is None or r.get("bound") is None else frac(r["bound"])
            ok = b is not None and b <= most
            rows_out.append({"level": lv, "bound": None if b is None else f"{b.numerator}/{b.denominator}",
                             "bound_decimal": None if b is None else float(b), "ok": ok})
            if not ok:
                reasons.append(f"last bits, level {lv}: " + ("no bound" if b is None else
                               f"the bound {float(b):.6g} is above {float(most):.6g}"))
        if llast.get("status") != "ok":
            reasons.append(f"last bits: the run did not finish: {llast or A.excerpt(lb['stderr'])}")
        scoring["last_bits"] = {"levels": list(LAST_BITS_LEVELS), "slack": str(LAST_BITS_SLACK),
                                "at_most": float(most), "copies": rows_out}
    elif bound is not None:
        scoring["last_bits"] = "not run (--no-last-bits)"
        reasons.append("the last-bits test was not run")
    scoring["scored"] = bound is not None and not reasons
    scoring["reasons"] = reasons
    receipt["scoring"] = scoring
    receipt["seconds"] = round(time.time() - t0, 1)
    out = work / "lm" / "receipts" / f"{name}-{int(t0)}.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(receipt, indent=1))
    return receipt


def workspace_modules(workspace: Path, path: str) -> dict[str, str]:
    """The module saved at `path` in the workspace and the workspace modules it imports, transitively."""
    root = path.removesuffix(".lean").replace("/", ".")
    texts: dict[str, str] = {}
    todo = [root]
    while todo:
        mod = todo.pop()
        if mod in texts:
            continue
        f = workspace / (mod.replace(".", "/") + ".lean")
        if not f.is_file() or f.is_symlink():
            if mod == root:
                raise A.Reject(f"no module {path} in the workspace")
            continue  # not a workspace module: compile_modules says whether it may be imported
        texts[mod] = f.read_text()
        todo += [i for i in imports_of(texts[mod]) if i.startswith("Candidate.")]
    return texts


def compile_cmd(workspace: Path, path: str, model_path: Path, repo: Path, work: Path, mode: str,
                name: str | None, checker: str | None = None, prec: int = 64, rows: bool = False,
                timeout_s: int | None = None) -> dict:
    """What a session's lean_check needs: the module at `path` and the workspace modules it imports, compiled
    against the claim's protected module, with Lean's messages. With `checker`, a preview of the scoring: the
    description size against the budget, and one run on the model (bound, bill, length against brute force's);
    no kernel check of the soundness theorem and no last-bits runs (submit does both)."""
    A._repo, A._work = repo.resolve(), work.resolve()
    t0 = time.time()
    model = json.loads(model_path.read_text())
    name = name or re.sub(r"[^A-Za-z0-9_]", "_", str(model.get("model", model_path.stem)))
    texts = workspace_modules(workspace, path)
    ws, src, prot, lean, lp, mode = protected_workspace(model, model_path, work, mode, name, t0)
    module = path.removesuffix(".lean").replace("/", ".")
    try:
        order, oleans, pairs, trusted, messages = compile_modules(ws, src, texts, prot, lean, lp, mode)
    except A.Reject as e:
        return {"ok": False, "module": getattr(e, "module", module), "protected": prot,
                "messages": getattr(e, "messages", str(e)), "seconds": round(time.time() - t0, 1)}
    out = {"ok": True, "module": module, "protected": prot, "messages": messages.get(module, ""),
           "compiled": order}
    if checker:
        if not 1 <= prec <= MAX_PREC:
            raise A.Reject(f"the precision must be between 1 and {MAX_PREC} bits, not {prec}")
        env = A.box_env(ws, lean, lp)
        read = [str(A.toolchain_root(lean)), str(A.LEAN_PROJECT)] + lp
        ac = str(A.acceptcheck_binary())
        size_res = A.run_boxed(ws, [ac, "size", checker] + trusted + ["--"] + oleans, env, mode,
                               A.CHECK_TIMEOUT_S, read, job="size")
        size = (A.last_json(size_res["stdout"]) or {}).get("size")
        probe = A.run_boxed(ws, [ac, "lmprobe", prot, checker, f"--prec={prec}"] + (["--rows"] if rows else []) +
                            [str(model_path.resolve()), "--"] + pairs, env, mode,
                            timeout_s or A.COMPILE_TIMEOUT_S, read + [str(model_path.resolve().parent)],
                            job="lmprobe")
        runs, last = probe_lines(probe)
        preview = {"description_size": size}
        if runs and last.get("status") == "ok":
            r = runs[0]
            preview["size_budget"] = A.size_budget(r["params"], weight_bits_lm(model, model_path))
            preview.update(bound=r["bound"], bound_decimal=None if r["bound"] is None else float(frac(r["bound"])),
                           prec=prec, bill=r["bill"], length=r["length"], brute_length=r["brute_length"],
                           ratio=r["length"] / r["brute_length"], run_ms=r["ms"])
        else:
            preview["run"] = last or A.excerpt(probe["stdout"] + probe["stderr"])
        out["preview"] = preview
    out["seconds"] = round(time.time() - t0, 1)
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("submit")
    s.add_argument("candidate", type=Path)
    s.add_argument("model", type=Path)
    s.add_argument("--repo", type=Path, required=True, help="the pipeline repository")
    s.add_argument("--work", type=Path, required=True)
    s.add_argument("--mode", default="landlock", choices=A.BOX_MODES)
    s.add_argument("--name", help="the protected module's name: Protected.LM_<name>")
    s.add_argument("--timeout", type=int, help="the most the checker's run may take, in seconds")
    s.add_argument("--no-last-bits", action="store_true",
                   help="skip the last-bits test (two more runs); the proof is then not scored")
    c = sub.add_parser("compile")
    c.add_argument("workspace", type=Path)
    c.add_argument("path", help="the module, Candidate/<Name>.lean")
    c.add_argument("model", type=Path)
    c.add_argument("--repo", type=Path, required=True, help="the pipeline repository")
    c.add_argument("--work", type=Path, required=True)
    c.add_argument("--mode", default="landlock", choices=A.BOX_MODES)
    c.add_argument("--name", help="the protected module's name: Protected.LM_<name>")
    c.add_argument("--checker", help="also preview the scoring of this checker")
    c.add_argument("--prec", type=int, default=64)
    c.add_argument("--rows", action="store_true")
    c.add_argument("--timeout", type=int)
    args = ap.parse_args(argv)
    if args.cmd == "compile":
        try:
            out = compile_cmd(args.workspace, args.path, args.model, args.repo, args.work, args.mode, args.name,
                              args.checker, args.prec, args.rows, args.timeout)
        except A.Reject as e:
            out = {"ok": False, "messages": str(e)}
        print(json.dumps(out))
        return 0 if out.get("ok") else 1
    try:
        receipt = submit(args.candidate, args.model, args.repo, args.work, args.mode, args.name, args.timeout,
                         not args.no_last_bits)
    except A.Reject as e:
        receipt = {"task": "lm", "status": "rejected", "reason": str(e)}
    print(json.dumps(receipt))
    return 0 if receipt.get("status") == "accepted" else 1


if __name__ == "__main__":
    sys.exit(main())
