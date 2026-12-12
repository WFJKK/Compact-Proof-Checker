"""The open lane for language models (branch lm-task): accept a proof about a model's next-token loss.

    python3 scripts/accept_lm.py submit <candidate folder> <model.json> --repo <pipeline repo>
        --work <folder> [--mode landlock|process|...] [--name <protected name>]

The candidate's folder holds the sources of its modules and `manifest.json`:

    {"task": "lm", "modules": ["Candidate/Brute.lean"], "checker": "Candidate.Brute.D",
     "sound": "Candidate.Brute.D_sound"}

A proof is a checker `D : PParams → Option ℚ` and a theorem
`LMSound D Protected.LM_<name>.cfg Protected.LM_<name>.data` (CompactCheck/LM/Claim.lean): for every
weights, a bound the checker returns bounds the total next-token loss on the claim's token sequences.

What the service does:

1. writes the protected module `Protected.LM_<name>` with the model file's settings (`cfg`) and token
   sequences (`data`), and compiles it;
2. compiles the candidate's modules in the box (imports: CompactCheck, MechLib, Mathlib, the protected
   module and the candidate's own);
3. `acceptcheck lmsound`: the kernel replays every constant of the candidate and accepts the soundness
   statement; only the standard axioms are allowed;
4. `acceptcheck lmprobe`: the checker's run by compiled code on the weights read from the model file,
   whose settings and sequences must be the protected module's (the weights are never a Lean module);
5. a receipt: the claim (the bound on the total loss, the mean per token, the model files' digests), the
   axioms, `run: compiled`, and brute force's length. The checker's own bill is not counted yet: there is no
   counted language for language models.
"""

import argparse
import json
import re
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import accept as A  # noqa: E402

ALLOWED = ("CompactCheck.", "MechLib", "Mathlib.")
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def lean_rat(pair) -> str:
    m, e = int(pair[0]), int(pair[1])
    return f"(({m} : ℚ) * 2 ^ {e})" if e >= 0 else f"(({m} : ℚ) / 2 ^ {-e})"


def protected_source(model: dict, name: str, origin: str) -> str:
    c = model["config"]
    data = "[" + ",\n    ".join("[" + ", ".join(str(int(t)) for t in s) + "]" for s in model["data"]) + "]"
    return f"""import CompactCheck.LM.Claim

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


def imports_of(text: str) -> list[str]:
    return re.findall(r"^\s*import\s+(\S+)", text, re.M)


def submit(cdir: Path, model_path: Path, repo: Path, work: Path, mode: str, name: str | None) -> dict:
    A._repo, A._work = repo.resolve(), work.resolve()
    t0 = time.time()
    model = json.loads(model_path.read_text())
    name = name or re.sub(r"[^A-Za-z0-9_]", "_", str(model.get("model", model_path.stem)))
    prot = f"Protected.LM_{name}"
    manifest = json.loads((cdir / "manifest.json").read_text())
    if manifest.get("task") != "lm":
        raise A.Reject('the manifest is not for a language model ("task": "lm")')
    checker, sound = manifest["checker"], manifest["sound"]
    lean, lp = A.lean_binary(), A.lean_path()
    mode = A.box_mode(mode)
    ws = (work / "lm" / f"{name}-{int(t0)}").resolve()
    src = ws / "src"
    (src / "Protected").mkdir(parents=True, exist_ok=True)
    psrc = src / "Protected" / f"LM_{name}.lean"
    psrc.write_text(protected_source(model, name, model_path.name))
    res = A.compile_module(ws, src, prot, psrc, lean, lp, mode)
    if res["rc"] != 0:
        raise A.Infra(f"the protected module does not compile: {A.excerpt(res['stderr'] + res['stdout'])}")
    # the candidate's modules, in the order of their imports
    texts: dict[str, str] = {}
    for rel in manifest["modules"]:
        text = (cdir / rel).read_text()
        mod = rel.removesuffix(".lean").replace("/", ".")
        if not mod.startswith("Candidate."):
            raise A.Reject(f"{rel}: candidate modules live under Candidate/")
        (src / rel).parent.mkdir(parents=True, exist_ok=True)
        (src / rel).write_text(text)
        texts[mod] = text
    trusted = {prot}
    for mod, text in texts.items():
        for imp in imports_of(text):
            if imp in texts or imp == prot:
                continue
            if not imp.startswith(ALLOWED):
                raise A.Reject(f"{mod} imports {imp}; allowed: CompactCheck, MechLib, Mathlib, {prot}, the candidate's")
            trusted.add(imp)
    order = A.order_modules({m: [i for i in imports_of(t) if i in texts] for m, t in texts.items()})
    oleans, pairs = [], []
    for mod in order:
        res = A.compile_module(ws, src, mod, src / (mod.replace(".", "/") + ".lean"), lean, lp, mode, kernel=False)
        if res["rc"] != 0:
            raise A.Reject(f"{mod} does not compile: {A.excerpt(res['stderr'] + res['stdout'])}")
        oleans.append(res["olean"])
        pairs.append(f"{mod}={res['olean']}")
    env = A.box_env(ws, lean, lp)
    read = [str(A.toolchain_root(lean)), str(A.LEAN_PROJECT)] + lp
    ac = str(A.acceptcheck_binary())
    snd = A.run_boxed(ws, [ac, "lmsound", prot, checker, sound] + sorted(trusted) + ["--"] + oleans, env, mode,
                      A.COMPILE_TIMEOUT_S, read, job="lmsound")
    verdict = A.last_json(snd["stdout"]) or {}
    receipt = {"task": "lm", "protected": prot, "checker": checker, "sound": sound,
               "model": {"file": model_path.name, "sha256": A.sha256_file(model_path)}}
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
    probe = A.run_boxed(ws, [ac, "lmprobe", prot, checker, str(model_path.resolve()), "--"] + pairs, env, mode,
                        A.COMPILE_TIMEOUT_S, read + [str(model_path.resolve().parent)], job="lmprobe")
    lines = [json.loads(l) for l in probe["stdout"].splitlines() if l.startswith("{")]
    runs = [l for l in lines if l.get("status") == "run"]
    last = lines[-1] if lines else {}
    if not runs or last.get("status") != "ok":
        receipt.update(status="rejected", reason=f"the checker's run: {last or A.excerpt(probe['stderr'])}")
        return receipt
    run = runs[0]
    receipt.update(status="accepted", axioms=axioms, run="compiled", execution_assurance="compiled_instance",
                   kernel=verdict)
    if run["bound"] is None:
        receipt["claim"] = None
        receipt["note"] = "the checker returned no bound on these weights"
    else:
        num, den = map(int, run["bound"].split("/"))
        receipt["claim"] = {"total_loss_at_most": run["bound"], "total_loss_at_most_decimal": num / den,
                            "tokens": run["tokens"], "mean_loss_at_most": num / den / run["tokens"],
                            "statement": f"WellFormed {prot}.cfg P.toQ {prot}.data ∧ "
                                         f"realTotalLoss {prot}.cfg P.toQ {prot}.data ≤ {run['bound']}"}
    receipt.update(params=run["params"], brute_length=run["brute_length"], run_ms=run["ms"],
                   bill="not counted: there is no counted language for language models yet",
                   seconds=round(time.time() - t0, 1))
    out = work / "lm" / "receipts" / f"{name}-{int(t0)}.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(receipt, indent=1))
    return receipt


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
    args = ap.parse_args(argv)
    try:
        receipt = submit(args.candidate, args.model, args.repo, args.work, args.mode, args.name)
    except A.Reject as e:
        receipt = {"task": "lm", "status": "rejected", "reason": str(e)}
    print(json.dumps(receipt))
    return 0 if receipt.get("status") == "accepted" else 1


if __name__ == "__main__":
    sys.exit(main())
