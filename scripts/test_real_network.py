"""Tests of networks on real inputs through the acceptance service (policy v20, second part; docs/REAL_INPUTS.md):
the export, the protected modules and their check with the table's test, the statement asked of a checker, the
compiled run, the last-bits copies, and every refusal that is particular to such a network.

Since policy v21 the rule for one cell is a maximum-knowledge rule. Most candidates here are built from the
example that calls it (rnn_real_tiny_run), so this file's `submit` asks for that condition unless told otherwise;
the tests at the end are about what a minimal-knowledge checker has instead: the worked example without the rule,
and arithmetic on ranges.

    python3 -m pytest scripts/test_real_network.py -v

Needs what scripts/test_accept.py needs (the Lean project built, `lake build acceptcheck`, the pipeline repository
next to this one or COMPACT_PROOF_REPO), and the library's real-input modules built (`lake build
CompactCheck.SpecReal`). The networks are the pipeline's tests/rnn2nd_real_tiny (3 numbers in 8 bins, 512 cells,
ARC's untrained networks) and tests/rnn2nd_real3 (ARC's trained 3-number network, 1,024 bins).
"""

from __future__ import annotations

import itertools
import json
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
sys.path.insert(0, str(HERE))

import make_protected  # noqa: E402
from test_accept import REPO  # noqa: E402
from test_accept import submit as submit_as  # noqa: E402

EXAMPLE = PROJECT / "examples" / "open_lane" / "rnn_real_tiny_run"
START = PROJECT / "examples" / "open_lane" / "rnn_real_tiny_start"  # the worked example without the rule
TINY, TINY_NET = "tests/rnn2nd_real_tiny", "rnn2nd_real_tiny-k8-s0"
REAL3, REAL3_NET = "tests/rnn2nd_real3", "rnn2nd_real3-k1024-s0"
LEAF = 2 * (3 * 4 + 3 * 4 + 2 * 4 * 4 + 3 * 4 + 2 * 4) + 2  # the rule for one cell on 3 numbers and 4 units: 154

pytestmark = pytest.mark.skipif(not (REPO / TINY).is_dir(), reason="the pipeline has no networks on real inputs here")


@pytest.fixture(scope="module")
def work(tmp_path_factory):
    return tmp_path_factory.mktemp("real-work")


def submit(candidate: Path, work: Path, **kw) -> dict:
    """Submit in the maximum-knowledge condition, where the rule for one cell is an operation (policy v21)."""
    kw.setdefault("knowledge", "maximum")
    return submit_as(candidate, work, **kw)


def export(model: str, network: str, out: Path) -> dict:
    r = subprocess.run([sys.executable, "-B", str(HERE / "export_network.py"), str(REPO), model, network, str(out)],
                       capture_output=True, text=True, timeout=900)
    assert r.returncode == 0, r.stderr + r.stdout
    return json.loads(out.read_text())


def variant(tmp_path: Path, name: str, source: str | None = None, manifest: dict | None = None) -> Path:
    d = tmp_path / name
    shutil.copytree(EXAMPLE, d)
    m = json.loads((d / "manifest.json").read_text())
    m.update(manifest or {}, candidate_id=name)
    (d / "manifest.json").write_text(json.dumps(m))
    if source is not None:
        (d / "Candidate" / "RnnRealTinyRun.lean").write_text(source)
    return d


SOURCE = (EXAMPLE / "Candidate" / "RnnRealTinyRun.lean").read_text()


# ---- the rule for one cell, in float64, written apart from Lean's -----------------------------------------------
def cell_label(c: tuple) -> int | None:
    n = len(c)
    for b in range(n):
        for a in range(n):
            if a != b and c[b] < c[a] and all(p in (a, b) or c[p] < c[b] for p in range(n)):
                return b
    return None


def float_verdicts(net: dict) -> dict:
    """Each cell's verdict (None: refused without a run) and its margin, by interval arithmetic through the
    recurrence in float64 from the cell's box of the table's bounds."""
    w = {x["name"]: np.array([float(Fraction(m) * Fraction(2) ** x["exp"]) for m in x["ints"]]).reshape(x["shape"])
         for x in net["weights"]}
    a, R, U, lo_t, hi_t = w["input"], w["recurrent"], w["readout"], w["bin_lo"], w["bin_hi"]
    K, n = net["bins"], net["graph"]["positions"]
    Rp, Rn, Up, Un = np.maximum(R, 0), np.minimum(R, 0), np.maximum(U, 0), np.minimum(U, 0)
    out = {}
    for c in itertools.product(range(K), repeat=n):
        lab = cell_label(c)
        if lab is None or min(c) == 0 or max(c) == K - 1:
            out[c] = (None, 0.0)
            continue
        lo, hi = [lo_t[j - 1] for j in c], [hi_t[j] for j in c]
        hl, hh = np.minimum(lo[0] * a, hi[0] * a), np.maximum(lo[0] * a, hi[0] * a)
        hl, hh = np.maximum(hl, 0), np.maximum(hh, 0)
        for t in range(1, n):
            ml, mh = np.minimum(lo[t] * a, hi[t] * a), np.maximum(lo[t] * a, hi[t] * a)
            hl, hh = np.maximum(ml + hl @ Rp.T + hh @ Rn.T, 0), np.maximum(mh + hh @ Rp.T + hl @ Rn.T, 0)
        Ll, Lh = hl @ Up.T + hh @ Un.T, hh @ Up.T + hl @ Un.T
        margin = min(Ll[lab] - Lh[o] for o in range(n) if o != lab)
        out[c] = (bool(margin > 0), float(margin))  # Python's bool: the counts below test `is True`
    return out


# ---- the export ------------------------------------------------------------------------------------------------
def test_a_real_network_is_exported_with_its_bins_table_and_real_task(tmp_path):
    net = export(TINY, TINY_NET, tmp_path / "tiny.json")
    assert net["inputs"] == "real" and net["bins"] == 8 and net["task"] == "second_argmax_real" and net["general"]
    g = net["graph"]
    assert g["positions"] == 3 and g["values"] == 1 and g["nodes"][0]["op"] == "input"
    names = {w["name"]: w for w in net["weights"]}
    assert set(names) == {"input", "recurrent", "readout", "bin_lo", "bin_hi"}
    assert names["bin_lo"]["shape"] == [7] and names["bin_hi"]["shape"] == [7]
    import normal_table

    lo, hi = normal_table.table(8)
    assert [Fraction(m) * Fraction(2) ** names["bin_lo"]["exp"] for m in names["bin_lo"]["ints"]] == lo
    assert [Fraction(m) * Fraction(2) ** names["bin_hi"]["exp"] for m in names["bin_hi"]["ints"]] == hi
    assert not any(n["op"] == "param" and n["weight"] in ("bin_lo", "bin_hi") for n in g["nodes"])


def test_the_exported_graph_is_the_one_the_library_tests_were_written_against(tmp_path):
    """scripts/gen_real_network.py wrote ARC's 3-number network on real inputs by hand (the first part); the
    exporter traces the same graph from the pipeline's model folder."""
    import gen_real_network

    net = export(REAL3, REAL3_NET, tmp_path / "real3.json")
    nodes = [{k: v for k, v in n.items() if k != "name"} for n in net["graph"]["nodes"]]
    assert nodes == gen_real_network.NODES and net["graph"]["output"] == len(nodes) - 1


def test_the_protected_modules_of_a_real_network_claim_a_bound_on_the_probability(tmp_path):
    net = export(TINY, TINY_NET, tmp_path / "tiny.json")
    parts = make_protected.render_all(net, 7)
    (_, network_src), (name, claim_src) = parts[0], parts[-1]
    assert "def task : RTask := secondArgmaxRealTask 3 8" in network_src and "import CompactCheck.SpecReal" in network_src
    assert "def Target : Prop := CellsBound claimedCount graph weights task" in claim_src
    with pytest.raises(make_protected.ProtectedError):
        make_protected.render_all(net, 8 ** 3 + 1)  # more cells than there are
    with pytest.raises(make_protected.ProtectedError):
        make_protected.render_all({**net, "inputs": "complex"}, 1)


# ---- through the service ---------------------------------------------------------------------------------------
def test_the_worked_example_is_accepted_and_counts_the_cells_the_rule_accepts(work):
    r = submit(EXAMPLE, work)
    assert r["status"] == "accepted", r["reason"]
    assert r["inputs"] == "real" and r["bins"] == 8 and r["domain_size"] == 512
    assert r["axioms"] and set(r["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    protected = next(s for s in r["steps"] if s["step"] == "protected")
    assert protected["table"] is True
    net = export(TINY, TINY_NET, work / "tiny-again.json")
    verdicts = float_verdicts(net)
    run = sum(v is not None for v, _ in verdicts.values())
    accepted = sum(v is True for v, _ in verdicts.values())
    borderline = sum(1 for v, m in verdicts.values() if v is not None and abs(m) < 1e-9)
    assert abs(r["certified_count"] - accepted) <= borderline and r["certified_count"] > 0
    s = r["scoring"]
    assert s["status"] == "scored", s
    assert s["bill"] == LEAF * run and s["extract"] == 32 + 2 * 7 and s["length"] == s["bill"] + s["extract"]
    assert s["last_bits"]["passed"] is True
    assert r["execution_assurance"] == "compiled_instance" and r["policy_version"] == "open-lane-policy-v25"


def test_a_table_that_fails_the_test_certifies_nothing(work, tmp_path, monkeypatch):
    """A network whose table does not bound the cut points (here every bound moved to the next float32 inward,
    so some cut point lies outside its bounds) passes the protected check as the file it is, but the service
    refuses a count on it."""
    import accept

    monkeypatch.setattr(accept, "_repo", REPO)  # the box comes from the pipeline's core.sandbox
    net = export(TINY, TINY_NET, tmp_path / "tiny.json")
    for w in net["weights"]:
        if w["name"] == "bin_lo":
            w["ints"] = [m + (1 << max(0, -w["exp"] - 10)) for m in w["ints"]]  # each lower bound up by 2^-10
    bad = tmp_path / "bad.json"
    bad.write_text(json.dumps(net))
    lean, lp = accept.lean_binary(), accept.lean_path()
    prot = accept.build_protected(bad, 0, work / "bad-table", lean, lp, accept.box_mode("hardened"))
    assert prot["inputs"] == "real" and prot["table"] is False
    good = accept.build_protected(tmp_path / "tiny.json", 0, work / "good-table", lean, lp, accept.box_mode("hardened"))
    assert good["table"] is True and good["domain"] == 512


def test_a_proof_whose_instance_the_kernel_would_check_is_not_supported_on_real_inputs(work, tmp_path):
    d = variant(tmp_path, "real-kernel", manifest={"scored": {"run": "kernel", "checker": "Candidate.RnnRealTinyRun.D",
                                                              "sound": "Candidate.RnnRealTinyRun.D_sound",
                                                              "instance": "Candidate.RnnRealTinyRun.D_sound",
                                                              "claimed_bill": 1, "certificate": []},
                                                   "claimed_count": 0, "theorem": "Candidate.RnnRealTinyRun.D_sound"})
    r = submit(d, work)
    assert r["status"] == "unsupported" and "scored.run compiled" in r["reason"]


def test_the_statement_on_tokens_is_not_the_statement_on_real_inputs(work, tmp_path):
    """A checker on a network on real inputs is asked for soundness under the table, with CellsBound: a theorem
    of the tokens' shape does not match it. With scored.run compiled the soundness theorem is the submission's
    theorem, so the submission is rejected, and the reason shows the statement asked for."""
    src = SOURCE.replace("""theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    QuantileBounds task.bins w →
    CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task := by
  intro w c n cost hq h
  apply cellsBound_of_le hq
  unfold numCellsRight
  rw [CostM.exec, D] at h
  exact countCells_le ⟨w, c⟩ (allInputs task.space) [] n cost h""", """theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCellsRight graph w task := by
  intro w c n cost h
  unfold numCellsRight
  rw [CostM.exec, D] at h
  exact countCells_le ⟨w, c⟩ (allInputs task.space) [] n cost h""")
    assert src != SOURCE
    r = submit(variant(tmp_path, "real-wrong-statement", src), work)
    assert r["status"] == "rejected" and "declaration type mismatch" in r["reason"], r
    asked = r["reason"].split("expected to have type", 1)[1]
    assert "CompactCheck.QuantileBounds" in asked and "CompactCheck.CellsBound n" in asked


WRONG = PROJECT / "examples" / "open_lane" / "rnn_real_tiny_wrong"


def test_a_proof_of_wrong_cells_is_asked_for_WrongCellsBound(work, tmp_path):
    """Policy v25: on a network on real inputs `"claim": "wrong"` asks the kernel for the real statement with
    `WrongCellsBound` (SpecWrongReal.lean) in the place of `CellsBound`, under the same table: the count of the
    service's run is a number of cells wrong at every point, and the probability of a correct answer is at most
    1 - count / 8 ^ 3. examples/open_lane/rnn_real_tiny_wrong counts none: accepted and scored like any proof, in
    the minimal-knowledge condition of an agent's run. A proof of right cells is not one of wrong cells, nor the
    other way round, and the reason of a mismatch shows the statement asked for."""
    r = submit(WRONG, work, knowledge="minimal")
    assert r["status"] == "accepted" and r["claim"] == "wrong" and r["certified_count"] == 0, r["reason"]
    assert r["run"] == "compiled" and r["scoring"]["status"] == "scored"
    assert set(r["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    assert r["policy_version"] == "open-lane-policy-v25"
    # the worked example's soundness theorem is about CellsBound: not what a proof of wrong cells must prove
    importing = SOURCE.replace("import CompactCheck.SpecReal\n", "import CompactCheck.SpecReal\nimport CompactCheck.SpecWrongReal\n")
    assert importing != SOURCE
    right_as_wrong = submit(variant(tmp_path, "real-right-as-wrong", importing, manifest={"scored": {
        "run": "compiled", "claim": "wrong", "checker": "Candidate.RnnRealTinyRun.D",
        "sound": "Candidate.RnnRealTinyRun.D_sound", "certificate": []}}), work)
    assert right_as_wrong["status"] == "rejected" and right_as_wrong["certified_count"] is None
    assert "CompactCheck.WrongCellsBound n" in right_as_wrong["reason"].split("expected to have type", 1)[1]
    # and this example's is about WrongCellsBound: not what a proof of right cells must prove
    d = tmp_path / "real-wrong-as-right"
    shutil.copytree(WRONG, d)
    m = json.loads((d / "manifest.json").read_text())
    m.update(candidate_id="real-wrong-as-right")
    m["scored"]["claim"] = "right"
    (d / "manifest.json").write_text(json.dumps(m))
    wrong_as_right = submit(d, work, knowledge="minimal")
    assert wrong_as_right["status"] == "rejected" and wrong_as_right["certified_count"] is None
    # a candidate that does not import the statement's module is told which to import
    d = tmp_path / "real-wrong-no-import"
    shutil.copytree(EXAMPLE, d)
    m = json.loads((d / "manifest.json").read_text())
    m.update(candidate_id="real-wrong-no-import")
    m["scored"]["claim"] = "wrong"
    (d / "manifest.json").write_text(json.dumps(m))
    no_import = submit(d, work)
    assert no_import["status"] == "rejected" and "import CompactCheck.SpecWrongReal" in no_import["reason"]


PLANNED = """import Protected.N_rnn2nd_real_tiny_k8_s0
import CompactCheck.SpecReal
import CompactCheck.CellRule
import CompactCheck.CountedOps

namespace Candidate.RnnRealTinyPlanned

open CompactCheck Protected.N_rnn2nd_real_tiny_k8_s0

def countCells (I : Interp) (g : Graph) (task : RTask) : List Input → I.M I.N
  | [] => pure I.nzero
  | x :: xs => do
    let ok ← I.rcell g task x
    let n ← countCells I g task xs
    pure (I.nadd (I.countB ok) n)

/-- The cells whose first bin the plan lists. -/
def chosen (p : List Nat) : List Input := (allInputs task.space).filter fun c => p.contains (c.headD 0)

/-- The planned checker: the cells the plan chooses. -/
def D : List Nat → Checker := fun p I => countCells I graph task (chosen p)

open Classical in
theorem countCells_le (env : Env) : ∀ (xs : List Input) (c : Cost) (n : Nat) (c' : Cost),
    (countCells Interp.counting graph task xs).run env c = some (n, c') →
    n ≤ xs.countP (fun x => decide (CellRight graph env.weights task x))
  | [], c, n, c', h => by
    simp only [countCells, CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | x :: xs, c, n, c', h => by
    simp only [countCells, CostM.run_bind] at h
    split at h
    · rename_i ok c1 hs
      split at h
      · rename_i m c2 hm
        have ih := countCells_le env xs c1 m c2 hm
        rw [List.countP_cons]
        simp only [CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
        cases ok with
        | false => simp only [Bool.cond_false, Nat.add_eq] at h; omega
        | true =>
          have hc : CellRight graph env.weights task x := CostM.rcell_cellRight hs
          simp only [Bool.cond_true, Nat.add_eq] at h
          simp only [hc, decide_true, ite_true]
          omega
      · cases h
    · cases h

/-- Sound for every plan and every weights with a right table. -/
theorem D_sound : ∀ (p : List Nat) (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    QuantileBounds task.bins w →
    CostM.exec (D p Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task := by
  intro p w c n cost hq h
  apply cellsBound_of_le hq
  unfold numCellsRight
  rw [CostM.exec, D] at h
  exact Nat.le_trans (countCells_le ⟨w, c⟩ (chosen p) [] n cost h) List.filter_sublist.countP_le

end Candidate.RnnRealTinyPlanned
"""


def test_a_planned_checker_on_a_real_network_is_sound_for_every_plan_and_run_on_its_plan(work, tmp_path):
    """The planned statement on real inputs (soundTypeRealPlanned): soundness for every plan and every weights
    with a right table. The plan lists first bins, [2, 3, 4, 5], which hold every cell the rule accepts: the
    compiled run counts all 16 and is billed for the cells of those first bins that the rule runs on."""
    net = export(TINY, TINY_NET, tmp_path / "tiny.json")
    verdicts = float_verdicts(net)
    plan = [2, 3, 4, 5]
    assert all(c[0] in plan for c, (v, _) in verdicts.items() if v is True)
    run = sum(1 for c, (v, _) in verdicts.items() if c[0] in plan and v is not None)
    d = tmp_path / "real-planned"
    (d / "Candidate").mkdir(parents=True)
    (d / "Candidate" / "RnnRealTinyPlanned.lean").write_text(PLANNED)
    (d / "manifest.json").write_text(json.dumps({
        "schema": "open-lane-candidate-v1", "candidate_id": "real-planned", "model": TINY, "network": TINY_NET,
        "modules": ["Candidate/RnnRealTinyPlanned.lean"],
        "scored": {"run": "compiled", "checker": "Candidate.RnnRealTinyPlanned.D",
                   "sound": "Candidate.RnnRealTinyPlanned.D_sound", "certificate": [], "plan": plan}}))
    r = submit(d, work)
    assert r["status"] == "accepted", r["reason"]
    assert r["certified_count"] == 16 and r["scoring"]["status"] == "scored", r["scoring"]
    assert r["scoring"]["bill"] == run * LEAF and run < 120
    assert r["scoring"]["last_bits"]["passed"] is True


def test_an_unproved_soundness_is_rejected(work, tmp_path):
    src = SOURCE.replace("""  intro w c n cost hq h
  apply cellsBound_of_le hq""", """  intro w c n cost hq h
  sorry
  apply cellsBound_of_le hq""")
    assert src != SOURCE
    r = submit(variant(tmp_path, "real-sorry", src), work)
    assert r["status"] == "rejected"


def test_a_lemma_about_a_real_network_is_accepted(work, tmp_path):
    src = """import Protected.N_rnn2nd_real_tiny_k8_s0
import CompactCheck.SpecReal

namespace Candidate.RealLemma

open CompactCheck Protected.N_rnn2nd_real_tiny_k8_s0

theorem bound_zero : CellsBound 0 graph weights task := by
  unfold CellsBound
  simp

end Candidate.RealLemma
"""
    d = tmp_path / "real-lemma"
    (d / "Candidate").mkdir(parents=True)
    (d / "Candidate" / "RealLemma.lean").write_text(src)
    (d / "manifest.json").write_text(json.dumps({"schema": "open-lane-candidate-v1", "candidate_id": "real-lemma",
                                                 "model": TINY, "network": TINY_NET, "kind": "auxiliary",
                                                 "theorem": "Candidate.RealLemma.bound_zero",
                                                 "modules": ["Candidate/RealLemma.lean"]}))
    r = submit(d, work)
    assert r["status"] == "accepted", r["reason"]
    assert (r.get("statement") or "").startswith("CompactCheck.CellsBound (OfNat.ofNat.{0} Nat 0 ")


def test_the_last_bits_copies_keep_the_table(tmp_path):
    import accept

    net = export(TINY, TINY_NET, tmp_path / "tiny.json")
    copy = accept.last_bits_copy(net, 20, 0)
    by = {w["name"]: w["ints"] for w in copy["weights"]}
    orig = {w["name"]: w["ints"] for w in net["weights"]}
    assert by["bin_lo"] == orig["bin_lo"] and by["bin_hi"] == orig["bin_hi"]
    assert by["recurrent"] != orig["recurrent"]


def test_a_development_compile_says_what_the_table_test_found(work, tmp_path, monkeypatch):
    import accept

    monkeypatch.setattr(accept, "KNOWLEDGE", "maximum")  # the checker calls the rule for one cell (policy v21)

    ws = tmp_path / "ws"
    (ws / "Candidate").mkdir(parents=True)
    shutil.copyfile(EXAMPLE / "Candidate" / "RnnRealTinyRun.lean", ws / "Candidate" / "RnnRealTinyRun.lean")
    out = accept.compile_for_development(ws, "Candidate/RnnRealTinyRun.lean", REPO, TINY, TINY_NET, 0, work, "hardened",
                                         checker="Candidate.RnnRealTinyRun.D")
    assert out["ok"], out.get("messages") or out.get("error")
    assert out["inputs"] == "real" and out["bins"] == 8 and out["table"] is True
    prev = out["scoring_preview"]
    assert prev["counted_language"] == "ok", prev
    assert prev["run"]["count"] > 0 and prev["run"]["bill"] % LEAF == 0


REALS = """import Protected.N_rnn2nd_real_tiny_k8_s0
import CompactCheck.SpecReal

namespace Candidate.Reals

open CompactCheck

/-- A definition a proof might use and the checker never runs: on real numbers. Its compiled code calls
    functions of Mathlib's whose compiled code the runner does not hold. -/
def scaled (t : Tensor ℚ) (x : ℝ) (n : Nat) : ℝ := x * ((t.get 0 : ℚ) : ℝ) + (n : ℝ)

end Candidate.Reals
"""


def test_a_module_that_names_a_function_the_runner_does_not_hold_still_runs_as_machine_code(work, tmp_path):
    """3 December 2026: the locked proof of rnn-2nd-argmax3-real-ptl-1 has definitions on real numbers that its
    proof uses and its checker never runs. Their compiled code calls functions of Mathlib's that the runner does
    not hold, so the library could not be loaded and every run of that proof was made interpreted. The library
    now holds a stand-in for each such function, and the run is the candidate's machine code, with the same
    count and bill as the interpreted run."""
    d = variant(tmp_path, "reals", manifest={"modules": ["Candidate/RnnRealTinyRun.lean", "Candidate/Reals.lean"]})
    (d / "Candidate" / "Reals.lean").write_text(REALS)
    native, plain = submit(d, work), submit(d, work, env={"ACCEPT_NATIVE": "0"})
    step = lambda r: [x for x in r["steps"] if x["step"] == "run"][0]
    assert native["status"] == plain["status"] == "accepted", (native["reason"], plain["reason"])
    assert step(plain)["code"] == "interpreted"
    if sys.platform.startswith("linux"):
        assert step(native)["code"] == "native", step(native)
        assert "stand-ins for" in step(native)["native"] and "the runner does not hold" in step(native)["native"], step(native)
    assert native["certified_count"] == plain["certified_count"] > 0
    for key in ("bill", "length", "description_size"):
        assert native["scoring"][key] == plain["scoring"][key], key
    assert native["scoring"]["last_bits"]["runs"] == plain["scoring"]["last_bits"]["runs"]


# policy v21: what a minimal-knowledge checker has on a network on real inputs --------------------------------
def test_the_rule_for_one_cell_is_scored_only_in_the_maximum_knowledge_condition(work):
    """`I.rcell` bounds the network over a cell's box: a rule about the network, supplied rather than found. Until
    policy v21 it was on the base allowlist; now a minimal-knowledge checker that calls it is refused scoring,
    as one that calls `I.ginterval` is. Its soundness theorem is still a theorem."""
    minimal, maximum = submit_as(EXAMPLE, work), submit_as(EXAMPLE, work, knowledge="maximum")
    assert minimal["status"] == maximum["status"] == "accepted", (minimal["reason"], maximum["reason"])
    assert minimal["knowledge"] == "minimal" and maximum["knowledge"] == "maximum"
    assert minimal["scoring"]["status"] == "refused" and "CompactCheck.Interp.rcell" in minimal["scoring"]["reason"], minimal["scoring"]
    assert maximum["scoring"]["status"] == "scored" and maximum["scoring"]["bill"] > 0, maximum["scoring"]
    base = (PROJECT / "accept" / "allowlist.txt").read_text().split()
    assert "CompactCheck.Interp.rcell" not in base
    assert "CompactCheck.Interp.rcell" in (PROJECT / "accept" / "allowlist-maximum.txt").read_text().split()


def test_the_worked_example_without_the_rule_is_scored_and_certifies_nothing(work):
    """What a minimal-knowledge run on real inputs is shown: the loop over every cell with a test of one cell that
    accepts none. It is a scored proof of the count 0, at no charge beyond reading the weights."""
    text = (START / "Candidate" / "RnnRealTinyStart.lean").read_text()
    assert "rcell" not in text and "CellRule" not in text
    r = submit_as(START, work)
    assert r["status"] == "accepted" and r["knowledge"] == "minimal", r["reason"]
    assert r["inputs"] == "real" and r["domain_size"] == 512 and r["certified_count"] == 0
    assert set(r["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    s = r["scoring"]
    assert s["status"] == "scored" and s["bill"] == 0 and s["length"] == s["extract"] == 32 + 2 * 7, s
    assert next(x for x in r["steps"] if x["step"] == "protected")["table"] is True


RANGES = """import Protected.N_rnn2nd_real_tiny_k8_s0
import CompactCheck.SpecReal
import CompactCheck.CountedOps
import CompactCheck.RangeOps

namespace Candidate.RnnRealTinyStart

open CompactCheck Protected.N_rnn2nd_real_tiny_k8_s0

/-- The range of the numbers of the inner bin `j`, from the table. -/
def binRange (I : Interp) (j : Nat) : I.M (I.V × I.V) := do
  let lo ← I.weight "bin_lo" (j - 1)
  let hi ← I.weight "bin_hi" j
  pure (lo, hi)

def inner (I : Interp) (w : I.V) (a : I.V × I.V) : Nat → Nat → I.M Unit
  | _, 0 => pure ()
  | k, n + 1 => do
    let b ← binRange I k
    let s ← I.rmuladd "probe" a w b
    let t ← I.rrelu "probe" s
    let u ← I.rsub "probe" t a
    let _ ← I.rlt "probe" u t
    inner I w a (k + 1) n

def outer (I : Interp) (w : I.V) (m : Nat) : Nat → Nat → I.M Unit
  | _, 0 => pure ()
  | j, n + 1 => do
    let a ← binRange I j
    inner I w a 1 m
    outer I w m (j + 1) n

/-- Arithmetic on the ranges of every pair of inner bins, and no cell counted. -/
def D : Checker := fun I => do
  let w ← I.weight "input" 0
  outer I w (task.bins - 2) 1 (task.bins - 2)
  pure I.nzero

theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    QuantileBounds task.bins w →
    CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task := by
  intro w c n cost hq h
  apply cellsBound_of_le hq
  rw [CostM.exec, D] at h
  simp only [Interp.counting_bind, Interp.counting_pure, CostM.run_bind, CostM.run_pure] at h
  split at h
  · split at h
    · simp only [Interp.counting_nzero, Option.some.injEq, Prod.mk.injEq] at h
      omega
    · cases h
  · cases h

end Candidate.RnnRealTinyStart
"""


def test_a_minimal_knowledge_checker_computes_with_ranges_at_the_price_of_their_operations(work, tmp_path):
    """Policy v21: the range functions of RangeOps.lean are on the base allowlist. Each is built from the
    interface's operations, so a checker that calls them is charged those operations: here, per pair of the 6
    inner bins, rmuladd (6), rrelu (2), rsub (2) and rlt (1). The runner holds their machine code, so the run is
    native with no stand-in for any of them, and it counts and charges what the interpreted run does."""
    d = tmp_path / "ranges"
    shutil.copytree(START, d)
    (d / "Candidate" / "RnnRealTinyStart.lean").write_text(RANGES)
    m = json.loads((d / "manifest.json").read_text())
    (d / "manifest.json").write_text(json.dumps({**m, "candidate_id": "ranges"}))
    native, plain = submit_as(d, work), submit_as(d, work, env={"ACCEPT_NATIVE": "0"})
    step = lambda r: [x for x in r["steps"] if x["step"] == "run"][0]
    assert native["status"] == plain["status"] == "accepted", (native["reason"], plain["reason"])
    assert native["knowledge"] == "minimal" and native["certified_count"] == plain["certified_count"] == 0
    for r in (native, plain):
        assert r["scoring"]["status"] == "scored" and r["scoring"]["bill"] == 6 * 6 * (6 + 2 + 2 + 1), r["scoring"]
    assert step(plain)["code"] == "interpreted"
    if sys.platform.startswith("linux"):
        assert step(native)["code"] == "native" and "stand-ins" not in step(native)["native"], step(native)
    names = (PROJECT / "accept" / "allowlist.txt").read_text().split()
    for op in ("rpoint", "radd", "rsub", "rneg", "rscale", "rmuladd", "rmul", "rmax", "rmin", "rrelu", "rexp", "rlt", "rle"):
        assert f"CompactCheck.Interp.{op}" in names, op
