"""Tests of the open lane for language models (scripts/accept_lm.py, `acceptcheck lmsound`, `lmprobe` and
`size`).

    COMPACT_PROOF_REPO=<pipeline repository> python3 -m pytest scripts/test_accept_lm.py

Needs `lake build acceptcheck` and the pipeline repository (for the box). A tiny model is trained for a few
hundred steps and exported in the binary format; then brute force in the counted language is accepted and
scored, with a bound that contains PyTorch's float64 loss and the length of brute force; a checker that gates
its bound on one exact weight is accepted (it is sound) but fails the last-bits test; and a proof with `sorry`,
a soundness theorem about another checker, and a checker that replaces its compiled code are refused.
"""

import json
import os
import sys
from fractions import Fraction
from pathlib import Path

import pytest
import torch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import accept_lm  # noqa: E402
import export_lm  # noqa: E402
import lm_gpt2  # noqa: E402

REPO = Path(os.environ.get("COMPACT_PROOF_REPO", HERE.parent.parent / "compact-proof-agent-wip"))
pytestmark = pytest.mark.skipif(not (REPO / "core" / "harness.py").exists(), reason="no pipeline repository")
MODE = "landlock" if sys.platform == "linux" else "seatbelt"

BRUTE = """import Protected.LM_t

namespace Candidate.Brute

open CompactCheck.LM

def D : LMChecker := bruteC Protected.LM_t.cfg Protected.LM_t.data

theorem D_sound : LMSoundC D Protected.LM_t.cfg Protected.LM_t.data :=
  bruteC_sound _ _

end Candidate.Brute
"""

SORRY = """import Protected.LM_t

namespace Candidate.Brute

open CompactCheck.LM

def D : LMChecker := fun I => I.ofRat 0

theorem D_sound : LMSoundC D Protected.LM_t.cfg Protected.LM_t.data := by
  sorry

end Candidate.Brute
"""

OTHER = """import Protected.LM_t

namespace Candidate.Brute

open CompactCheck.LM

def D : LMChecker := fun I => I.ofRat 0

def E : LMChecker := bruteC Protected.LM_t.cfg Protected.LM_t.data

theorem D_sound : LMSoundC E Protected.LM_t.cfg Protected.LM_t.data :=
  bruteC_sound _ _

end Candidate.Brute
"""

REPLACED = """import Protected.LM_t

namespace Candidate.Brute

open CompactCheck.LM

def fast : LMChecker := fun I => I.ofRat 0

@[implemented_by fast]
def D : LMChecker := bruteC Protected.LM_t.cfg Protected.LM_t.data

theorem D_sound : LMSoundC D Protected.LM_t.cfg Protected.LM_t.data :=
  bruteC_sound _ _

end Candidate.Brute
"""

# Brute force plus a gate that is zero when the first token embedding's first weight is exactly C and nothing
# known otherwise (1 - 2^80 (w - C)^2 is then negative, and log of it is unknown): sound for all weights, a bound
# on the model, none on any copy with its last bits changed.
GATE = """import Protected.LM_t

namespace Candidate.Brute

open CompactCheck.LM

def gate (I : LMInterp) : I.M I.N := do
  let w := (I.row I.params.wte 0).getD 0 I.zero
  let d ← I.add w (← I.neg (← I.ofRat (CONST)))
  let e ← I.mul (← I.ofRat (2 ^ 80)) (← I.mul d d)
  I.log (← I.add (← I.ofRat 1) (← I.neg e))

def D : LMChecker := fun I => do
  let b ← bruteC Protected.LM_t.cfg Protected.LM_t.data I
  let g ← gate I
  I.add b (← I.mul g I.zero)

theorem D_sound : LMSoundC D Protected.LM_t.cfg Protected.LM_t.data := by
  intro F P b _ hb
  have e : (runC D F P).val = IV.add (runC (bruteC Protected.LM_t.cfg Protected.LM_t.data) F P).val
      (IV.mul (gate (countInterp F P)).val (IV.iv 0 0)) := rfl
  rw [e, bruteC_val] at hb
  have h := IV.encl_add (encl_totalLoss F Protected.LM_t.cfg P Protected.LM_t.data)
    (IV.encl_mul_zero (gate (countInterp F P)).val)
  rw [add_zero] at h
  exact IV.le_of_upper h hb

end Candidate.Brute
"""


@pytest.fixture(scope="module")
def model(tmp_path_factory):
    folder = tmp_path_factory.mktemp("lmacc") / "t"
    lm_gpt2.train(folder, 300, 0)
    m, cfg, data = lm_gpt2.load(folder)
    data = data[:3]
    out = folder.parent / "m" / "t.json"
    export_lm.export_bin(torch.load(folder / "model.pt"), cfg, data, "t", out)
    total, _ = lm_gpt2.total_loss(m.double(), data)
    w00 = Fraction(float(torch.load(folder / "model.pt")["transformer.wte.weight"][0, 0]))
    return out, total, w00


def submit(tmp_path, model_path, source):
    cdir = tmp_path / "cand"
    (cdir / "Candidate").mkdir(parents=True)
    (cdir / "Candidate" / "Brute.lean").write_text(source)
    (cdir / "manifest.json").write_text(json.dumps({"task": "lm", "modules": ["Candidate/Brute.lean"],
                                                    "checker": "Candidate.Brute.D",
                                                    "sound": "Candidate.Brute.D_sound"}))
    try:
        return accept_lm.submit(cdir, model_path, REPO, tmp_path / "work", MODE, "t")
    except accept_lm.A.Reject as e:
        return {"status": "rejected", "reason": str(e)}


def test_brute_force_is_accepted_with_a_true_bound_and_scored(model, tmp_path):
    path, total, _ = model
    r = submit(tmp_path, path, BRUTE)
    assert r["status"] == "accepted", r
    assert set(r["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    assert r["run"] == "compiled" and r["policy"] == "lm-v1" and r["prec"] == 64
    bound = Fraction(*map(int, r["claim"]["total_loss_at_most"].split("/")))
    assert Fraction(total) <= bound + Fraction(1, 10 ** 9)
    assert bound - Fraction(total) < Fraction(1, 10 ** 4)
    assert r["claim"]["tokens"] == 45
    n = r["length"]
    assert n["bill"] == n["brute_bill"] > 0 and n["length"] == n["brute_length"] == n["params"] + n["bill"]
    assert n["ratio"] == 1
    sc = r["scoring"]
    assert sc["scored"], sc
    assert 0 < sc["description_size"] <= sc["size_budget"]
    assert [c["level"] for c in sc["last_bits"]["copies"]] == [20, 16]
    assert all(c["ok"] for c in sc["last_bits"]["copies"])


def test_a_checker_gated_on_an_exact_weight_fails_the_last_bits_test(model, tmp_path):
    path, total, w00 = model
    r = submit(tmp_path, path, GATE.replace("CONST", f"({w00.numerator} : ℚ) / {w00.denominator}"))
    assert r["status"] == "accepted", r
    bound = Fraction(*map(int, r["claim"]["total_loss_at_most"].split("/")))
    assert Fraction(total) <= bound + Fraction(1, 10 ** 9)
    sc = r["scoring"]
    assert not sc["scored"]
    assert [c["bound"] for c in sc["last_bits"]["copies"]] == [None, None]
    assert any("last bits" in x for x in sc["reasons"])


def test_last_bits_copies_change_only_the_last_bits(model, tmp_path):
    import numpy as np
    path, _, _ = model
    m = json.loads(path.read_text())
    words, _ = accept_lm._bin_words(m, path)
    for level in (20, 16):
        out = accept_lm.last_bits_copy(m, path, level, tmp_path / "lb")
        c = json.loads(out.read_text())
        assert c["weights"] == m["weights"] and c["data"] == m["data"] and c["config"] == m["config"]
        new = np.fromfile(out.parent / c["bin"], dtype="<u4")
        f0, f1 = words.view("<f4").astype(np.float64), new.view("<f4").astype(np.float64)
        nz = f0 != 0
        assert np.all(f1[~nz] == 0) and np.all(f1[nz] != f0[nz]) and np.all(np.sign(f1) == np.sign(f0))
        rel = np.abs(f1[nz] - f0[nz]) / np.abs(f0[nz])
        assert rel.max() <= 2.0 ** (2 - level) and rel.min() >= 2.0 ** (-1 - level)
    assert accept_lm.weight_bits_lm(m, path) <= 25 * len(words)


@pytest.mark.parametrize("source,why", [(SORRY, "sorry"), (OTHER, "another checker"),
                                        (REPLACED, "replaced code")])
def test_false_proofs_are_refused(model, tmp_path, source, why):
    path, _, _ = model
    r = submit(tmp_path, path, source)
    assert r["status"] == "rejected", (why, r)


def test_compile_gives_lean_messages_and_a_preview(model, tmp_path):
    path, _, _ = model
    ws = tmp_path / "ws"
    (ws / "Candidate").mkdir(parents=True)
    (ws / "Candidate" / "Brute.lean").write_text(BRUTE)
    (ws / "Candidate" / "Bad.lean").write_text("import Candidate.Brute\n\ntheorem x : (1 : Nat) = 2 := rfl\n")
    out = accept_lm.compile_cmd(ws, "Candidate/Bad.lean", path, REPO, tmp_path / "work", MODE, "t")
    assert not out["ok"] and out["module"] == "Candidate.Bad"
    assert out["messages"].startswith("Candidate/Bad.lean:3:") and "error" in out["messages"]
    out = accept_lm.compile_cmd(ws, "Candidate/Brute.lean", path, REPO, tmp_path / "work", MODE, "t",
                                checker="Candidate.Brute.D")
    assert out["ok"] and out["compiled"] == ["Candidate.Brute"], out
    p = out["preview"]
    assert p["ratio"] == 1 and p["bill"] > 0 and 0 < p["description_size"] <= p["size_budget"]
    assert p["bound"] is not None
