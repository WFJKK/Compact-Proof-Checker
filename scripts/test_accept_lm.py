"""Tests of the open lane for language models (scripts/accept_lm.py, `acceptcheck lmsound` and `lmprobe`).

    COMPACT_PROOF_REPO=<pipeline repository> python3 -m pytest scripts/test_accept_lm.py

Needs `lake build acceptcheck` and the pipeline repository (for the box). A tiny model is trained for a few
hundred steps and exported in the binary format; then brute force is accepted with a bound that contains
PyTorch's float64 loss, and a proof with `sorry`, a soundness theorem about another checker, and a checker
that replaces its compiled code are refused.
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

def D : PParams → Option ℚ := bruteLM 64 Protected.LM_t.cfg Protected.LM_t.data

theorem D_sound : LMSound D Protected.LM_t.cfg Protected.LM_t.data :=
  bruteLM_sound 64 _ _

end Candidate.Brute
"""

SORRY = """import Protected.LM_t

namespace Candidate.Brute

open CompactCheck.LM

def D : PParams → Option ℚ := fun _ => some 0

theorem D_sound : LMSound D Protected.LM_t.cfg Protected.LM_t.data := by
  sorry

end Candidate.Brute
"""

OTHER = """import Protected.LM_t

namespace Candidate.Brute

open CompactCheck.LM

def D : PParams → Option ℚ := fun _ => some 0

def E : PParams → Option ℚ := bruteLM 64 Protected.LM_t.cfg Protected.LM_t.data

theorem D_sound : LMSound E Protected.LM_t.cfg Protected.LM_t.data :=
  bruteLM_sound 64 _ _

end Candidate.Brute
"""

REPLACED = """import Protected.LM_t

namespace Candidate.Brute

open CompactCheck.LM

def fast (_ : PParams) : Option ℚ := some 0

@[implemented_by fast]
def D : PParams → Option ℚ := bruteLM 64 Protected.LM_t.cfg Protected.LM_t.data

theorem D_sound : LMSound D Protected.LM_t.cfg Protected.LM_t.data :=
  bruteLM_sound 64 _ _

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
    return out, total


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


def test_brute_force_is_accepted_with_a_true_bound(model, tmp_path):
    path, total = model
    r = submit(tmp_path, path, BRUTE)
    assert r["status"] == "accepted", r
    assert set(r["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    assert r["run"] == "compiled"
    bound = Fraction(*map(int, r["claim"]["total_loss_at_most"].split("/")))
    assert Fraction(total) <= bound + Fraction(1, 10 ** 9)
    assert bound - Fraction(total) < Fraction(1, 10 ** 4)
    assert r["claim"]["tokens"] == 45


@pytest.mark.parametrize("source,why", [(SORRY, "sorry"), (OTHER, "another checker"),
                                        (REPLACED, "replaced code")])
def test_false_proofs_are_refused(model, tmp_path, source, why):
    path, _ = model
    r = submit(tmp_path, path, source)
    assert r["status"] == "rejected", (why, r)
