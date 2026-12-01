"""Networks on real inputs, first part of policy v20: the table of cut-point bounds, the rule for one cell and
the worked example, run in Lean and compared with an independent computation in floats.

    python3 -m pytest scripts/test_real_inputs.py -v

Needs the project built (`lake build CompactCheck.SpecReal CompactCheck.CountedOps`), the pipeline repository
next to this one or in COMPACT_PROOF_REPO (for ARC's network), and numpy and scipy.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import pytest

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
sys.path.insert(0, str(HERE))
import normal_table  # noqa: E402

REPO = Path(os.environ.get("COMPACT_PROOF_REPO", PROJECT.parent / "Compact-Proof-Agent-wip")).expanduser()
LEAN_TIMEOUT_S = 900
# What cost-v3 charges an interval leaf of this network on real inputs: twice the single leaf's price of each
# operation (three products of the number with the 4 input weights, three ReLUs of 4, two matrix products of 4
# by 4 and one of 3 by 4, two sums of 4) and the comparison of the label's logit with the 2 others.
LEAF = 2 * (3 * 4 + 3 * 4 + 2 * 4 * 4 + 3 * 4 + 2 * 4) + 2


def lean_path() -> str:
    out = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=PROJECT, capture_output=True, text=True, check=True)
    return out.stdout.strip()


def lean(args: list[str], cwd: Path, extra_path: Path | None = None) -> subprocess.CompletedProcess:
    env = dict(os.environ)
    env["LEAN_PATH"] = lean_path() + (f":{extra_path}" if extra_path else "")
    return subprocess.run(["lean", *args], cwd=cwd, env=env, capture_output=True, text=True, timeout=LEAN_TIMEOUT_S)


def rat(x: F) -> str:
    return f"(mkRat {'(%d : Int)' % x.numerator if x.numerator < 0 else x.numerator} {x.denominator})"


def table_module(K: int, lo: list[F], hi: list[F]) -> str:
    return f"""import CompactCheck.NormalTable
open CompactCheck.Normal
def lo : Array ℚ := #[{", ".join(rat(x) for x in lo)}]
def hi : Array ℚ := #[{", ".join(rat(x) for x in hi)}]
#eval IO.println s!"tableOk {{tableOk {K} lo hi}}"
"""


def table_ok(tmp_path: Path, K: int, lo: list[F], hi: list[F]) -> bool:
    (tmp_path / "T.lean").write_text(table_module(K, lo, hi))
    r = lean(["T.lean"], tmp_path)
    assert r.returncode == 0, r.stdout + r.stderr
    m = re.search(r"tableOk (true|false)", r.stdout)
    assert m, r.stdout + r.stderr
    return m.group(1) == "true"


def test_a_table_of_quantile_bounds_passes_leans_test(tmp_path):
    """The table scripts/normal_table.py writes for 16 bins passes `Normal.tableOk`, the test Normal.lean proves
    right, and its bounds do enclose the quantiles (scipy's, to float precision)."""
    from scipy.special import ndtri

    K = 16
    lo, hi = normal_table.table(K)
    assert table_ok(tmp_path, K, lo, hi)
    q = ndtri(np.arange(1, K) / K)
    assert all(float(a) <= v + 1e-12 and v - 1e-12 <= float(b) for a, v, b in zip(lo, q, hi))
    assert max(float(b - a) for a, b in zip(lo, hi)) < 1e-6


@pytest.mark.parametrize("which", ["lower bound above the quantile", "upper bound below the quantile",
                                   "a missing entry", "bounds of another number of bins"])
def test_a_wrong_table_fails_leans_test(tmp_path, which):
    """A table with one bound on the wrong side of its quantile, by a thousandth, does not pass; nor does one of
    the wrong length, or the right table of 16 bins given as that of 15."""
    K = 16
    lo, hi = normal_table.table(K)
    if which == "lower bound above the quantile":
        lo[10] = lo[10] + F(1, 1000)
        hi[10] = hi[10] + F(2, 1000)  # keeps lo <= hi, so that it is the quantile's test that fails
    elif which == "upper bound below the quantile":
        hi[3] = hi[3] - F(1, 1000)
        lo[3] = lo[3] - F(2, 1000)
    elif which == "a missing entry":
        lo, hi = lo[:-1], hi[:-1]
    else:
        K = 15
    assert not table_ok(tmp_path, K, lo, hi)


def float_rule(weights, lo, hi, cells, K):
    """The rule for one cell, in float64 and written apart from Lean's: interval arithmetic through the recurrent
    network from the cell's box, then the label's lower bound above every other upper bound."""
    inp, rec, out = [np.asarray(weights[k], dtype=np.float64) for k in ("input", "recurrent", "readout")]
    inp = inp.reshape(-1)

    def matvec(M, l, h):
        Mp, Mn = np.maximum(M, 0), np.minimum(M, 0)
        return Mp @ l + Mn @ h, Mp @ h + Mn @ l

    def scale(l, h, v):
        a, b = l * v, h * v
        return np.minimum(a, b), np.maximum(a, b)

    verdicts = []
    for c in cells:
        order = sorted(range(len(c)), key=lambda p: -c[p])
        if not (c[order[0]] > c[order[1]] and all(c[order[1]] > c[p] for p in order[2:])) or min(c) == 0 or max(c) == K - 1:
            verdicts.append(None)  # no one label, or an end bin: refused without a run
            continue
        l = np.array([lo[j - 1] for j in c])
        h = np.array([hi[j] for j in c])
        hl, hh = scale(l[0], h[0], inp)
        hl, hh = np.maximum(hl, 0), np.maximum(hh, 0)
        for i in range(1, len(c)):
            al, ah = scale(l[i], h[i], inp)
            bl, bh = matvec(rec, hl, hh)
            hl, hh = np.maximum(al + bl, 0), np.maximum(ah + bh, 0)
        zl, zh = matvec(out, hl, hh)
        label = order[1]
        verdicts.append(int(all(zh[j] < zl[label] for j in range(len(c)) if j != label)))
    return verdicts


def test_the_cell_rule_and_the_worked_example_on_arcs_network(tmp_path):
    """ARC's network for the second-largest of 3 numbers, on real inputs with 1,024 bins. Its weights' table
    passes the test (so `QuantileBounds` holds for it); the supplied rule's verdict on each of 300 sample cells
    is the float computation's; the count is the number of accepted cells and the bill a whole number of
    interval leaves; and the example's soundness theorem compiles and rests on the three standard axioms."""
    if not (REPO / "models/rnn-2nd-argmax3/algzoo/2nd_argmax_4_3_s0.npz").exists():
        pytest.skip(f"the pipeline repository is not at {REPO}")
    work = tmp_path / "w"
    gen = subprocess.run([sys.executable, str(HERE / "gen_real_network.py"), str(REPO), str(work)], capture_output=True, text=True)
    assert gen.returncode == 0, gen.stdout + gen.stderr
    example = PROJECT / "examples/open_lane/rnn_real_cells"
    shutil.copytree(example / "Candidate", work / "Candidate")
    shutil.copy(example / "Run.lean", work / "Run.lean")
    for src, out in (("RealNet.lean", "RealNet.olean"), ("Candidate/RnnRealCells.lean", "Candidate/RnnRealCells.olean")):
        r = lean(["-o", out, src], work, extra_path=work)
        assert r.returncode == 0 and "error" not in r.stdout, r.stdout + r.stderr
    r = lean(["Run.lean"], work, extra_path=work)
    assert r.returncode == 0, r.stdout + r.stderr
    text = r.stdout
    assert "table true" in text, text
    count, bill = map(int, re.search(r"billed \(some \((\d+), (\d+)\)\)", text).groups())
    verdicts = json.loads(re.search(r"verdicts (\[.*?\])", text, re.S).group(1))
    data = json.loads((work / "cells.json").read_text())
    weights = np.load(REPO / "models/rnn-2nd-argmax3/algzoo/2nd_argmax_4_3_s0.npz")
    expected = float_rule(weights, data["lo"], data["hi"], data["cells"], data["bins"])
    assert 2 not in verdicts, "the rule could not follow the network on a cell"
    assert verdicts == [v or 0 for v in expected]
    assert count == sum(verdicts) and 100 < count < len(verdicts)
    run = sum(v is not None for v in expected)  # a cell refused without a run costs nothing; a run costs one leaf
    assert count < run < len(verdicts) and bill % run == 0
    assert bill // run == LEAF, bill // run
    axioms = re.search(r"D_sound' depends on axioms: \[(.*?)\]", text).group(1)
    assert sorted(a.strip() for a in axioms.split(",")) == ["Classical.choice", "Quot.sound", "propext"]
