#!/usr/bin/env python3
"""Write a network on real inputs as a Lean module, for the tests of the first part of policy v20.

    python3 scripts/gen_real_network.py <pipeline repo> <out dir> [--bins 1024] [--cells 300]

The network is ARC's trained recurrent network for the second-largest of 3 numbers (the pipeline's
models/rnn-2nd-argmax3/algzoo/2nd_argmax_4_3_s0.npz: 4 units, a ReLU, no biases), read on real numbers: its
graph is the one the exporter writes for the grid version without the lookup of the grid's values (the input
operation gives the numbers themselves, shape [1, 3, 1]). The weights are the network's three tensors and the
table of cut-point bounds for `bins` bins (scripts/normal_table.py) as `bin_lo` and `bin_hi`.

Writes <out dir>/RealNet.lean (namespace RealNet: graph, weights, task, and `cells`, sample cells around
points drawn from the standard normal with a fixed seed) and <out dir>/cells.json. Until the service exports
and protects real networks itself (the second part), this stands in for the protected module.
"""
from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from scipy.special import ndtri

sys.path.insert(0, str(Path(__file__).resolve().parent))
import make_protected as mp  # noqa: E402
import normal_table  # noqa: E402

N = 3
# the grid version's graph (export_network.py on models/rnn-2nd-argmax3) from its fourth operation on, with
# the numbers (there: operation 2, the lookup) now operation 0, the input
NODES = [
    {"op": "input"},
    {"op": "index", "arg": 0, "items": ["all", {"one": 0}]},
    {"op": "param", "weight": "input"},
    {"op": "binary", "fn": "mul", "left": 1, "right": 2},
    {"op": "relu", "arg": 3},
    {"op": "index", "arg": 0, "items": ["all", {"one": 1}]},
    {"op": "binary", "fn": "mul", "left": 5, "right": 2},
    {"op": "param", "weight": "recurrent"},
    {"op": "transpose", "arg": 7},
    {"op": "matmul", "left": 4, "right": 8},
    {"op": "binary", "fn": "add", "left": 6, "right": 9},
    {"op": "relu", "arg": 10},
    {"op": "index", "arg": 0, "items": ["all", {"one": 2}]},
    {"op": "binary", "fn": "mul", "left": 12, "right": 2},
    {"op": "transpose", "arg": 7},
    {"op": "matmul", "left": 11, "right": 14},
    {"op": "binary", "fn": "add", "left": 13, "right": 15},
    {"op": "relu", "arg": 16},
    {"op": "param", "weight": "readout"},
    {"op": "transpose", "arg": 18},
    {"op": "matmul", "left": 17, "right": 19},
]


def dyadic(arr) -> tuple[list[int], int]:
    """Exact: every float is an integer times one power of two for the tensor."""
    fr = [F(float(v)) for v in np.asarray(arr).reshape(-1)]
    e = max((f.denominator.bit_length() - 1 for f in fr), default=0)
    return [int(f * (1 << e)) for f in fr], -e


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("repo", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--bins", type=int, default=1024)
    ap.add_argument("--cells", type=int, default=300)
    args = ap.parse_args()
    K = args.bins
    w = np.load(args.repo / "models/rnn-2nd-argmax3/algzoo/2nd_argmax_4_3_s0.npz")
    lo, hi = normal_table.table(K)
    tensors = [("input", w["input"].reshape(-1), [4]), ("recurrent", w["recurrent"], [4, 4]),
               ("readout", w["readout"], [N, 4]), ("bin_lo", np.array([float(x) for x in lo]), [K - 1]),
               ("bin_hi", np.array([float(x) for x in hi]), [K - 1])]
    ws = []
    for name, arr, shape in tensors:
        ints, e = dyadic(arr)
        data = "#[" + ", ".join(f"dyadic {mp.lean_int(m)} {mp.lean_int(e)}" for m in ints) + "]"
        ws.append(f"({mp.lean_str(name)}, ({{ shape := {shape}, data := {data} }} : Tensor ℚ))")
    q = ndtri(np.arange(1, K) / K)
    rng = np.random.default_rng(5)
    cells = [[int(np.searchsorted(q, v)) for v in rng.standard_normal(N)] for _ in range(args.cells)]
    ops = ",\n    ".join(mp.lean_op(nd) for nd in NODES)
    joined = ",\n    ".join(ws)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "RealNet.lean").write_text(f"""import CompactCheck.SpecReal
import CompactCheck.CountedOps
import CompactCheck.Json

/-! Written by scripts/gen_real_network.py: ARC's network for the second-largest of 3 numbers, on real inputs,
with the table of cut-point bounds for {K} bins. -/

namespace RealNet

open CompactCheck

def graph : Graph := {{
  positions := {N}
  values := 1
  nodes := [
    {ops}]
  output := {len(NODES) - 1} }}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def weights : Weights ℚ := [
    {joined}]

def task : RTask := secondArgmaxRealTask {N} {K}

/-- Sample cells, three bins each, around points drawn from the standard normal. -/
def cells : List (List Nat) := {json.dumps(cells)}

end RealNet
""")
    (args.out / "cells.json").write_text(json.dumps({"bins": K, "cells": cells, "lo": [float(x) for x in lo],
                                                     "hi": [float(x) for x in hi]}))
    print(f"wrote {args.out / 'RealNet.lean'} ({len(NODES)} operations, {K} bins, {len(cells)} cells)")


if __name__ == "__main__":
    main()
