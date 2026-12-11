# The checker kit (11 December 2026)

`CompactCheck/Kit.lean` and `CompactCheck/Kit/`: what a soundness proof of a checker needs before it can
say anything about a network, proved once. Theorems only: nothing in it is a counted operation, so what a
checker may call, what it is charged and the trusted base do not change. A checker's own code may not name
the kit's definitions (they are not on the allowlist); its soundness proof may.

## Why

Graph and endings (11 December 2026, the owner: "definitely do this"): across 22 runs and 510 distinct
Lean files the agents proved about 520 theorems about the graph's semantics (what `matmul`, broadcasting,
indexing and softmax return on tensors of known shape, then the network's closed form) in 18 runs, and 76
about right answers from the logits in 10. `Kit/Graph.lean` states them once. `Kit/Real.lean` gives a
proof on real inputs the same kind of ending through a probability that `cellsBound_of_le` gives a count of
cells.

The final proofs of seven runs (linear, attention and 3-number networks, 1,478 theorems and 857
definitions) were sorted by kind. Almost none of it was about the network. Each run first built the same
tools under its own names:

- a program logic for the counted language: three runs defined "every result satisfies `P`" (`Sat`,
  `Spec`) and "the bill grows by at most `k`" (`Bd`, `Bill`, `BdE`), then rules for `pure`, `>>=` and
  `if`, one rule per operation, and rules for their own loops: 90 to 230 lemmas per run;
- the step from the checker's count to a count of inputs (`vol_le_cnt`, `cnt_split`, `count_eq`,
  `countP_flatMap_range`, ...).

## What it holds

| File | What |
| --- | --- |
| `Kit/Logic.lean` | `Sat env m P`, `Bill env m k`; rules for `pure`, `>>=`, `<$>`, `if`, `bif`, weakening, conjunction, failure; `Sat.forIn_list` and `Bill.forIn_list` for `for x in xs do`; for every operation of the counting interpreter what it returns (`sat_add`, `sat_weight`, `sat_exp`, ...) and what it charges (`bill_add`, ...); `Sat.exec` from the service's hypothesis to the property of the count |
| `Kit/Counting.lean` | a sum of verdicts is at most a `countP` (one verdict per element; one per group of elements that do not overlap); the list of all inputs: what is in it, no repeats, its length, a count by the first position |
| `Kit/Example.lean` | two checkers with loops and their proofs: a sum of weights (value and bill), and a count of accepted elements bounded by `countP` |
| `Kit/Graph.lean` | what the graph computes: tensors as functions of their multi-indices (`Tensor.ofFn`; `ravel` and `unravel` inverse on what is in bounds; `entry_ofFn`, `ofFn_congr`, `ofFn_entry`); every operation on `ofFn` arguments as an `ofFn` with the formula of `Semantics.lean` (broadcasting, `matmul` of two matrices and of a batch by a matrix, indexing, transpose, softmax, `map`), the inputs (`numbersTensor_eq_ofFn`, `oneHotInput_eq_ofFn`); running a graph one operation at a time (`semOps_cons`, `semOpsIn_cons`, `semOp_binary`, `semOp_matmul`, ...); `Correct` and `CorrectAt` from the output and the label's margins (`correctAt_of_logits`) |
| `Kit/GraphExample.lean` | the closed form of a small graph on real inputs (`relu (x[:, 0] * a) @ U.T`), derived one operation at a time |
| `Kit/Real.lean` | endings on real inputs through the probability of a set of inputs instead of a count of cells: `probCorrect_eq` (Mathlib's standard normal measure), `cellsBound_of_measureReal_le`, `wrongCellsBound_of_measureReal_le` |

How to use it: unfold the checker, `dsimp only` (it removes the `have`s that `do` notation leaves), then
`refine Sat.bind (sat_add ..) fun v hv => ?_` step by step, and `Sat.forIn_list` with an invariant for a
loop. `refine`, not `apply`: the goal fixes the terms the rule is about.

## What it leaves out

Nothing about a network, a task or groups of inputs: no rule that bounds a network over a set of inputs, no
splitting of input space, no arithmetic beyond what `Ranges.lean` already gives every run. The kit is the
same for brute force and for any cleverer checker. Its files match none of the expressions the minimal
surface forbids.

## How a run gets it

The pipeline's `open_lane.kit: true` shows the kit's files whole and names them among the references
for checkers; off by default, so runs stay comparable with the runs before it. In a run without the
option, a proof that uses the kit is not counted (the pipeline's `offered` check), as with any constant of
the library the run does not show.

## Checks

`lake build CompactCheck.Kit` without warnings from the kit's files; every constant rests on the standard
axioms only (`propext`, `Classical.choice`, `Quot.sound`); the examples' proofs are checked with the build.
The graph and the endings added 74 theorems and definitions (11 December 2026).
