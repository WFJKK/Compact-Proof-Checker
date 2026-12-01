# Networks on real inputs (policy v20, first part, 1 December 2026)

A network on tokens has a finite input space, and a proof bounds the number of inputs it answers correctly.
A network on real numbers has none. This page says what a proof bounds there, how a count still does the
work, and what is built. The first part is the library: definitions, theorems, the supplied rule. No command
of the service reads a real network yet (the last section).

## The claim

The input is `positions` real numbers, independent, each from the standard normal distribution. A proof with
the count `n` claims

    n / bins ^ positions  ≤  P(the network is right)

In Lean (`SpecReal.lean`): `CellsBound n graph weights task`, where `probCorrect` is the measure of the set of
real vectors the network answers correctly (`CorrectAt`, CorrectReal.lean) under Mathlib's `Measure.pi` of
`gaussianReal 0 1`.

## Cells

Cut the real line into `bins` bins of probability exactly `1 / bins`. The cut points are the normal
quantiles. A cell is one bin per position. There are `bins ^ positions` cells, each of probability
`1 / bins ^ positions`, and different cells do not overlap. So a set that holds every point of `m` cells has
probability at least `m / bins ^ positions` (`Normal.cells_le_measure`).

A cell is written as an input of a token space is: a list of `positions` numbers below `bins`.
`numCellsRight graph w task` counts the cells on which the network answers every real input correctly, as
`numCorrect` counts inputs, and

    cellsBound_of_le :  QuantileBounds task.bins w  →  n ≤ numCellsRight graph w task  →  CellsBound n graph w task

So a checker's soundness is proved against `numCellsRight` the way it is proved against `numCorrect`, with
lists of inputs, boxes and `countP`, and one more line reaches the probability.

The claim itself does not mention cells. A proof may bound the probability another way.

## The table of cut-point bounds

The quantiles are not rational. A network on real inputs carries rational bounds of them in its weights: the
tensors `bin_lo` and `bin_hi`, entry `j - 1` for cut point `j`, `0 < j < bins`. `QuantileBounds bins w` says
the bounds are right. A theorem about a checker assumes it, and the test `quantileBoundsOk bins w`, in exact
rational arithmetic, establishes it for the weights at hand (`quantileBounds_of_ok`).

The test (`NormalTable.lean`), with `G t = ∫ exp (-s^2/2)` from 0 to `t`, so that the distribution function
is `1/2 + G t / sqrt (2 π)`:

- for `0 ≤ t` the partial sums of the series of `G` lie below it with an even number of terms and above it
  with an odd number (`G_series`; 40 and 41 terms are summed);
- squares are compared against Mathlib's 20 decimals of π, so `sqrt (2 π)` is never computed;
- a negative entry is tested mirrored.

`Normal.lean` proves the test right (`tableOk_sound`): the alternating bounds of `exp (-y)` by induction with
integrals, termwise integration, the half mass by the symmetry of the normal distribution, and the cut points
by the intermediate value theorem.

`CellRight` and every theorem about cells quantify over every choice of cut points within the table's bounds,
in increasing order. A checker tests the rational box that holds a cell for all of them. Numbers of a lower
bin are smaller than numbers of a higher bin whatever the cut points are, so a cell's label is fixed by its
bins even where the boxes of neighbouring cells overlap by the table's width.

`scripts/normal_table.py` writes a table (float32 numbers; for 1,024 bins the widest enclosure is 2.4e-7 and
the narrowest bin 2.4e-3). It is not trusted: Lean's test decides.

## The supplied rule: one cell

`I.rcell graph task c` (`CostM.rcell`, CellRuleDef.lean) is to a network on real inputs what `I.gsingle` is
to a network on tokens: the rule for one unit of the count. It reads the table from the weights, takes the
cell's box (position `p` between the lower bound of cut point `c[p]` and the upper bound of cut point
`c[p] + 1`), runs the general checker's interval arithmetic from that box and applies the margin test for the
cell's label. It answers `false`, at no charge, for a cell with an end bin (those are unbounded) and for a
cell whose inputs do not all have one label. A cell it runs is charged what cost-v3 charges an interval leaf
of a general network.

`CostM.rcell_cellRight`: a cell it accepts is right. The general checker already took an interval tensor as
its input; its soundness proof is reused operation by operation with the input's case replaced
(`gevalGraphIn_sim`, `realBox_correct`).

Interval arithmetic through a recurrent network is weak: on ARC's network for 3 numbers it accepts boxes up
to a width of about 0.01. At 1,024 bins that is about two thirds of the cells around typical inputs, one at a
time. It is a floor and an example, as brute force is. Rules for groups of cells are for a proof to bring.

## What a reader has to trust

Beyond `Spec.lean`'s list: `SemanticsReal.lean` (a graph on a real input: the input operation gives the
numbers, shape `[1, positions, 1]`), `TaskReal.lean`'s label on real numbers, `CorrectReal.lean`, and
`SpecReal.lean`'s `probCorrect` and `CellsBound`. Not the bins, the table, its test, the cell rule or
`numCellsRight`: they are means, and the theorems connect them to the claim.

`probCorrect` is Mathlib's measure of a set, which is defined for every set. No theorem here needs the set of
correctly answered inputs to be measurable: every bound goes through cells, which are.

## Files

| File | Holds | Mathlib |
| --- | --- | --- |
| `NormalTable.lean` | the table test | rationals only |
| `Bins.lean` | bins and their order | real numbers |
| `Normal.lean` | the series, the distribution function, cells, `cells_le_measure`, `tableOk_sound` | measure theory |
| `SemanticsReal.lean` | a graph on a real input (spec) | none |
| `TaskRealDef.lean` | real tasks as data, the cell-label test | none |
| `TaskReal.lean` | the label on reals (spec), the cell-label test's proof | real numbers |
| `CorrectReal.lean` | `CorrectAt` (spec) | real numbers |
| `GeneralRealDef.lean`, `GeneralReal.lean` | the box rule and its soundness | as the general checker |
| `CellRuleDef.lean`, `CellRule.lean` | the cell rule, its charge, `CostM.rcell`; its soundness | as above |
| `CellCount.lean` | `CellRight`, `numCellsRight`, cells as lists and as functions | finite sets |
| `SpecReal.lean` | `probCorrect`, `CellsBound`, `QuantileBounds`, `cellsBound_of_le` | measure theory |

Every theorem rests on `propext`, `Classical.choice` and `Quot.sound` alone.

`Normal.lean` and `SpecReal.lean` import Mathlib's measure theory and normal distribution, which a machine
that built only the library's earlier imports does not have: `lake exe cache get` fetches them, or
`lake build CompactCheck.SpecReal` builds them (about an hour on two cores).

## The worked example and the tests

`examples/open_lane/rnn_real_cells`: the checker runs `I.rcell` on every cell; its soundness theorem is
`rnn_tiny_run`'s, word for word, with `Correct` replaced by `CellRight` and `numCorrect` by `numCellsRight`,
and `cellsBound_of_le` at the end. It is the statement the service will ask for:

    ∀ w c n cost, QuantileBounds task.bins w →
      CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task

`scripts/test_real_inputs.py`: a table for 16 bins passes Lean's test and four wrong ones do not; on ARC's
network for the second-largest of 3 numbers with 1,024 bins the weights' table passes, the rule's verdict on
each of 300 sample cells is that of an independent float computation (197 accepted), the bill is 154 a cell
run, which is cost-v3's interval leaf by hand, and the example's soundness theorem compiles on the three
axioms.

## What is not built yet (the second part)

- The export of a real network (`export_network.py`: the trace on an input of shape `[1, positions, 1]`, the
  table among the weights, the task by name) and the reader (`Json.lean`).
- The protected modules of a real network and its target, `CellsBound claimedCount graph weights task`.
- `acceptcheck`: the soundness statement above, the table test on the network as part of the run, the
  comparison of the task.
- `accept.py`: the path of a real network through all of it; tests through the service.
- One kernel `decide` over a whole table of 1,024 bins runs out of memory. The compiled test takes 2.5 s.
  For the kernel's way, a module of one decided fact per entry (as instances are split elsewhere).
- The pipeline: a model folder for a real network, the estimate of the probability by sampling, the prompt.
