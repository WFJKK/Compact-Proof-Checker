# Networks on real inputs (policy v20: the library 1 December, the service 2 December 2026)

A network on tokens has a finite input space, and a proof bounds the number of inputs it answers correctly.
A network on real numbers has none. This page says what a proof bounds there, how a count still does the
work, and what is built: the library (definitions, theorems, the supplied rule) and the service's path for
such a network (the section "Through the service").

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

## Wrong cells (policy v25, 10 December 2026)

The other side, as `SpecWrong.lean` is for a network on tokens. A submission with `"claim": "wrong"` in its
scored block claims, for its count `n`,

    P(the network is right)  ≤  1 - n / bins ^ positions

In Lean (`SpecWrongReal.lean`): `WrongCellsBound n graph weights task`, written without a subtraction as
`bins ^ positions * probCorrect + n ≤ bins ^ positions`, and asked under the same table:

    ∀ w c n cost, QuantileBounds task.bins w →
      CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → WrongCellsBound n graph w task

A cell is wrong when the network answers every real input in it wrongly (`WrongAt`: another logit equals or
exceeds the label's; a tie counts as wrong). `numCellsWrong` counts such cells, and

    wrongCellsBound_of_le :  QuantileBounds task.bins w  →  n ≤ numCellsWrong graph w task  →  WrongCellsBound n graph w task

The proof (`wrongCellsBound_numCellsWrong`): for the true cut points within the table, the wrong cells are a
measurable set of probability `numCellsWrong / bins ^ positions` that holds no correctly answered input, so the
correctly answered ones lie in its complement. A cell that the network's errors cut through is neither right nor
wrong at every point: no proof on either side counts it. With `C` right and `W` wrong cells proved,
`C + W ≤ bins ^ positions` (`cellsBound_add_wrongCellsBound_le`). The candidate imports
`CompactCheck.SpecWrongReal`. Example: `examples/open_lane/rnn_real_tiny_wrong` (the statement, on a checker
that counts none).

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

## What a minimal-knowledge checker is given (policy v21, 3 December 2026)

The mathematics about the inputs, and arithmetic. No rule about the network.

- The table and the bins: `binTables` (BinTables.lean) reads `bin_lo` and `bin_hi`, which a checker reads as it
  reads any weight. `WithinTable` (CutPoints.lean) says the cut points lie within the table, and for a number
  `x` of bin `j`: `lo[j - 1] < x` (`WithinTable.lo_lt`) and `x ≤ hi[j]` (`WithinTable.le_hi`).
- Counting: `CellRight`, `numCellsRight` (CellCount.lean) and `cellsBound_of_le` (SpecReal.lean).
- Arithmetic on ranges, as for every network (docs/COUNTED.md): `I.radd`, `I.rscale`, `I.rrelu`, ... of
  RangeOps.lean, and `InRange` with the rules' proofs in Ranges.lean. They take numbers, never a graph or a task.

What establishes that the network is right on every input of a cell is the proof's own to build.
`examples/open_lane/rnn_real_tiny_start` is the worked example: every cell, with a test that accepts none.

## The rule for one cell (maximum knowledge only, since policy v21)

`I.rcell graph task c` (`CostM.rcell`, CellRuleDef.lean) is a ready-made rule for one cell. Until policy v21
it was on the base allowlist, as the rule for one unit of the count, and the first run on real inputs
(rnn-2nd-argmax3-real-ptl-1) was shown it with its source and proof. It applies bounds to the network, so it
is now with the rules for groups of inputs (allowlist-maximum.txt). The price of a cell in a network's B is
still its charge. It reads the table from the weights, takes the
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
`SpecReal.lean`'s `probCorrect` and `CellsBound`; for a proof of wrong cells `SpecWrongReal.lean`'s
`WrongCellsBound`, which names nothing but `probCorrect`. Not the bins, the table, its test, the cell rule,
`numCellsRight`, `WrongAt`, `CellWrong` or `numCellsWrong`: they are means, and the theorems connect them to the
claim.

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
| `BinTables.lean` | `binTables`: the table of cut-point bounds in the weights | none |
| `CutPoints.lean` | `WithinTable`, and what it says of a number of a bin | real numbers |
| `QuantileTest.lean` | `quantileBoundsOk`, the table test on a network's weights | rationals only |
| `CellCount.lean` | `CellRight`, `numCellsRight`, cells as lists and as functions | finite sets |
| `SpecReal.lean` | `probCorrect`, `CellsBound`, `QuantileBounds`, `cellsBound_of_le` | measure theory |
| `SpecWrongReal.lean` | `WrongAt`, `CellWrong`, `numCellsWrong`, `WrongCellsBound`, `wrongCellsBound_of_le` | measure theory |

Every theorem rests on `propext`, `Classical.choice` and `Quot.sound` alone.

`Normal.lean` and `SpecReal.lean` import Mathlib's measure theory and normal distribution, which a machine
that built only the library's earlier imports does not have: `lake exe cache get` fetches them, or
`lake build CompactCheck.SpecReal` builds them (about an hour on two cores).

## The worked example and the tests

`examples/open_lane/rnn_real_tiny_start` (policy v21): the loop over every cell with a test of one cell that
accepts none, and the soundness theorem in the form the service asks for. It is what a minimal-knowledge run
is shown.

`examples/open_lane/rnn_real_cells` (maximum knowledge since policy v21): the checker runs `I.rcell` on every
cell; its soundness theorem is
`rnn_tiny_run`'s, word for word, with `Correct` replaced by `CellRight` and `numCorrect` by `numCellsRight`,
and `cellsBound_of_le` at the end. It is the statement the service will ask for:

    ∀ w c n cost, QuantileBounds task.bins w →
      CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task

`scripts/test_real_inputs.py`: a table for 16 bins passes Lean's test and four wrong ones do not; on ARC's
network for the second-largest of 3 numbers with 1,024 bins the weights' table passes, the rule's verdict on
each of 300 sample cells is that of an independent float computation (197 accepted), the bill is 154 a cell
run, which is cost-v3's interval leaf by hand, and the example's soundness theorem compiles on the three
axioms.

## Through the service (second part, 2 December 2026)

A model folder of the pipeline whose task.py says `ENCODING = "real"` is a network on real inputs. Its module
reads one number per position; its weights hold the table of cut-point bounds as parameters the forward pass
does not read; its input space is the cells (core/inputs.py there).

- **Export** (`export_network.py`). The file says `"inputs": "real"` and `"bins"`. The graph is traced on an
  input of shape `[1, positions, 1]` and its `values` is 1. Every parameter is exported, the table among them,
  and the export refuses a forward pass that reads the table. The task is a real task (`second_argmax_real`),
  checked against the folder's label on drawn real numbers, half of them with ties. `Json.lean` reads such a
  file with `parseRealNetwork` (and `parseNetwork` refuses it).
- **Protected modules** (`make_protected.py`). `def task : RTask := secondArgmaxRealTask positions bins`, and
  the claim's target `CellsBound claimedCount graph weights task`. Both modules import `CompactCheck.SpecReal`.
  The domain is `bins ^ positions` cells.
- **The protected check** (`acceptcheck protected`). The module's graph, weights and real task are compared
  with the file's, and the table test `quantileBoundsOk task.bins weights` (QuantileTest.lean) is run,
  compiled, on the module's own weights. Its verdict is in the output (`"table"`) and in the receipt's
  protected step. `true` there is what makes `QuantileBounds task.bins weights` hold for the network
  (`quantileBounds_of_ok`).
- **The statement asked of a checker** (`soundStatement` in AcceptMain.lean, chosen by the type of the
  protected `task`):

      ∀ w c n cost, QuantileBounds task.bins w →
        CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task

  and the same for every plan for a planned checker. `QuantileBounds` and `CellsBound` are named, not imported:
  the service's program does without the measure theory.
- **The run.** A scored proof on such a network is run compiled (`scored.run compiled`); one with a kernel
  instance is unsupported. Its count is accepted only when the table passed; otherwise the submission is
  rejected (`REAL_TABLE`). The count is the run's, as on tokens, and it bounds the probability by the
  soundness theorem and the table.
- **The last-bits copies** leave the table as it is: it is the same for every network with that many bins,
  not a parameter of this one.
- **What is charged.** E counts every weight, the table included (2 x 1,023 numbers at 1,024 bins), as it
  counted the grid's values. The rule for one cell is charged, in the category `cell`, twice the single
  rule's price of each operation and the final comparison (154 on 3 numbers and 4 units, 5,865 on 10 numbers
  and 16 units), and nothing for a cell it refuses without a run.

The receipt of a submission on such a network carries `"inputs": "real"` and `"bins"`, and its `domain_size` is
the number of cells.

Kept as before: one kernel `decide` over a whole table of 1,024 bins runs out of memory, so a proof whose
instance the kernel checks would need the table's test split into one decided fact per entry. The service
does not offer that way: the compiled test takes about 2.5 s.

## The worked example on a network on real inputs and the tests

`examples/open_lane/rnn_real_tiny_run` is the example a run on real inputs is shown: the pipeline's
`tests/rnn2nd_real_tiny` (ARC's untrained network for 3 numbers, 8 bins, 512 cells), its checker running
`I.rcell` on every cell, written against the protected network module, with the soundness statement above.
Through the service it is accepted and scored: 16 of the 512 cells (the cells an independent float computation
accepts, the same 16), the rule run on 120 cells and refused without a run on the other 392 (an end bin, or no
one label), so a bill of 120 x 154 = 18,480 and a length of 18,526 with the 46 weights; the last-bits test
passes (16 cells on every copy down to 2^-8); axioms propext, Classical.choice, Quot.sound; 30 s.

`scripts/test_real_network.py`: the export (the bins, the table, the real task; the graph is the one
`gen_real_network.py` wrote by hand), the protected modules, the worked example through the service (accepted;
its count is the cells an independent float computation accepts; its bill is 154 a cell run; the last-bits
test passes), a planned checker (sound for every plan, run on its plan of first bins: the same 16 cells, billed
for the cells of those bins alone), a table that fails the test, a kernel instance (unsupported), the statement
on tokens on a real network (rejected: with `scored.run compiled` the soundness theorem is the submission's
theorem, and the reason shows the statement asked for), `sorry` (rejected), a lemma (accepted), the copies
keep the table, and the development compile's account of the table.

## How far the rule for one cell reaches

The rule bounds the network over a cell's box with intervals, one per hidden unit. Through a recurrent network
the intervals widen at every step, independently of how narrow the box is. On ARC's 3-number network at 1,024
bins it accepts 69% of all cells (200,000 drawn in a float computation of the rule, which agrees with Lean's on
every cell tried). On ARC's 10-number network it accepts none: the mean width of a hidden unit's interval goes
from 0.011 after the first step to 83 after the tenth, the logits' ranges to about 1,900, while the logits
really move by about 0.6 within a cell (none of 194,255 drawn cells; none of the 1,020 cells the pipeline's dry
start runs it on, in Lean). A bound that keeps each hidden unit's dependence on the ten numbers (affine
arithmetic, with the usual relaxation of a ReLU that changes sign over the box) accepts 188 of 200 drawn cells,
exactly those right at 258 points each; measured in floats, it is not in the library.
