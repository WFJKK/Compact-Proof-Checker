/-!
# Tasks on real inputs, as data

A task on real inputs: how many numbers an input has, which label it asks for, and into how many bins of
equal probability a position is cut for counting (`Normal.lean`: a cell is a choice of one bin per position).
The label itself, a function of real numbers, is in `TaskReal.lean`.

A task also has a test for cells on which the label is the same for every input, whatever the cut points
between the bins are, as long as numbers of a lower bin are smaller than numbers of a higher bin. The test is
not part of the spec: `RTask.cellLabel_spec` (TaskReal.lean) proves it right.

This file uses only core Lean.
-/

namespace CompactCheck

/-- For a cell (one bin per position, `c`): the position `b` whose bin is below exactly one other
    position's bin and above every other position's, if there is one. Every input of such a cell has its
    second-largest number at `b`. -/
def secondArgmaxCell (c : List Nat) : Option Nat :=
  let n := c.length
  (List.range n).findSome? fun b =>
    if (List.range n).any fun a =>
        a != b && decide (c.getD b 0 < c.getD a 0) &&
          (List.range n).all fun p => p == a || p == b || decide (c.getD p 0 < c.getD b 0)
    then some b else none

/-- What a real task computes. -/
inductive RLabel where
  /-- The position of the second-largest number. -/
  | secondArgmax
deriving Repr, BEq, DecidableEq

/-- The test for cells with one label, per kind of label. -/
def RLabel.cell : RLabel → List Nat → Option Nat
  | .secondArgmax => secondArgmaxCell

/-- A task on real inputs: `positions` numbers, each from the standard normal distribution; the correct
    output for every input (`kind`); and the number of bins of equal probability a position is cut into
    for counting, so that there are `bins ^ positions` cells. -/
structure RTask where
  name : String
  positions : Nat
  bins : Nat
  kind : RLabel
deriving Repr

/-- `some l` if every input of the cell `c` has the label `l`, whatever the cut points, as long as numbers
    of a lower bin are smaller than numbers of a higher bin; `none` if the test cannot tell. -/
def RTask.cellLabel (t : RTask) (c : List Nat) : Option Nat :=
  if c.length = t.positions then t.kind.cell c else none

/-- The cells of a task, written as the inputs of a token space: one bin per position. -/
def RTask.space (t : RTask) : List Nat := List.replicate t.positions t.bins

/-- The position of the second-largest of `positions` real numbers, counted in `bins ^ positions` cells. -/
def secondArgmaxRealTask (positions bins : Nat) : RTask :=
  ⟨"second_argmax_real", positions, bins, .secondArgmax⟩

/-- The real task with this name, for this input shape. -/
def rtaskByName (name : String) (positions bins : Nat) : Option RTask :=
  match name with
  | "second_argmax_real" => some (secondArgmaxRealTask positions bins)
  | _ => none

end CompactCheck
