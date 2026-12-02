import CompactCheck.GeneralRealDef
import CompactCheck.CountedGeneral
import CompactCheck.TaskRealDef

/-!
# The rule for one cell of real inputs, as a counted operation (the computation)

What the rule is and why is in `CellRule.lean`, with the proof that it is right. Here: the table of
cut-point bounds in the weights, the box of a cell, the rule, its charge (twice the single rule's price of
each operation of the network, a lower and an upper bound, and the final comparison), and the counted
operation `CostM.rcell`.

This file uses only core Lean.
-/

namespace CompactCheck

/-- The weights' table of bounds of the cut points: the tensors `bin_lo` and `bin_hi`. -/
def binTables (w : Weights Rat) : Option (Array Rat × Array Rat) :=
  match List.lookup "bin_lo" w, List.lookup "bin_hi" w with
  | some lo, some hi => some (lo.data, hi.data)
  | _, _ => none

/-- The box that holds the cell `c` whatever the cut points within the table: position `p` between the lower
    bound of cut point `c[p]` and the upper bound of cut point `c[p] + 1`. `none` for a cell with an end
    bin. -/
def cellBox (K : Nat) (lo hi : Array Rat) (c : List Nat) : Option (Array Rat × Array Rat) :=
  if c.all (fun j => decide (0 < j) && decide (j + 1 < K)) then
    some ((c.map fun j => lo.getD (j - 1) 0).toArray, (c.map fun j => hi.getD j 0).toArray)
  else none

/-- The rule for one cell: `some true` if the cell has one label, no end bin, and the bounds of the network
    over its box (`realBox`) put that label's logit above every other. -/
def realCell (g : Graph) (dw : DWeights) (task : RTask) (lo hi : Array Rat) (c : List Nat) :
    Option Bool :=
  match task.cellLabel c, cellBox task.bins lo hi c with
  | some l, some b => realBox g dw b.1 b.2 l
  | _, _ => some false

/-! ## The charge -/

/-- The rule for one cell with its charge: the verdict of `realCell` and its charge (twice the single
    rule's price of each operation, and the final comparison), from one evaluation. A cell the rule answers
    without running the network (no one label, an end bin) costs nothing. -/
def realCellRun (g : Graph) (dw : DWeights) (task : RTask) (lo hi : Array Rat) (c : List Nat) :
    Option (Bool × Nat) :=
  match task.cellLabel c, cellBox task.bins lo hi c with
  | some l, some b =>
    match boxDT b.1 b.2 with
    | none => none
    | some u =>
      match gcostOpsWith (gopCostBox g) g dw (.dt u) g.nodes #[] 0 with
      | none => none
      | some (vals, cost) =>
        match vals[g.output]?.bind GVal.tensor with
        | none => none
        | some out =>
          match marginTest out l with
          | none => none
          | some ok => some (ok, cost + (logitCount out - 1))
  | _, _ => some (false, 0)

theorem realCellRun_realCell {g : Graph} {dw : DWeights} {task : RTask} {lo hi : Array Rat}
    {c : List Nat} {b : Bool} {k : Nat} (h : realCellRun g dw task lo hi c = some (b, k)) :
    realCell g dw task lo hi c = some b := by
  unfold realCellRun at h
  unfold realCell
  cases hl : task.cellLabel c with
  | none =>
    simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
    simp only [h.1]
  | some l =>
    cases hbx : cellBox task.bins lo hi c with
    | none =>
      simp only [hl, hbx, Option.some.injEq, Prod.mk.injEq] at h
      simp only [h.1]
    | some bx =>
      simp only [hl, hbx] at h
      unfold realBox gevalGraph
      cases hu : boxDT bx.1 bx.2 with
      | none => simp [hu] at h
      | some u =>
        simp only [hu] at h
        have hfst := gcostOpsWith_fst (gopCostBox g) g dw (.dt u) g.nodes #[] 0
        cases hc : gcostOpsWith (gopCostBox g) g dw (.dt u) g.nodes #[] 0 with
        | none => simp [hc] at h
        | some p =>
          obtain ⟨vals, cost⟩ := p
          simp only [hc] at h
          rw [hc] at hfst
          simp only [Option.map_some] at hfst
          simp only [hu, ← hfst, Option.bind_eq_bind, Option.bind_some]
          cases ho : vals[g.output]?.bind GVal.tensor with
          | none => simp [ho] at h
          | some out =>
            simp only [ho] at h
            cases hm : marginTest out l with
            | none => simp [hm] at h
            | some ok =>
              simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
              simp only [Option.bind_some, hm, h.1]

namespace CostM

/-- The rule for one cell of a network on real inputs: reads the table of cut-point bounds from the weights
    (`bin_lo`, `bin_hi`), bounds the network over the cell's box and charges, in the category `cell`, twice
    the single rule's price of each operation and the final comparison. `false` (not an error, no charge)
    for a cell with an end bin or without one label; `none` if the weights are not dyadic, hold no table, or
    the bounds cannot follow the network. -/
def rcell (g : Graph) (task : RTask) (c : List Nat) : CostM Bool := ⟨fun env cst =>
  match dweights env.weights, binTables env.weights with
  | some dw, some t =>
    match realCellRun g dw task t.1 t.2 c with
    | some (b, k) => some (b, cst.add "cell" k)
    | none => none
  | _, _ => none⟩

end CostM

end CompactCheck
