import Mathlib.Tactic.Linarith
import CompactCheck.GeneralReal
import CompactCheck.Bins
import CompactCheck.CorrectReal
import CompactCheck.CellRuleDef
import CompactCheck.CellCount

/-!
# The rule for one cell of real inputs: it is right

On a network with real inputs the smallest thing a checker can certify is a cell: one bin per position
(`Normal.lean`). `CostM.rcell g task c` is a ready-made rule for one cell. Since policy v21 (3 December 2026) it
is a maximum-knowledge rule, like the rules for groups of inputs on tokens: it applies bounds to the network,
which a minimal-knowledge proof does itself, with the arithmetic of `Ranges.lean`. The price of a cell in a
network's brute-force cost B is this rule's charge.

The cut points between the bins are not rational; the weights hold rational bounds of them (`bin_lo`,
`bin_hi`: entry `j - 1` bounds cut point `j`). The rule takes the box that holds the cell whatever the cut
points are within those bounds (position `p` between the lower bound of cut point `c[p]` and the upper
bound of cut point `c[p] + 1`), bounds every operation of the network over that box (`realBox`, the
general checker's bounds with an input of bounds) and applies the margin test for the cell's label. It
answers `false` for a cell with an end bin (those are not bounded), and for a cell whose inputs do not all
have one label.

It is charged twice the single rule's price of each operation (a lower and an upper bound) and the final
comparison.

`realCell_correct`: a cell the rule accepts has every input answered correctly, for every choice of cut
points within the table's bounds (`WithinTable`, CutPoints.lean), in increasing order. That is `CellRight`
(CellCount.lean): `CostM.rcell_cellRight`. With `Normal.cells_le_measure` that is the count.
-/

namespace CompactCheck

open CompactCheck.Normal

/-- **Every input of a cell the rule accepts is answered correctly**, for every choice of cut points within
    the table's bounds, in increasing order. -/
theorem realCell_correct {g : Graph} {w : Weights ℚ} {dw : DWeights} (hdw : dweights w = some dw)
    {task : RTask} {lo hi : Array ℚ} {c : List ℕ} (h : realCell g dw task lo hi c = some true)
    {q : ℕ → ℝ} (hq : WithinTable task.bins lo hi q) (hinc : Increasing task.bins q) {x : List ℝ}
    (hlen : x.length = c.length)
    (hx : ∀ p, p < c.length → x.getD p 0 ∈ bin task.bins q (c.getD p 0)) :
    CorrectAt g w task x := by
  unfold realCell at h
  cases hl : task.cellLabel c with
  | none => simp [hl] at h
  | some l =>
    cases hbx : cellBox task.bins lo hi c with
    | none => simp [hl, hbx] at h
    | some b =>
      simp only [hl, hbx] at h
      have hpos : c.length = task.positions := by
        unfold RTask.cellLabel at hl
        split_ifs at hl with hc
        exact hc
      unfold cellBox at hbx
      split_ifs at hbx with hall
      simp only [Option.some.injEq] at hbx
      subst hbx
      have hint : ∀ p, p < c.length → 0 < c.getD p 0 ∧ c.getD p 0 + 1 < task.bins := by
        intro p hp
        have hmem : c.getD p 0 ∈ c := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
          exact List.getElem_mem hp
        have := List.all_eq_true.mp hall _ hmem
        simpa using this
      have hlab : task.label x = l := by
        refine task.cellLabel_spec (fun j v => v ∈ bin task.bins q j ∧ j < task.bins) ?_ hl hlen ?_
        · intro i j v v' hij hv hv'
          exact bin_lt hinc hij hv'.2 hv.1 hv'.1
        · intro p hp
          exact ⟨hx p hp, by have := (hint p hp).2; omega⟩
      have hbox := realBox_correct hdw h (x := x.toArray) (by simp [hlen]) (by
        intro i hip
        have hi' : i < c.length := by simpa using hip
        have hb := hint i hi'
        have hmem := hx i hi'
        have h1 := lt_of_mem_bin hmem hb.1
        have h2 := le_of_mem_bin hmem hb.2
        have t1 := hq (c.getD i 0) hb.1 (by omega)
        have t2 := hq (c.getD i 0 + 1) (by omega) hb.2
        have e0 : x.toArray.getD i 0 = x.getD i 0 := by simp
        have e1 : (c.map fun j => lo.getD (j - 1) 0).toArray.getD i 0 = lo.getD (c.getD i 0 - 1) 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
        have e2 : (c.map fun j => hi.getD j 0).toArray.getD i 0 = hi.getD (c.getD i 0) 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
        rw [e0, e1, e2]
        have t2' : q (c.getD i 0 + 1) ≤ ((hi.getD (c.getD i 0) 0 : ℚ) : ℝ) := by
          have := t2.2
          simpa using this
        constructor <;> linarith [t1.1])
      obtain ⟨out, ho, hs, hlt, hmax⟩ := hbox
      refine ⟨by omega, out, ho, hs, ?_, ?_⟩
      · rw [hlab]
        exact hlt
      · rw [hlab]
        exact hmax

namespace CostM

/-- A run of `rcell` that answers `true`: the weights hold a table, and for every choice of cut points
    within its bounds, in increasing order, every input of the cell is answered correctly. -/
theorem rcell_correct {g : Graph} {task : RTask} {c : List Nat} {env : Env} {cst cst' : Cost}
    (h : (rcell g task c).run env cst = some (true, cst')) :
    ∃ lo hi, binTables env.weights = some (lo, hi) ∧
      ∀ q : ℕ → ℝ, WithinTable task.bins lo hi q → Increasing task.bins q →
        ∀ x : List ℝ, x.length = c.length →
          (∀ p, p < c.length → x.getD p 0 ∈ bin task.bins q (c.getD p 0)) →
          CorrectAt g env.weights task x := by
  have h' : (match dweights env.weights, binTables env.weights with
      | some dw, some t =>
        match realCellRun g dw task t.1 t.2 c with
        | some (b, k) => some (b, cst.add "cell" k)
        | none => none
      | _, _ => none) = some (true, cst') := h
  cases hdw : dweights env.weights with
  | none => simp [hdw] at h'
  | some dw =>
    cases ht : binTables env.weights with
    | none => simp [hdw, ht] at h'
    | some t =>
      simp only [hdw, ht] at h'
      cases hr : realCellRun g dw task t.1 t.2 c with
      | none => simp [hr] at h'
      | some p =>
        obtain ⟨b, k⟩ := p
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, -⟩ := h'
        refine ⟨t.1, t.2, rfl, fun q hq hinc x hlen hx => ?_⟩
        exact realCell_correct hdw (realCellRun_realCell hr) hq hinc hlen hx

/-- A cell `rcell` accepts is right. -/
theorem rcell_cellRight {g : Graph} {task : RTask} {c : List Nat} {env : Env} {cst cst' : Cost}
    (h : (rcell g task c).run env cst = some (true, cst')) : CellRight g env.weights task c := by
  obtain ⟨lo, hi, ht, hr⟩ := rcell_correct h
  intro lo' hi' ht' q hq hinc x hlen hx
  rw [ht] at ht'
  simp only [Option.some.injEq, Prod.mk.injEq] at ht'
  obtain ⟨rfl, rfl⟩ := ht'
  exact hr q hq hinc x hlen hx

end CostM

end CompactCheck
