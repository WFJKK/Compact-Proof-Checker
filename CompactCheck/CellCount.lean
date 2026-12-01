import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import CompactCheck.CellRule

/-!
# Counting cells

A cell of a network on real inputs is one bin per position, so it is written like an input of a network on
tokens: a list of `positions` numbers below `bins`. `numCellsRight` counts the cells on which the network
answers every real input correctly, as `numCorrect` counts inputs. A checker's soundness can be proved
against it the way it is proved against `numCorrect`, with lists of inputs, boxes and `countP`;
`SpecReal.lean` turns that count into a bound on the probability of a correct answer.

This file is the bridge from the list of all cells to a finite set of functions, which is what the measure
theory of `Normal.lean` works with.
-/

namespace CompactCheck

open CompactCheck.Normal

/-- Every real input of the cell `c` (one bin per position) is answered correctly, for every choice of cut
    points within the bounds the weights hold, in increasing order. -/
def CellRight (g : Graph) (w : Weights ℚ) (task : RTask) (c : Input) : Prop :=
  ∀ lo hi, binTables w = some (lo, hi) →
    ∀ q : ℕ → ℝ, WithinTable task.bins lo hi q → Increasing task.bins q →
      ∀ x : List ℝ, x.length = c.length →
        (∀ p, p < c.length → x.getD p 0 ∈ bin task.bins q (c.getD p 0)) → CorrectAt g w task x

open Classical in
/-- The number of cells on which the network answers every real input correctly. -/
noncomputable def numCellsRight (g : Graph) (w : Weights ℚ) (task : RTask) : Nat :=
  (allInputs task.space).countP fun c => decide (CellRight g w task c)

/-- A cell `rcell` accepts is right. -/
theorem CostM.rcell_cellRight {g : Graph} {task : RTask} {c : List Nat} {env : Env} {cst cst' : Cost}
    (h : (CostM.rcell g task c).run env cst = some (true, cst')) : CellRight g env.weights task c := by
  obtain ⟨lo, hi, ht, hr⟩ := CostM.rcell_correct h
  intro lo' hi' ht' q hq hinc x hlen hx
  rw [ht] at ht'
  simp only [Option.some.injEq, Prod.mk.injEq] at ht'
  obtain ⟨rfl, rfl⟩ := ht'
  exact hr q hq hinc x hlen hx

/-! ## The list of all inputs of a space -/

theorem mem_allInputs : ∀ {space : List Nat} {x : Input},
    x ∈ allInputs space ↔ List.Forall₂ (· < ·) x space
  | [], x => by
    simp only [allInputs, List.mem_singleton]
    constructor
    · rintro rfl
      exact List.Forall₂.nil
    · intro h
      cases h
      rfl
  | v :: vs, x => by
    simp only [allInputs, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨t, ht, y, hy, rfl⟩
      exact List.Forall₂.cons ht (mem_allInputs.mp hy)
    · intro h
      cases h with
      | cons ht hrest => exact ⟨_, ht, _, mem_allInputs.mpr hrest, rfl⟩

theorem allInputs_nodup : ∀ (space : List Nat), (allInputs space).Nodup
  | [] => by simp [allInputs]
  | v :: vs => by
    simp only [allInputs]
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => (allInputs_nodup vs).map (fun a b h => by simpa using h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := v))
    intro s t _ _ hst
    simp only [Function.onFun]
    rw [List.disjoint_left]
    rintro x hx hx'
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y', _, hy'⟩ := List.mem_map.mp hx'
    simp only [List.cons.injEq] at hy'
    exact hst hy'.1.symm

/-- The cells as functions and as lists: the number of functions with a property is the number of lists
    of the space with it. -/
theorem card_filter_eq_countP {n K : ℕ} (P : Input → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Fin n → Fin K)).filter fun f => P (List.ofFn fun i => (f i : ℕ))).card =
      (allInputs (List.replicate n K)).countP fun c => decide (P c) := by
  classical
  have hnd := allInputs_nodup (List.replicate n K)
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  apply Finset.card_bij (fun f _ => List.ofFn fun i => (f i : ℕ))
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨mem_allInputs.mpr ?_, hf⟩
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simp
  · intro f _ f' _ h
    funext i
    have := congrArg (fun l => l.getD i 0) h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      Option.getD_some] at this
    exact Fin.ext this
  · intro c hc
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hc
    obtain ⟨hmem, hP⟩ := hc
    have hf2 := mem_allInputs.mp hmem
    rw [List.forall₂_iff_get] at hf2
    obtain ⟨hlen, hlt⟩ := hf2
    simp only [List.length_replicate] at hlen
    have hlt' : ∀ i : Fin n, c.getD i 0 < K := by
      intro i
      have hi : (i : ℕ) < c.length := by omega
      have := hlt i hi (by simp)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
    have hc' : (List.ofFn fun i : Fin n => c.getD i 0) = c := by
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    refine ⟨fun i => ⟨c.getD i 0, hlt' i⟩, ?_, hc'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hc']
    exact hP

end CompactCheck
