import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.BigOperators.Group.List.Basic
import CompactCheck.Kit.Logic

/-!
# The checker kit: from a checker's count to a count of inputs

A checker's count is a sum of verdicts: `I.countB ok` is one for a true verdict, `I.nscale k ok` is
`k`. What a soundness proof shows about it is a bound by a count of inputs with a property, `countP`
over the list of all inputs (`allInputs`), which is how `numCorrect` and `numCellsRight` are
written. Every accepted proof proved its own form of the two steps below; this file proves them
once.

- One verdict per input (`sum_cond_one_le_countP`): the inputs with a true verdict have the
  property.
- One verdict for a group of inputs (`sum_cond_length_le_countP`): a true verdict for a group means
  every input of the group is in the list and has the property, and no input is in two groups or
  twice in one. Then the verdicts, each worth its group's size, add up to at most the count.

And facts about the list of all inputs: its length, that no input is in it twice, and what is in it.
-/

namespace CompactCheck.Kit

open CompactCheck

variable {α ι : Type}

/-! ## Sums of verdicts -/

/-- One verdict per element: the elements with a true verdict have the property, so the number of
    true verdicts is at most the number of elements with it. -/
theorem sum_cond_one_le_countP (xs : List α) (ok : α → Bool) (P : α → Bool)
    (h : ∀ x ∈ xs, ok x = true → P x = true) :
    (xs.map fun x => cond (ok x) 1 0).sum ≤ xs.countP P := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.countP_cons]
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    cases hx : ok x
    · simp only [Bool.cond_false]
      omega
    · have hP := h x List.mem_cons_self hx
      simp only [Bool.cond_true, hP, ite_true]
      omega

/-- The sum of the sizes of the groups with a true verdict is the length of the list of their
    elements. -/
theorem sum_cond_length_eq (L : List ι) (ok : ι → Bool) (cells : ι → List α) :
    (L.map fun i => cond (ok i) (cells i).length 0).sum = ((L.filter ok).flatMap cells).length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    cases ok i <;> simp

/-- One verdict per group of elements, worth the group's size. When the groups with a true
    verdict hold only elements of `xs` with the property, and no element is in two of those
    groups or twice in one, the verdicts add up to at most the number of elements of `xs` with
    the property. -/
theorem sum_cond_length_le_countP (xs : List α) (P : α → Bool) (L : List ι) (ok : ι → Bool)
    (cells : ι → List α) (hnd : ((L.filter ok).flatMap cells).Nodup)
    (h : ∀ i ∈ L, ok i = true → ∀ x ∈ cells i, x ∈ xs ∧ P x = true) :
    (L.map fun i => cond (ok i) (cells i).length 0).sum ≤ xs.countP P := by
  rw [sum_cond_length_eq, List.countP_eq_length_filter]
  apply List.Subperm.length_le
  apply hnd.subperm
  intro x hx
  obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.mp hx
  have hi' := List.mem_filter.mp hi
  obtain ⟨hxs, hP⟩ := h i hi'.1 hi'.2 x hxi
  exact List.mem_filter.mpr ⟨hxs, hP⟩

/-- `sum_cond_length_le_countP` when the groups' verdicts are not looked at: every group, with or
    without a true verdict, holds only elements with the property, and the groups do not overlap. -/
theorem sum_length_le_countP (xs : List α) (P : α → Bool) (L : List ι) (cells : ι → List α)
    (hnd : (L.flatMap cells).Nodup) (h : ∀ i ∈ L, ∀ x ∈ cells i, x ∈ xs ∧ P x = true) :
    (L.map fun i => (cells i).length).sum ≤ xs.countP P := by
  have := sum_cond_length_le_countP xs P L (fun _ => true) cells (by simpa using hnd)
    fun i hi _ => h i hi
  simpa using this

/-! ## The list of all inputs -/

theorem mem_allInputs_iff : ∀ {space : List Nat} {x : Input},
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
      exact List.Forall₂.cons ht (mem_allInputs_iff.mp hy)
    · intro h
      cases h with
      | cons ht hrest => exact ⟨_, ht, _, mem_allInputs_iff.mpr hrest, rfl⟩

theorem nodup_allInputs : ∀ (space : List Nat), (allInputs space).Nodup
  | [] => by simp [allInputs]
  | v :: vs => by
    simp only [allInputs]
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => (nodup_allInputs vs).map (fun a b h => by simpa using h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := v))
    intro s t _ _ hst
    simp only [Function.onFun]
    rw [List.disjoint_left]
    rintro x hx hx'
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y', _, hy'⟩ := List.mem_map.mp hx'
    simp only [List.cons.injEq] at hy'
    exact hst hy'.1.symm

theorem length_allInputs : ∀ (space : List Nat), (allInputs space).length = space.prod
  | [] => by simp [allInputs]
  | v :: vs => by
    simp only [allInputs, List.length_flatMap, List.length_map, length_allInputs vs, List.prod_cons]
    simp [List.sum_replicate, List.map_const', List.length_range]

/-- A count over all inputs, by the first position: for each value of it, a count over the rest. -/
theorem countP_allInputs_cons (v : Nat) (vs : List Nat) (P : Input → Bool) :
    (allInputs (v :: vs)).countP P =
      ((List.range v).map fun t => (allInputs vs).countP fun x => P (t :: x)).sum := by
  simp only [allInputs, List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [List.countP_map, Function.comp_def]

end CompactCheck.Kit
