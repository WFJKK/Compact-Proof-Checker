import MechLib.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card

/-!
# Symmetry and counting

* A property of tuples that does not depend on the order of the entries holds for every tuple
  once it holds for the sorted ones (`forall_of_forall_monotone`); the same for a function with
  values that do not depend on the order (`eq_apply_sorted`).
* A function invariant under a transformation of its inputs takes the same value on an input and
  on its image (`apply_eq_of_invariant`), so a property that only looks at the value moves with
  it.
* Counting: the elements of a finite set that satisfy a property are those of the set less those
  that do not (`card_filter_eq_card_sub`); pieces that do not overlap, each inside the set and
  each satisfying the property throughout, count at least their total (`sum_card_le_card_filter`).
-/

namespace MechLib

open Finset

/-- A property of tuples that is unchanged when the entries are reordered holds for every tuple if
it holds for the sorted ones. -/
theorem forall_of_forall_monotone {α : Type*} [LinearOrder α] {n : ℕ} {P : (Fin n → α) → Prop}
    (hinv : ∀ (x : Fin n → α) (σ : Equiv.Perm (Fin n)), P (x ∘ σ) → P x)
    (hsorted : ∀ x : Fin n → α, Monotone x → P x) (x : Fin n → α) : P x :=
  hinv x (Tuple.sort x) (hsorted _ (Tuple.monotone_sort x))

/-- A function of tuples that is unchanged when the entries are reordered takes, on any tuple, the
value it takes on the sorted tuple. -/
theorem eq_apply_sorted {α β : Type*} [LinearOrder α] {n : ℕ} {f : (Fin n → α) → β}
    (hinv : ∀ (x : Fin n → α) (σ : Equiv.Perm (Fin n)), f (x ∘ σ) = f x) (x : Fin n → α) :
    f x = f (x ∘ Tuple.sort x) :=
  (hinv x (Tuple.sort x)).symm

/-- A function unchanged by a transformation `g` of its inputs takes the same value on `x` and on
`g x`. -/
theorem apply_eq_of_invariant {X β : Type*} {f : X → β} {g : X → X} (h : ∀ x, f (g x) = f x)
    (x : X) : f (g x) = f x := h x

/-- The elements of a finite set that satisfy a property: all of them less those that do not. -/
theorem card_filter_eq_card_sub {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card = s.card - (s.filter fun a => ¬P a).card := by
  have := Finset.card_filter_add_card_filter_not (s := s) P
  omega

/-- Pieces that do not overlap, each inside `s` and each satisfying the property throughout, count
at least the sum of their sizes among the elements of `s` that satisfy it. -/
theorem sum_card_le_card_filter {α κ : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] (K : Finset κ) (T : κ → Finset α)
    (hdisj : (K : Set κ).PairwiseDisjoint T) (hsub : ∀ k ∈ K, T k ⊆ s)
    (hP : ∀ k ∈ K, ∀ a ∈ T k, P a) : ∑ k ∈ K, (T k).card ≤ (s.filter P).card := by
  classical
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨k, hk, hak⟩ := Finset.mem_biUnion.1 ha
  exact Finset.mem_filter.2 ⟨hsub k hk hak, hP k hk a hak⟩

end MechLib
