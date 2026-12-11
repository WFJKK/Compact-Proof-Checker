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
* Counting by symmetry: finitely many maps `f k` of the inputs that keep a property (the elements
  of a group acting on the inputs, such as the permutations of the entries or the shifts of an
  image) group the inputs into classes `{f k r | k}`. With one representative per class, the
  inputs with the property are counted by the representatives that have it, each with the size
  of its class (`card_filter_eq_sum_card_image`); representatives of distinct classes that have
  the property give a lower bound (`sum_card_image_le_card_filter`); a class on which the maps
  act without repeats has as many members as there are maps
  (`card_image_eq_card_of_injective`).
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

section Orbits

variable {κ X : Type*} [Fintype κ] [DecidableEq X]

/-- Counting by symmetry. Let `f k` (`k : κ`, finitely many) be maps of the inputs that keep a
property (`P (f k x) ↔ P x`); the elements of a group acting on the inputs are such maps. If the
finite set `R` meets every class exactly once (every input is `f k r` for some `k` and exactly one
`r ∈ R`), the inputs with the property are counted by the representatives that have it, each with
the size of its class `{f k r | k : κ}`. -/
theorem card_filter_eq_sum_card_image [Fintype X] (f : κ → X → X) (P : X → Prop) [DecidablePred P]
    (hP : ∀ k x, P (f k x) ↔ P x) (R : Finset X) (hR : ∀ x, ∃! r, r ∈ R ∧ ∃ k, f k r = x) :
    (Finset.univ.filter P).card
      = ∑ r ∈ R.filter P, (Finset.univ.image fun k => f k r).card := by
  have hdisj : ((R.filter P : Finset X) : Set X).PairwiseDisjoint
      (fun r => Finset.univ.image fun k => f k r) := by
    intro r hr r' hr' hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨k', -, hk'⟩ := Finset.mem_image.1 hx'
    have hr0 := (Finset.mem_filter.1 (Finset.mem_coe.1 hr)).1
    have hr0' := (Finset.mem_filter.1 (Finset.mem_coe.1 hr')).1
    exact (hR (f k r)).unique ⟨hr0, k, rfl⟩ ⟨hr0', k', hk'⟩
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · intro hx
    obtain ⟨r, ⟨hr, k, hk⟩, -⟩ := hR x
    refine ⟨r, ⟨hr, ?_⟩, k, hk⟩
    rw [← hP k r, hk]
    exact hx
  · rintro ⟨r, ⟨-, hPr⟩, k, rfl⟩
    exact (hP k r).2 hPr

/-- A lower bound by symmetry, the form a checker can use: if every `f k` keeps the property, the
classes `{f k r | k}` of the members of `R` do not meet (`f k r = f k' r'` only for `r = r'`) and
every member of `R` has the property, the inputs with the property are at least the total size of
those classes. -/
theorem sum_card_image_le_card_filter [Fintype X] (f : κ → X → X) (P : X → Prop) [DecidablePred P]
    (hP : ∀ k x, P x → P (f k x)) (R : Finset X)
    (hR : ∀ r ∈ R, ∀ r' ∈ R, ∀ k k', f k r = f k' r' → r = r') (hRP : ∀ r ∈ R, P r) :
    ∑ r ∈ R, (Finset.univ.image fun k => f k r).card ≤ (Finset.univ.filter P).card := by
  refine sum_card_le_card_filter Finset.univ P R (fun r => Finset.univ.image fun k => f k r)
    ?_ (fun _ _ => Finset.subset_univ _) ?_
  · intro r hr r' hr' hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨k', -, hk'⟩ := Finset.mem_image.1 hx'
    exact hR r hr r' hr' k k' hk'.symm
  · intro r hr x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact hP k r (hRP r hr)

/-- A class of full size: when the maps give distinct images of `r` (`k ↦ f k r` injective), the
class of `r` has as many members as there are maps. -/
theorem card_image_eq_card_of_injective (f : κ → X → X) (r : X)
    (h : Function.Injective fun k => f k r) :
    (Finset.univ.image fun k => f k r).card = Fintype.card κ := by
  rw [Finset.card_image_of_injective _ h, Finset.card_univ]

end Orbits

end MechLib
