import Mathlib.Data.Fin.Tuple.Sort
import MechLib.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Order.Fin.Basic

/-!
# Sorted values move no more than the values

`sorted x k`: the `k`-th smallest coordinate of `x`, counted from `0` (the largest is
`sorted x (Fin.last _)`, the median of `2m + 1` numbers is `sorted x m`). Tasks such as the median,
the largest or the second largest value read such a coordinate.

* `sorted_monotone`: the sorted values increase.
* `sorted_le_of_le_card`: if at least `k + 1` coordinates are at most `c`, then `sorted x k ≤ c`;
  `le_sorted_of_le_card`: if at least `n - k` coordinates are at least `c`, then `c ≤ sorted x k`.
* `abs_sorted_sub_le`: if every coordinate moves by at most `ε`, every sorted value moves by at most
  `ε`: sorting does not stretch the largest change of a coordinate. A network that should output
  the median (or any value at a given rank) and is within `η` of it at a point stays within
  `η + 2ε` of it at every input within `ε` of that point, coordinate by coordinate, when it moves
  by at most `ε` itself.
-/

namespace MechLib

open Finset

variable {n : ℕ}

/-- The sorted values of `x`, smallest first. -/
noncomputable def sorted (x : Fin n → ℝ) : Fin n → ℝ := x ∘ Tuple.sort x

theorem sorted_monotone (x : Fin n → ℝ) : Monotone (sorted x) := Tuple.monotone_sort x

/-- If at least `k + 1` coordinates are at most `c`, the `k`-th smallest is at most `c`. -/
theorem sorted_le_of_le_card {x : Fin n → ℝ} {k : Fin n} {c : ℝ}
    (h : k.val + 1 ≤ (univ.filter fun i => x i ≤ c).card) : sorted x k ≤ c := by
  by_contra hlt
  push Not at hlt
  set σ := Tuple.sort x
  -- every coordinate at most `c` sits at a sorted position below `k`
  have hsub : (univ.filter fun i => x i ≤ c) ⊆ (Iio k).map σ.toEmbedding := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp only [mem_map, mem_Iio, Equiv.coe_toEmbedding]
    refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
    by_contra hk
    push Not at hk
    have h1 : sorted x k ≤ sorted x (σ.symm i) := sorted_monotone x hk
    have h2 : sorted x (σ.symm i) = x i := by simp [sorted, σ]
    linarith
  have hcard := card_le_card hsub
  rw [card_map, Fin.card_Iio] at hcard
  omega

/-- If at least `n - k` coordinates are at least `c`, the `k`-th smallest is at least `c`. -/
theorem le_sorted_of_le_card {x : Fin n → ℝ} {k : Fin n} {c : ℝ}
    (h : n - k.val ≤ (univ.filter fun i => c ≤ x i).card) : c ≤ sorted x k := by
  by_contra hlt
  push Not at hlt
  set σ := Tuple.sort x
  have hsub : (univ.filter fun i => c ≤ x i) ⊆ (Ioi k).map σ.toEmbedding := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp only [mem_map, mem_Ioi, Equiv.coe_toEmbedding]
    refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
    by_contra hk
    push Not at hk
    have h1 : sorted x (σ.symm i) ≤ sorted x k := sorted_monotone x hk
    have h2 : sorted x (σ.symm i) = x i := by simp [sorted, σ]
    linarith
  have hcard := card_le_card hsub
  rw [card_map, Fin.card_Ioi] at hcard
  have hk := k.isLt
  omega

/-- At least `k + 1` coordinates are at most the `k`-th smallest. -/
theorem le_card_le_sorted (x : Fin n → ℝ) (k : Fin n) :
    k.val + 1 ≤ (univ.filter fun i => x i ≤ sorted x k).card := by
  set σ := Tuple.sort x
  have hsub : (Iic k).map σ.toEmbedding ⊆ univ.filter fun i => x i ≤ sorted x k := by
    intro i hi
    simp only [mem_map, mem_Iic, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding] at hi ⊢
    obtain ⟨j, hj, rfl⟩ := hi
    exact sorted_monotone x hj
  have hcard := card_le_card hsub
  rw [card_map, Fin.card_Iic] at hcard
  omega

/-- At least `n - k` coordinates are at least the `k`-th smallest. -/
theorem le_card_sorted_le (x : Fin n → ℝ) (k : Fin n) :
    n - k.val ≤ (univ.filter fun i => sorted x k ≤ x i).card := by
  set σ := Tuple.sort x
  have hsub : (Ici k).map σ.toEmbedding ⊆ univ.filter fun i => sorted x k ≤ x i := by
    intro i hi
    simp only [mem_map, mem_Ici, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding] at hi ⊢
    obtain ⟨j, hj, rfl⟩ := hi
    exact sorted_monotone x hj
  have hcard := card_le_card hsub
  rw [card_map, Fin.card_Ici] at hcard
  omega

/-- Sorting does not stretch the largest change of a coordinate: if every coordinate moves by at
most `ε`, every sorted value moves by at most `ε`. -/
theorem abs_sorted_sub_le {x y : Fin n → ℝ} {ε : ℝ} (h : ∀ i, |x i - y i| ≤ ε) (k : Fin n) :
    |sorted x k - sorted y k| ≤ ε := by
  have up : ∀ x y : Fin n → ℝ, (∀ i, |x i - y i| ≤ ε) → sorted x k ≤ sorted y k + ε := by
    intro x y h
    refine sorted_le_of_le_card ((le_card_le_sorted y k).trans (card_le_card fun i hi => ?_))
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    have := (abs_le.1 (h i)).2
    linarith
  rw [abs_le]
  constructor
  · have := up y x (fun i => by rw [abs_sub_comm]; exact h i)
    linarith
  · have := up x y h
    linarith

end MechLib
