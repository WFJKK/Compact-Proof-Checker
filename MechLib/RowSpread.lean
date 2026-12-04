import MechLib.Basic

/-!
# The spread of a row, through a product

The spread of a vector `u` is the largest difference `u i - u j`. A number `D` bounds it when
`u i - u j ≤ D` for all `i`, `j`. For a combination `∑ k, a k * B k ·` of rows `B k`, each with
spread at most `D k`:

* `sum_mul_sub_le_sum_abs_mul`: the combination has spread at most `∑ k, |a k| * D k`;
* `sum_mul_sub_le_of_summary`: the same after taking a summary `H` out of the coefficients,
  `∑ k, H k * (B k i - B k j)` bounded apart and the rest with `∑ k, |a k - H k| * D k`;
* `spread_le_two_mul_of_abs_le`: a vector with entries of size at most `c` has spread at most
  `2 * c`;
* `abs_sub_le_of_spread`: a spread bound is a bound on `|u i - u j|`;
* `spread_add`, `spread_smul`: spreads of sums and multiples.

For a product of matrices `A * B`, row `r` of the product is the combination of the rows of `B`
with the coefficients `A r ·`, so the first two give its spread; applying them again gives the
spread of a longer product.
-/

namespace MechLib

open Finset

variable {K J : Type*}

/-- A spread bound is a bound on the absolute difference. -/
theorem abs_sub_le_of_spread {u : J → ℝ} {D : ℝ} (h : ∀ i j, u i - u j ≤ D) (i j : J) :
    |u i - u j| ≤ D :=
  abs_le.2 ⟨by linarith [h j i], h i j⟩

/-- Entries of size at most `c` differ by at most `2 * c`. -/
theorem spread_le_two_mul_of_abs_le {u : J → ℝ} {c : ℝ} (h : ∀ i, |u i| ≤ c) (i j : J) :
    u i - u j ≤ 2 * c := by
  have hi := (abs_le.1 (h i)).2
  have hj := (abs_le.1 (h j)).1
  linarith

/-- The spread of a combination of rows: if row `k` of `B` has spread at most `D k`, then
`∑ k, a k * B k i - ∑ k, a k * B k j ≤ ∑ k, |a k| * D k`. -/
theorem sum_mul_sub_le_sum_abs_mul (t : Finset K) (a : K → ℝ) (B : K → J → ℝ) (D : K → ℝ)
    (hD : ∀ k ∈ t, ∀ i j, B k i - B k j ≤ D k) (i j : J) :
    ∑ k ∈ t, a k * B k i - ∑ k ∈ t, a k * B k j ≤ ∑ k ∈ t, |a k| * D k := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k hk
  have habs : |B k i - B k j| ≤ D k := abs_sub_le_of_spread (hD k hk) i j
  calc a k * B k i - a k * B k j = a k * (B k i - B k j) := by ring
    _ ≤ |a k * (B k i - B k j)| := le_abs_self _
    _ = |a k| * |B k i - B k j| := abs_mul _ _
    _ ≤ |a k| * D k := mul_le_mul_of_nonneg_left habs (abs_nonneg _)

/-- The same with a summary `H` taken out of the coefficients: the part with `H` is bounded by
`S`, and the rest by the spreads with the smaller coefficients `a k - H k`. -/
theorem sum_mul_sub_le_of_summary (t : Finset K) (a H : K → ℝ) (B : K → J → ℝ) (D : K → ℝ)
    (hD : ∀ k ∈ t, ∀ i j, B k i - B k j ≤ D k) {S : ℝ} (i j : J)
    (hS : ∑ k ∈ t, H k * B k i - ∑ k ∈ t, H k * B k j ≤ S) :
    ∑ k ∈ t, a k * B k i - ∑ k ∈ t, a k * B k j ≤ S + ∑ k ∈ t, |a k - H k| * D k := by
  have h := sum_mul_sub_le_sum_abs_mul t (fun k => a k - H k) B D hD i j
  have e1 : ∑ k ∈ t, (a k - H k) * B k i = ∑ k ∈ t, a k * B k i - ∑ k ∈ t, H k * B k i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k ∈ t, (a k - H k) * B k j = ∑ k ∈ t, a k * B k j - ∑ k ∈ t, H k * B k j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e1, e2] at h
  linarith

/-- For every row of a product: if every row of `B` has spread at most `D k` and
`∑ k, |A r k| * D k ≤ E` for every row `r` of `A`, then every row of the product has spread at
most `E`. -/
theorem spread_mul {R : Type*} (t : Finset K) (A : R → K → ℝ) (B : K → J → ℝ) (D : K → ℝ) {E : ℝ}
    (hD : ∀ k ∈ t, ∀ i j, B k i - B k j ≤ D k) (hE : ∀ r, ∑ k ∈ t, |A r k| * D k ≤ E)
    (r : R) (i j : J) : ∑ k ∈ t, A r k * B k i - ∑ k ∈ t, A r k * B k j ≤ E :=
  le_trans (sum_mul_sub_le_sum_abs_mul t (A r) B D hD i j) (hE r)

/-- The spread of a sum is at most the sum of the spreads. -/
theorem spread_add {u v : J → ℝ} {D E : ℝ} (hu : ∀ i j, u i - u j ≤ D) (hv : ∀ i j, v i - v j ≤ E)
    (i j : J) : (u i + v i) - (u j + v j) ≤ D + E := by
  linarith [hu i j, hv i j]

/-- The spread of a multiple. -/
theorem spread_smul {u : J → ℝ} {D : ℝ} (hu : ∀ i j, u i - u j ≤ D) (c : ℝ) (i j : J) :
    c * u i - c * u j ≤ |c| * D := by
  have habs := abs_sub_le_of_spread hu i j
  calc c * u i - c * u j = c * (u i - u j) := by ring
    _ ≤ |c * (u i - u j)| := le_abs_self _
    _ = |c| * |u i - u j| := abs_mul _ _
    _ ≤ |c| * D := mul_le_mul_of_nonneg_left habs (abs_nonneg _)

end MechLib
