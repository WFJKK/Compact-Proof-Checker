import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Caps of directions inside cones

The cap around a unit vector `u` (`∑ uᵢ² = 1`) with `0 < c` is the set of points `x ≠ 0` with
`c ‖x‖ ≤ u·x`: the directions within the angle `arccos c` of `u`. A cap is a cone. These say when
a cap lies inside a cone cut out by half-spaces through the origin, so that a probability bound for
the cap bounds the cone from below.

* Cauchy and Schwarz with a unit vector: `(w·u)² ≤ ‖w‖²` (`sq_sum_mul_le_of_unit`).
* The cap lies in the half-space `w·x > 0` when `0 < w·u` and `(1 - c²) ‖w‖² < (w·u)²`
  (`sum_mul_pos_of_mem_cap`): both conditions are rational in `u`, `w` and `c²`.
* So it lies in the cone `{x | w_k·x > 0 for every k ∈ S}` when each `w_k` meets them
  (`cap_subset_setOf_forall_pos`).
-/

namespace MechLib

open Real Finset

variable {ι : Type*} [Fintype ι]

/-- Cauchy and Schwarz with a unit vector: `(∑ w u)² ≤ ∑ w²` when `∑ u² = 1`. -/
theorem sq_sum_mul_le_of_unit {u w : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    (∑ i, w i * u i) ^ 2 ≤ ∑ i, w i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w u
  rwa [hu, mul_one] at this

/-- A cap of directions around a unit vector `u`, the points `x ≠ 0` with `c ‖x‖ ≤ u·x`, lies in the
open half-space `w·x > 0` when `0 < c`, `0 < w·u` and `(1 - c²) ‖w‖² < (w·u)²`. -/
theorem sum_mul_pos_of_mem_cap {u w x : ι → ℝ} {c : ℝ} (hu : ∑ i, u i ^ 2 = 1) (hc : 0 < c)
    (hwu : 0 < ∑ i, w i * u i) (hcap : (1 - c ^ 2) * ∑ i, w i ^ 2 < (∑ i, w i * u i) ^ 2)
    (hx : x ≠ 0) (hxc : c * √(∑ i, x i ^ 2) ≤ ∑ i, u i * x i) : 0 < ∑ i, w i * x i := by
  have hX : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hi' : x i ≠ 0 := by simpa using hi
    have : 0 < x i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi'))
    exact lt_of_lt_of_le this
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  -- the parts of `w` and `x` across `u`, and Cauchy and Schwarz on them
  have e1 : ∑ i, (w i - (∑ j, w j * u j) * u i) * (x i - (∑ j, u j * x j) * u i)
      = ∑ i, w i * x i - (∑ j, u j * x j) * (∑ j, w j * u j) := by
    have h : ∀ i, (w i - (∑ j, w j * u j) * u i) * (x i - (∑ j, u j * x j) * u i)
        = w i * x i - (∑ j, u j * x j) * (w i * u i) - (∑ j, w j * u j) * (u i * x i)
          + (∑ j, u j * x j) * (∑ j, w j * u j) * u i ^ 2 := fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
    ring
  have e2 : ∑ i, (w i - (∑ j, w j * u j) * u i) ^ 2 = ∑ i, w i ^ 2 - (∑ j, w j * u j) ^ 2 := by
    have h : ∀ i, (w i - (∑ j, w j * u j) * u i) ^ 2
        = w i ^ 2 - 2 * (∑ j, w j * u j) * (w i * u i) + (∑ j, w j * u j) ^ 2 * u i ^ 2 :=
      fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
    ring
  have e3 : ∑ i, (x i - (∑ j, u j * x j) * u i) ^ 2 = ∑ i, x i ^ 2 - (∑ j, u j * x j) ^ 2 := by
    have h : ∀ i, (x i - (∑ j, u j * x j) * u i) ^ 2
        = x i ^ 2 - 2 * (∑ j, u j * x j) * (u i * x i) + (∑ j, u j * x j) ^ 2 * u i ^ 2 :=
      fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
    ring
  have hcs : (∑ i, (w i - (∑ j, w j * u j) * u i) * (x i - (∑ j, u j * x j) * u i)) ^ 2
      ≤ (∑ i, (w i - (∑ j, w j * u j) * u i) ^ 2) * ∑ i, (x i - (∑ j, u j * x j) * u i) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hWb : 0 ≤ ∑ i, (w i - (∑ j, w j * u j) * u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [e1, e2, e3] at hcs
  rw [e2] at hWb
  generalize ∑ j, u j * x j = a at *
  generalize ∑ j, w j * u j = b at *
  generalize ∑ j, w j ^ 2 = W at *
  generalize ∑ j, x j ^ 2 = X at *
  generalize ∑ j, w j * x j = p at *
  have hsX : √X ^ 2 = X := Real.sq_sqrt hX.le
  have ha0 : 0 < a := lt_of_lt_of_le (mul_pos hc (Real.sqrt_pos.2 hX)) hxc
  have ha2 : c ^ 2 * X ≤ a ^ 2 := by
    have h1 : 0 ≤ c * √X := by positivity
    have h2 : (c * √X) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ h1 hxc 2
    rw [mul_pow, hsX] at h2
    exact h2
  have hc2 : 0 < c ^ 2 := by positivity
  have hXa : c ^ 2 * (X - a ^ 2) ≤ a ^ 2 * (1 - c ^ 2) := by nlinarith
  have hkey : c ^ 2 * ((W - b ^ 2) * (X - a ^ 2)) < c ^ 2 * (a * b) ^ 2 := by
    have h1 : c ^ 2 * ((W - b ^ 2) * (X - a ^ 2)) ≤ (W - b ^ 2) * (a ^ 2 * (1 - c ^ 2)) := by
      nlinarith
    have h2 : (W - b ^ 2) * (1 - c ^ 2) < b ^ 2 * c ^ 2 := by nlinarith
    have ha2' : 0 < a ^ 2 := by positivity
    nlinarith
  have hlt : (W - b ^ 2) * (X - a ^ 2) < (a * b) ^ 2 := lt_of_mul_lt_mul_left hkey hc2.le
  by_contra hp
  push Not at hp
  have hab : 0 < a * b := mul_pos ha0 hwu
  have : (a * b) ^ 2 ≤ (p - a * b) ^ 2 := by nlinarith
  linarith

/-- A cap of directions around a unit vector `u` lies in a cone cut out by half-spaces `w_k·x > 0`
(`k ∈ S`) when it lies in each of them (`sum_mul_pos_of_mem_cap`). -/
theorem cap_subset_setOf_forall_pos {κ : Type*} (S : Finset κ) {u : ι → ℝ} {w : κ → ι → ℝ}
    {c : ℝ} (hu : ∑ i, u i ^ 2 = 1) (hc : 0 < c)
    (hw : ∀ k ∈ S, 0 < ∑ i, w k i * u i ∧
      (1 - c ^ 2) * ∑ i, w k i ^ 2 < (∑ i, w k i * u i) ^ 2) :
    {x : ι → ℝ | x ≠ 0 ∧ c * √(∑ i, x i ^ 2) ≤ ∑ i, u i * x i} ⊆
      {x | ∀ k ∈ S, 0 < ∑ i, w k i * x i} :=
  fun _ hx k hk => sum_mul_pos_of_mem_cap hu hc (hw k hk).1 (hw k hk).2 hx.1 hx.2

end MechLib
