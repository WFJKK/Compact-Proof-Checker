import MechLib.ReLU
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Bounds on a cone from its rays

A point of the cone spanned by rays `g i` is `x = ∑ i, a i • g i` with every `a i ≥ 0`. A quantity
linear in `x` is the same combination of its values at the rays (`sum_mul_sum_eq_sum_mul`). In a
network without biases every hidden quantity is positively homogeneous in `x`, and these lemmas
carry bounds linear in the coefficients `a` through affine maps and ReLU: each bound is a number per
ray, so a margin whose lower bound is positive at every ray is positive on the whole cone, out to
infinity, even where the units switch on and off inside it.

* `relu_sum_le`: ReLU of a combination with nonnegative coefficients is at most the combination of
  the ReLUs.
* `relu_le_sum_of_le_sum`: an upper bound `∑ a i * U i` passes through ReLU as `∑ a i * relu (U i)`.
* `sum_le_relu_of_sum_le`, `sum_mul_le_relu_of_sum_le`: a lower bound `∑ a i * L i` passes through
  ReLU as it is, or scaled by any `t` in `[0, 1]` (with `t = 0` the bound `0`).
* `sum_mul_le_sum_of_bounds`, `sum_of_bounds_le_sum_mul`: through a weighted sum `∑ j, w j * u j`,
  positive weights take the upper bounds and negative weights the lower ones.
* `pos_of_sum_mul_le`: a quantity at least `∑ a i * M i` with every `M i > 0` is positive when some
  `a i > 0`.
-/

namespace MechLib

open Finset

variable {κ ν : Type*}

/-- A linear form at a point of a cone is the combination of its values at the rays. -/
theorem sum_mul_sum_eq_sum_mul (s : Finset κ) (t : Finset ν) (a : κ → ℝ) (g : κ → ν → ℝ)
    (w : ν → ℝ) :
    ∑ k ∈ t, w k * ∑ i ∈ s, a i * g i k = ∑ i ∈ s, a i * ∑ k ∈ t, w k * g i k := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

/-- ReLU of a combination with nonnegative coefficients is at most the combination of the ReLUs. -/
theorem relu_sum_le (s : Finset κ) (a u : κ → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    relu (∑ i ∈ s, a i * u i) ≤ ∑ i ∈ s, a i * relu (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [relu_of_nonpos]
  | insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    have ha' : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (mem_insert_of_mem hi)
    calc relu (a j * u j + ∑ i ∈ s, a i * u i)
        ≤ relu (a j * u j) + relu (∑ i ∈ s, a i * u i) := relu_add_le _ _
      _ ≤ a j * relu (u j) + ∑ i ∈ s, a i * relu (u i) := by
        rw [relu_mul_of_nonneg (ha j (mem_insert_self j s))]
        exact add_le_add le_rfl (ih ha')

/-- An upper bound linear in the coefficients passes through ReLU, ray by ray. -/
theorem relu_le_sum_of_le_sum {s : Finset κ} {a U : κ → ℝ} {z : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (hz : z ≤ ∑ i ∈ s, a i * U i) : relu z ≤ ∑ i ∈ s, a i * relu (U i) :=
  (relu_le_relu hz).trans (relu_sum_le s a U ha)

/-- A lower bound linear in the coefficients passes through ReLU as it is (`z ≤ relu z`). -/
theorem sum_le_relu_of_sum_le {s : Finset κ} {a L : κ → ℝ} {z : ℝ}
    (hz : ∑ i ∈ s, a i * L i ≤ z) : ∑ i ∈ s, a i * L i ≤ relu z :=
  hz.trans (le_relu z)

/-- And scaled by any `t` in `[0, 1]`; `t = 0` gives the bound `0`, the better choice where the
lower bound is negative at some rays. -/
theorem sum_mul_le_relu_of_sum_le {s : Finset κ} {a L : κ → ℝ} {z t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hz : ∑ i ∈ s, a i * L i ≤ z) : ∑ i ∈ s, a i * (t * L i) ≤ relu z := by
  have e : ∑ i ∈ s, a i * (t * L i) = t * ∑ i ∈ s, a i * L i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  exact (mul_le_mul_of_nonneg_left hz ht0).trans (mul_le_relu ht0 ht1 z)

/-- Through a weighted sum, positive weights take the upper bounds and negative weights the lower
ones: an upper bound linear in the coefficients. -/
theorem sum_mul_le_sum_of_bounds (s : Finset κ) (t : Finset ν) {a : κ → ℝ} (w u : ν → ℝ)
    {L U : ν → κ → ℝ} (hl : ∀ j ∈ t, ∑ i ∈ s, a i * L j i ≤ u j)
    (hu : ∀ j ∈ t, u j ≤ ∑ i ∈ s, a i * U j i) :
    ∑ j ∈ t, w j * u j ≤ ∑ i ∈ s, a i * ∑ j ∈ t, (max (w j) 0 * U j i + min (w j) 0 * L j i) := by
  have each : ∀ j ∈ t, w j * u j ≤
      max (w j) 0 * ∑ i ∈ s, a i * U j i + min (w j) 0 * ∑ i ∈ s, a i * L j i := by
    intro j hj
    rcases le_total 0 (w j) with h | h
    · rw [max_eq_left h, min_eq_right h, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (hu j hj) h
    · rw [max_eq_right h, min_eq_left h, zero_mul, zero_add]
      exact mul_le_mul_of_nonpos_left (hl j hj) h
  refine (sum_le_sum each).trans (le_of_eq ?_)
  simp only [mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- And the lower bound linear in the coefficients. -/
theorem sum_of_bounds_le_sum_mul (s : Finset κ) (t : Finset ν) {a : κ → ℝ} (w u : ν → ℝ)
    {L U : ν → κ → ℝ} (hl : ∀ j ∈ t, ∑ i ∈ s, a i * L j i ≤ u j)
    (hu : ∀ j ∈ t, u j ≤ ∑ i ∈ s, a i * U j i) :
    ∑ i ∈ s, a i * ∑ j ∈ t, (max (w j) 0 * L j i + min (w j) 0 * U j i) ≤ ∑ j ∈ t, w j * u j := by
  have h := sum_mul_le_sum_of_bounds s t (fun j => -w j) u hl hu
  have e1 : ∑ j ∈ t, -w j * u j = -∑ j ∈ t, w j * u j := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by ring
  have e2 : ∑ i ∈ s, a i * ∑ j ∈ t, (max (-w j) 0 * U j i + min (-w j) 0 * L j i) =
      -∑ i ∈ s, a i * ∑ j ∈ t, (max (w j) 0 * L j i + min (w j) 0 * U j i) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rcases le_total 0 (w j) with h | h
    · rw [max_eq_right (neg_nonpos.2 h), min_eq_left (neg_nonpos.2 h), max_eq_left h,
        min_eq_right h]
      ring
    · rw [max_eq_left (neg_nonneg.2 h), min_eq_right (neg_nonneg.2 h), max_eq_right h,
        min_eq_left h]
      ring
  rw [e1, e2] at h
  linarith

/-- A quantity at least `∑ a i * M i`, with every `M i > 0` and every `a i ≥ 0`, is positive when
some `a i` is positive: a margin positive at every ray is positive on the cone. -/
theorem pos_of_sum_mul_le {s : Finset κ} {a M : κ → ℝ} {m : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (hM : ∀ i ∈ s, 0 < M i) {k : κ} (hk : k ∈ s) (hak : 0 < a k) (h : ∑ i ∈ s, a i * M i ≤ m) :
    0 < m := by
  have hpos : 0 < ∑ i ∈ s, a i * M i :=
    sum_pos' (fun i hi => mul_nonneg (ha i hi) (hM i hi).le) ⟨k, hk, mul_pos hak (hM k hk)⟩
  linarith

end MechLib
