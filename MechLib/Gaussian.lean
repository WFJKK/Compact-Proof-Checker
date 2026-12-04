import MechLib.ReLU
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The standard normal distribution: tails, and GELU

`normalCdf x` is the probability that a standard normal variable is at most `x`.

* Tails: for `a ≥ 0`, the probability of a value at least `a` is at most `exp (-a² / 2)`
  (`stdNormal_real_Ici_le`), and so is the probability of a value at most `-a`
  (`stdNormal_real_Iic_neg_le`). In terms of the distribution function:
  `1 - normalCdf x ≤ exp (-x² / 2)` for `x ≥ 0` (`one_sub_normalCdf_le`) and
  `normalCdf (-a) ≤ exp (-a² / 2)` for `a ≥ 0` (`normalCdf_neg_le`).
* `gelu x = x * normalCdf x` is within `exp (-1 / 2)`, about 0.607, of ReLU everywhere
  (`abs_gelu_sub_relu_le`). The best constant is about 0.17; this one is what the tail bound above
  gives.
* The step behind it: `t * exp (-t² / 2) ≤ exp (-1 / 2)` for every `t` (`mul_exp_neg_sq_le`).

The tail bounds are Chernoff's bound (`ProbabilityTheory.measure_ge_le_exp_mul_mgf`) with the
moment generating function of the normal distribution (`ProbabilityTheory.mgf_gaussianReal`).
-/

namespace MechLib

open MeasureTheory ProbabilityTheory

/-- The distribution function of the standard normal distribution. -/
noncomputable def normalCdf (x : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic x)

theorem normalCdf_def (x : ℝ) : normalCdf x = (gaussianReal 0 1).real (Set.Iic x) := rfl

theorem normalCdf_nonneg (x : ℝ) : 0 ≤ normalCdf x := measureReal_nonneg

theorem normalCdf_le_one (x : ℝ) : normalCdf x ≤ 1 := measureReal_le_one

/-- The upper tail of the standard normal distribution: a value at least `a ≥ 0` has probability
at most `exp (-a² / 2)`. -/
theorem stdNormal_real_Ici_le {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real (Set.Ici a) ≤ Real.exp (-(a ^ 2) / 2) := by
  have hint : Integrable (fun ω : ℝ => Real.exp (a * id ω)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal a
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) a ha hint
  rw [mgf_gaussianReal HasLaw.id] at h
  have e : {ω : ℝ | a ≤ id ω} = Set.Ici a := rfl
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

/-- The lower tail: a value at most `-a`, with `a ≥ 0`, has probability at most
`exp (-a² / 2)`. -/
theorem stdNormal_real_Iic_neg_le {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real (Set.Iic (-a)) ≤ Real.exp (-(a ^ 2) / 2) := by
  have hint : Integrable (fun ω : ℝ => Real.exp (-a * id ω)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (-a)
  have h := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (t := -a) (-a)
    (neg_nonpos.2 ha) hint
  rw [mgf_gaussianReal HasLaw.id] at h
  have e : {ω : ℝ | id ω ≤ -a} = Set.Iic (-a) := rfl
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

/-- `normalCdf (-a) ≤ exp (-a² / 2)` for `a ≥ 0`. -/
theorem normalCdf_neg_le {a : ℝ} (ha : 0 ≤ a) : normalCdf (-a) ≤ Real.exp (-(a ^ 2) / 2) :=
  stdNormal_real_Iic_neg_le ha

/-- `1 - normalCdf x ≤ exp (-x² / 2)` for `x ≥ 0`. -/
theorem one_sub_normalCdf_le {x : ℝ} (hx : 0 ≤ x) : 1 - normalCdf x ≤ Real.exp (-(x ^ 2) / 2) := by
  have hc : (gaussianReal 0 1).real (Set.Iic x)ᶜ = 1 - (gaussianReal 0 1).real (Set.Iic x) :=
    probReal_compl_eq_one_sub measurableSet_Iic
  rw [normalCdf_def, ← hc, Set.compl_Iic]
  exact (measureReal_mono Set.Ioi_subset_Ici_self).trans (stdNormal_real_Ici_le hx)

/-- `t * exp (-t² / 2) ≤ exp (-1 / 2)` for every `t`. -/
theorem mul_exp_neg_sq_le (t : ℝ) :
    t * Real.exp (-(t ^ 2) / 2) ≤ Real.exp (-(1 / 2)) := by
  have h1 := Real.add_one_le_exp ((t ^ 2 - 1) / 2)
  have h2 : t ≤ Real.exp ((t ^ 2 - 1) / 2) := by nlinarith [sq_nonneg (t - 1)]
  calc t * Real.exp (-(t ^ 2) / 2)
      ≤ Real.exp ((t ^ 2 - 1) / 2) * Real.exp (-(t ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (-(1 / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- The Gaussian error linear unit, `x * normalCdf x`. -/
noncomputable def gelu (x : ℝ) : ℝ := x * normalCdf x

theorem gelu_def (x : ℝ) : gelu x = x * normalCdf x := rfl

/-- GELU is within `exp (-1 / 2)` of ReLU everywhere. -/
theorem abs_gelu_sub_relu_le (x : ℝ) : |gelu x - relu x| ≤ Real.exp (-(1 / 2)) := by
  rcases le_total 0 x with h | h
  · have ht := one_sub_normalCdf_le h
    have hc : 0 ≤ 1 - normalCdf x := by linarith [normalCdf_le_one x]
    have e : gelu x - relu x = -(x * (1 - normalCdf x)) := by
      rw [relu_of_nonneg h, gelu_def]
      ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg h hc)]
    exact (mul_le_mul_of_nonneg_left ht h).trans (mul_exp_neg_sq_le x)
  · have ha : 0 ≤ -x := neg_nonneg.2 h
    have ht := normalCdf_neg_le ha
    rw [neg_neg] at ht
    have e : gelu x - relu x = -(-x * normalCdf x) := by
      rw [relu_of_nonpos h, gelu_def]
      ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg ha (normalCdf_nonneg x))]
    exact (mul_le_mul_of_nonneg_left ht ha).trans (mul_exp_neg_sq_le (-x))

end MechLib
