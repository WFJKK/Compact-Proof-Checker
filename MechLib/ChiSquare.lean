import MechLib.GaussianLinear
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The size of a normal vector: the chi-square law's tails

For independent standard normal numbers `x i` (`n = card ι` of them), `∑ xᵢ²` has the chi-square law
with `n` degrees of freedom: its mean is `n` and it rarely strays far from it.

* For a standard normal `Z` and `l < 1/2`: `exp (l Z²)` is integrable
  (`integrable_exp_mul_sq_gaussianReal`) with mean `1 / √(1 - 2l)`
  (`integral_exp_mul_sq_gaussianReal`).
* For the sum: `E[exp (l ∑ xᵢ²)] = (1 / √(1 - 2l))ⁿ` (`integral_exp_mul_sum_sq_stdGaussianPi`).
* The tails (Chernoff): `P(∑ xᵢ² ≥ n s) ≤ (√(s exp (1 - s)))ⁿ` for `s ≥ 1`
  (`stdGaussianPi_real_sum_sq_ge_le`) and `P(∑ xᵢ² ≤ n s) ≤ (√(s exp (1 - s)))ⁿ` for `0 < s ≤ 1`
  (`stdGaussianPi_real_sum_sq_le_le`). So `‖x‖` stays near `√n`: for `n = 10`,
  `P(‖x‖² ≥ 30) ≤ 0.0111`.
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

private theorem gaussianPDFReal_mul_exp (l z : ℝ) :
    gaussianPDFReal 0 1 z * rexp (l * z ^ 2) = (√(2 * π))⁻¹ * rexp (-(1 / 2 - l) * z ^ 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- `exp (l Z²)` is integrable for a standard normal `Z` when `l < 1/2`. -/
theorem integrable_exp_mul_sq_gaussianReal {l : ℝ} (hl : l < 1 / 2) :
    Integrable (fun z => rexp (l * z ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have h := (integrable_exp_neg_mul_sq (b := 1 / 2 - l) (by linarith)).const_mul (√(2 * π))⁻¹
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [gaussianPDF, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_mul_exp]

/-- `E[exp (l Z²)] = 1 / √(1 - 2l)` for a standard normal `Z` and `l < 1/2`. -/
theorem integral_exp_mul_sq_gaussianReal {l : ℝ} (hl : l < 1 / 2) :
    ∫ z, rexp (l * z ^ 2) ∂(gaussianReal 0 1) = (√(1 - 2 * l))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, gaussianPDFReal_mul_exp]
  rw [integral_const_mul, integral_gaussian]
  have h1 : 0 < 1 / 2 - l := by linarith
  have h2 : 0 < 1 - 2 * l := by linarith
  rw [show π / (1 / 2 - l) = 2 * π / (1 - 2 * l) by field_simp,
    Real.sqrt_div (by positivity)]
  have h3 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h4 : 0 < √(1 - 2 * l) := Real.sqrt_pos.2 h2
  field_simp

variable {ι : Type*} [Fintype ι]

/-- `exp (l ∑ xᵢ²)` is integrable for independent standard normal `xᵢ` when `l < 1/2`. -/
theorem integrable_exp_mul_sum_sq_stdGaussianPi {l : ℝ} (hl : l < 1 / 2) :
    Integrable (fun x : ι → ℝ => rexp (l * ∑ i, x i ^ 2))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have h := Integrable.fintype_prod (f := fun (_ : ι) (z : ℝ) => rexp (l * z ^ 2))
    (μ := fun _ : ι => gaussianReal 0 1) (fun _ => integrable_exp_mul_sq_gaussianReal hl)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Finset.mul_sum, Real.exp_sum]

/-- The moment generating function of `∑ xᵢ²` (chi-square with `n = card ι` degrees of freedom):
`E[exp (l ∑ xᵢ²)] = (1 / √(1 - 2l))ⁿ` for `l < 1/2`. -/
theorem integral_exp_mul_sum_sq_stdGaussianPi {l : ℝ} (hl : l < 1 / 2) :
    ∫ x : ι → ℝ, rexp (l * ∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ((√(1 - 2 * l))⁻¹) ^ Fintype.card ι := by
  have e : ∀ x : ι → ℝ, rexp (l * ∑ i, x i ^ 2) = ∏ i, rexp (l * x i ^ 2) := by
    intro x
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (f := fun (_ : ι) (z : ℝ) => rexp (l * z ^ 2))]
  simp [integral_exp_mul_sq_gaussianReal hl]

private theorem chernoff_value {s : ℝ} (hs : 0 < s) (n : ℕ) :
    rexp (-((1 - 1 / s) / 2) * ((n : ℝ) * s)) * ((√(1 - 2 * ((1 - 1 / s) / 2)))⁻¹) ^ n
      = (√(s * rexp (1 - s))) ^ n := by
  have e1 : 1 - 2 * ((1 - 1 / s) / 2) = 1 / s := by ring
  have e2 : -((1 - 1 / s) / 2) * ((n : ℝ) * s) = (n : ℝ) * ((1 - s) / 2) := by
    field_simp
    ring
  rw [e1, e2, Real.exp_nat_mul, Real.sqrt_mul hs.le, Real.exp_half, ← mul_pow,
    Real.sqrt_div' 1 hs.le, Real.sqrt_one, one_div, inv_inv, mul_comm]

/-- Upper tail of `∑ xᵢ²` for independent standard normal `xᵢ` (`n = card ι` of them): for `s ≥ 1`,
`P(∑ xᵢ² ≥ n s) ≤ (√(s exp (1 - s)))ⁿ` (Chernoff). -/
theorem stdGaussianPi_real_sum_sq_ge_le {s : ℝ} (hs : 1 ≤ s) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | (Fintype.card ι : ℝ) * s ≤ ∑ i, x i ^ 2}
      ≤ (√(s * rexp (1 - s))) ^ Fintype.card ι := by
  have hs0 : 0 < s := by linarith
  have hl0 : 0 ≤ (1 - 1 / s) / 2 := by
    have : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs
    linarith
  have hl1 : (1 - 1 / s) / 2 < 1 / 2 := by
    have : 0 < 1 / s := by positivity
    linarith
  have h := measure_ge_le_exp_mul_mgf (μ := Measure.pi fun _ : ι => gaussianReal 0 1)
    (X := fun x => ∑ i, x i ^ 2) ((Fintype.card ι : ℝ) * s) hl0
    (integrable_exp_mul_sum_sq_stdGaussianPi hl1)
  rw [mgf, integral_exp_mul_sum_sq_stdGaussianPi hl1, chernoff_value hs0] at h
  exact h

/-- Lower tail of `∑ xᵢ²` for independent standard normal `xᵢ` (`n = card ι` of them): for
`0 < s ≤ 1`, `P(∑ xᵢ² ≤ n s) ≤ (√(s exp (1 - s)))ⁿ` (Chernoff). -/
theorem stdGaussianPi_real_sum_sq_le_le {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | ∑ i, x i ^ 2 ≤ (Fintype.card ι : ℝ) * s}
      ≤ (√(s * rexp (1 - s))) ^ Fintype.card ι := by
  have hl0 : (1 - 1 / s) / 2 ≤ 0 := by
    have : 1 ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith
    linarith
  have hl1 : (1 - 1 / s) / 2 < 1 / 2 := by
    have : 0 < 1 / s := by positivity
    linarith
  have h := measure_le_le_exp_mul_mgf (μ := Measure.pi fun _ : ι => gaussianReal 0 1)
    (X := fun x => ∑ i, x i ^ 2) ((Fintype.card ι : ℝ) * s) hl0
    (integrable_exp_mul_sum_sq_stdGaussianPi hl1)
  rw [mgf, integral_exp_mul_sum_sq_stdGaussianPi hl1, chernoff_value hs0] at h
  exact h

end MechLib
