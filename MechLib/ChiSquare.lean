import MechLib.GaussianLinear
import MechLib.NormalDensity
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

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
* Two dimensions exactly: `P(x₁² + x₂² ≤ s) = 1 - exp (-s/2)` for `s ≥ 0`
  (`gaussianReal_prod_sq_add_sq_le`), through polar coordinates.
* On the half-line: `∫ over y ≥ 0 of exp (-k y²)` against the standard normal law is
  `1 / (2 √(1 + 2k))` (`setIntegral_Ici_exp_neg_mul_sq_gaussianReal`); with `k = 0`,
  `P(Z ≥ 0) = 1/2` (`gaussianReal_real_Ici_zero`).
* Against volume: independent standard normal coordinates have the density `∏ φ(xᵢ)`
  (`stdGaussianPi_eq_withDensity`); the ball `∑ xᵢ² ≤ s` has volume `(√s)ⁿ π^(n/2) / Γ(n/2 + 1)`
  (`volume_sum_sq_le`); and `Γ(j + 1/2) / Γ(j + 1) = √π C(2j, j) / 4^j`
  (`Gamma_add_half_div_Gamma_add_one`).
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

private theorem prod_gaussianReal_eq_withDensity :
    (gaussianReal 0 1).prod (gaussianReal 0 1)
      = (volume : Measure (ℝ × ℝ)).withDensity
          (fun p => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    Measure.volume_eq_prod]

private theorem gaussianPDF_mul_polar (r θ : ℝ) :
    gaussianPDF 0 1 (r * cos θ) * gaussianPDF 0 1 (r * sin θ)
      = gaussianPDF 0 1 r * gaussianPDF 0 1 0 := by
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  have e1 : rexp (-(r * cos θ) ^ 2 / 2) * rexp (-(r * sin θ) ^ 2 / 2)
      = rexp (-(r ^ 2) / 2) * rexp (-(0 : ℝ) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have := sin_sq_add_cos_sq θ
    nlinarith [this]
  calc (√(2 * π))⁻¹ * rexp (-(r * cos θ) ^ 2 / 2) * ((√(2 * π))⁻¹ * rexp (-(r * sin θ) ^ 2 / 2))
      = (√(2 * π))⁻¹ * (√(2 * π))⁻¹
          * (rexp (-(r * cos θ) ^ 2 / 2) * rexp (-(r * sin θ) ^ 2 / 2)) := by ring
    _ = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ * (rexp (-(r ^ 2) / 2) * rexp (-(0 : ℝ) ^ 2 / 2)) := by
        rw [e1]
    _ = (√(2 * π))⁻¹ * rexp (-r ^ 2 / 2) * ((√(2 * π))⁻¹ * rexp (-(0 : ℝ) ^ 2 / 2)) := by ring

/-- `∫ over (0, R] of r φ(r) = φ(0) - φ(R)` for `R ≥ 0`. -/
private theorem integral_Ioc_mul_normalPdf {R : ℝ} (hR : 0 ≤ R) :
    ∫ r in Ioc 0 R, r * normalPdf r = normalPdf 0 - normalPdf R := by
  rw [← intervalIntegral.integral_of_le hR]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
    (f := fun z => -normalPdf z) (f' := fun z => z * normalPdf z)
    (fun z _ => hasDerivAt_neg_normalPdf z)
    ((continuous_id.mul continuous_normalPdf).intervalIntegrable 0 R)
  rw [h]
  ring

/-- Two independent standard normal numbers fall in the disk `p₁² + p₂² ≤ s` with probability
`1 - exp (-s/2)`, for `s ≥ 0`. -/
theorem gaussianReal_prod_sq_add_sq_le {s : ℝ} (hs : 0 ≤ s) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ s}
      = ENNReal.ofReal (1 - rexp (-s / 2)) := by
  set S := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ s} with hSdef
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  set dens : ℝ × ℝ → ℝ≥0∞ := fun p => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 with hdens
  set R := √s with hRdef
  have hR : 0 ≤ R := Real.sqrt_nonneg s
  set ρ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r * (gaussianPDF 0 1 r * gaussianPDF 0 1 0) with hρ
  have hρm : Measurable ρ :=
    ENNReal.measurable_ofReal.mul ((measurable_gaussianPDF 0 1).mul measurable_const)
  have hgm : Measurable ((Iic R).indicator ρ) := hρm.indicator measurableSet_Iic
  rw [prod_gaussianReal_eq_withDensity, withDensity_apply _ hS, ← lintegral_indicator hS,
    ← lintegral_comp_polarCoord_symm]
  have hcongr : ∀ q ∈ polarCoord.target,
      ENNReal.ofReal q.1 • S.indicator dens (polarCoord.symm q)
        = (Iic R).indicator ρ q.1 * (fun _ : ℝ => (1 : ℝ≥0∞)) q.2 := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    simp only [mem_Ioi] at hr
    have hsymm : polarCoord.symm (r, θ) = (r * cos θ, r * sin θ) := rfl
    have hnorm : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
      have := sin_sq_add_cos_sq θ
      nlinarith [this]
    have hiff : (r * cos θ, r * sin θ) ∈ S ↔ r ∈ Iic R := by
      simp only [hSdef, mem_ofPred_eq, mem_Iic, hnorm, hRdef]
      exact (Real.le_sqrt hr.le hs).symm
    rw [hsymm, smul_eq_mul, mul_one]
    by_cases hin : r ∈ Iic R
    · rw [indicator_of_mem (hiff.2 hin), indicator_of_mem hin, hdens, hρ]
      simp only
      rw [gaussianPDF_mul_polar]
    · rw [indicator_of_notMem (fun h => hin (hiff.1 h)), indicator_of_notMem hin, mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hgm.aemeasurable aemeasurable_const, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
    lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Iic R ∩ Ioi (0 : ℝ) = Ioc 0 R by ext; simp [and_comm]]
  -- the radial integral as a real integral
  have hρ' : ∀ r ∈ Ioc (0 : ℝ) R,
      ρ r = ENNReal.ofReal (r * normalPdf r * normalPdf 0) := by
    intro r hr
    simp only [hρ, gaussianPDF, ← normalPdf_eq_gaussianPDFReal]
    rw [mul_assoc r, ENNReal.ofReal_mul hr.1.le, ENNReal.ofReal_mul (normalPdf_nonneg r)]
  rw [setLIntegral_congr_fun measurableSet_Ioc hρ',
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_mul_const, integral_Ioc_mul_normalPdf hR, one_mul,
      ← ENNReal.ofReal_mul (by
        have := normalPdf_le_normalPdf (le_refl 0) hR
        have h0 := normalPdf_nonneg 0
        nlinarith)]
    congr 1
    rw [normalPdf_zero, normalPdf_def, hRdef, Real.sq_sqrt hs]
    have h2 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    have h3 : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
    field_simp
    rw [h3]
    ring
  · exact ((continuous_id.mul continuous_normalPdf).mul continuous_const).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
      mul_nonneg (mul_nonneg hr.1.le (normalPdf_nonneg r)) (normalPdf_nonneg 0)


/-- `∫ over y ≥ 0 of exp (-k y²)` against the standard normal law is `1 / (2 √(1 + 2k))`,
for `k ≥ 0`. -/
theorem setIntegral_Ici_exp_neg_mul_sq_gaussianReal {k : ℝ} (hk : 0 ≤ k) :
    ∫ y in Ici (0 : ℝ), rexp (-(k * y ^ 2)) ∂(gaussianReal 0 1) = (√(1 + 2 * k))⁻¹ / 2 := by
  have hden : ∫ y in Ici (0 : ℝ), rexp (-(k * y ^ 2)) ∂(gaussianReal 0 1)
      = ∫ y in Ici (0 : ℝ), gaussianPDFReal 0 1 y * rexp (-(k * y ^ 2)) := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1
    funext y
    by_cases hy : y ∈ Ici (0 : ℝ) <;> simp [indicator, hy]
  have hpt : ∀ y : ℝ, gaussianPDFReal 0 1 y * rexp (-(k * y ^ 2))
      = (√(2 * π))⁻¹ * rexp (-(k + 1 / 2) * y ^ 2) := by
    intro y
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hden]
  simp_rw [hpt]
  rw [integral_const_mul, integral_Ici_eq_integral_Ioi, integral_gaussian_Ioi]
  have h1 : 0 < k + 1 / 2 := by linarith
  have h2 : 0 < 1 + 2 * k := by linarith
  rw [show π / (k + 1 / 2) = 2 * π / (1 + 2 * k) by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring, Real.sqrt_div (by positivity)]
  have h3 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h4 : 0 < √(1 + 2 * k) := Real.sqrt_pos.2 h2
  field_simp

/-- A standard normal number is `≥ 0` with probability `1/2`. -/
theorem gaussianReal_real_Ici_zero : (gaussianReal 0 1).real (Ici (0 : ℝ)) = 1 / 2 := by
  have h := setIntegral_Ici_exp_neg_mul_sq_gaussianReal (le_refl (0 : ℝ))
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_zero, add_zero, Real.sqrt_one, inv_one] at h
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  exact h

/-- Independent standard normal coordinates have the product of the normal densities as their
density with respect to Lebesgue measure. -/
theorem stdGaussianPi_eq_withDensity :
    (Measure.pi fun _ : ι => gaussianReal 0 1)
      = (volume : Measure (ι → ℝ)).withDensity (fun x => ∏ i, gaussianPDF 0 1 (x i)) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hnn : ∀ i x, 0 ≤ (s i).indicator (gaussianPDFReal 0 1) x := fun i x =>
    indicator_nonneg (fun y _ => gaussianPDFReal_nonneg 0 1 y) x
  have hind : ∀ x : ι → ℝ, (Set.univ.pi s).indicator (fun x => ∏ i, gaussianPDF 0 1 (x i)) x
      = ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) := by
    intro x
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hnn i (x i)]
    by_cases hx : x ∈ Set.univ.pi s
    · rw [indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [indicator_of_mem (hx i (Set.mem_univ i)), gaussianPDF]
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [indicator_of_notMem hi, ENNReal.ofReal_zero])).symm
  have hf : ∀ i, Integrable ((s i).indicator (gaussianPDFReal 0 1)) := fun i =>
    (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hint : Integrable (fun x : ι → ℝ => ∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun i => (s i).indicator (gaussianPDFReal 0 1)) hf
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  simp_rw [hind]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => hnn i (x i)),
    integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ =>
      integral_nonneg (hnn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, integral_indicator (hs i)]


/-- The volume of the Euclidean ball `∑ xᵢ² ≤ s` in `ι → ℝ`. -/
theorem volume_sum_sq_le [Nonempty ι] {s : ℝ} (hs : 0 ≤ s) :
    volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ s}
      = ENNReal.ofReal (√s) ^ Fintype.card ι
        * ENNReal.ofReal (√π ^ Fintype.card ι / Gamma (Fintype.card ι / 2 + 1)) := by
  have h := MeasureTheory.volume_sum_rpow_le ι (p := 2) one_le_two (√s)
  have hset : {x : ι → ℝ | ∑ i, x i ^ 2 ≤ s}
      = {x : ι → ℝ | (∑ i, |x i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ √s} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have h2 : ∑ i, |x i| ^ (2 : ℝ) = ∑ i, x i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [Real.rpow_two, sq_abs]
    rw [h2, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt_iff hs).symm
  rw [hset, h]
  congr 2
  have hg : Gamma (1 / 2 + 1) = √π / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hg]
  congr 1
  ring


/-- `Γ(j + 1/2) / Γ(j + 1) = √π · C(2j, j) / 4^j`. -/
theorem Gamma_add_half_div_Gamma_add_one (j : ℕ) :
    Gamma (j + 1 / 2) / Gamma (j + 1) = √π * j.centralBinom / 4 ^ j := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq, Real.Gamma_one,
      Nat.centralBinom_zero, pow_zero, Nat.cast_one, div_one, mul_one]
  | succ j ih =>
    have h1 : ((j + 1 : ℕ) : ℝ) + 1 / 2 = ((j : ℝ) + 1 / 2) + 1 := by
      push_cast
      ring
    have h2 : ((j + 1 : ℕ) : ℝ) + 1 = ((j : ℝ) + 1) + 1 := by
      push_cast
      ring
    have hG : 0 < Gamma ((j : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hΓ : Gamma ((j : ℝ) + 1 / 2) = √π * j.centralBinom / 4 ^ j * Gamma ((j : ℝ) + 1) := by
      rw [← ih]
      field_simp
    have hcbR : ((j : ℝ) + 1) * ((j + 1).centralBinom : ℝ) = 2 * (2 * j + 1) * j.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    have hcb : ((j + 1).centralBinom : ℝ) = 2 * (2 * j + 1) * j.centralBinom / (j + 1) := by
      rw [eq_div_iff (by positivity)]
      linarith
    rw [h1, h2, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity), hΓ, hcb]
    field_simp
    ring


end MechLib
