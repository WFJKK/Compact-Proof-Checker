import MechLib.GaussianCones
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Second moments on sectors of the plane

A network with ReLU and no biases on two normal inputs is linear on sectors of the plane (the
directions between two rays). On each sector its error is a linear form `w₁ x₁ + w₂ x₂`, so its
mean squared error is a sum of the second moments below. For two independent standard normal
coordinates:

* over a set given by its angles `I` (the points `r (cos θ, sin θ)`, `r > 0`, `θ ∈ I`), the
  integral of `(w₁ x₁ + w₂ x₂)²` is `(1/π) ∫_I (w₁ cos θ + w₂ sin θ)² dθ`
  (`lintegral_sq_prod_cone`), since `E[r²] = 2` and the angle is uniform;
* over the sector between the angles `θ₁ ≤ θ₂` in `[-π, π]`, in closed form
  (`lintegral_sq_prod_sector`): `((w₁² + w₂²)(θ₂ - θ₁)/2
  + (w₁² - w₂²)(sin θ₂ cos θ₂ - sin θ₁ cos θ₁)/2 + w₁ w₂ (sin² θ₂ - sin² θ₁)) / π`;
* the same for two coordinates given as `x : Fin 2 → ℝ` (`lintegral_sq_pi_two_sector`).

With `w = 0` on all but one sector this is the exact mean squared error of a piecewise linear
map of two normal inputs; angles from rays come with rational brackets from `MechLib.TrigBounds`.
`E[x²] = 1` for one standard normal coordinate is `lintegral_sq_gaussianReal`.
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

/-- `E[x²] = 1` for a standard normal `x`. -/
theorem lintegral_sq_gaussianReal : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(gaussianReal 0 1) = 1 := by
  have hint : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => sq_nonneg y)]
  have hvar := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1)
    aemeasurable_id (by simp [integral_id_gaussianReal])
  rw [variance_id_gaussianReal] at hvar
  simp only [id] at hvar
  rw [← hvar]
  simp

private theorem prod_eq_withDensity' :
    (gaussianReal 0 1).prod (gaussianReal 0 1)
      = (volume : Measure (ℝ × ℝ)).withDensity
          (fun p => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    Measure.volume_eq_prod]

private theorem gaussianPDF_polar' (r θ : ℝ) :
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
          * (rexp (-(r * cos θ) ^ 2 / 2) * rexp (-(r * sin θ) ^ 2 / 2)) := by
        ring
    _ = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ * (rexp (-(r ^ 2) / 2) * rexp (-(0 : ℝ) ^ 2 / 2)) := by
        rw [e1]
    _ = (√(2 * π))⁻¹ * rexp (-r ^ 2 / 2) * ((√(2 * π))⁻¹ * rexp (-(0 : ℝ) ^ 2 / 2)) := by ring

/-- The polar form: a radial factor times an integral over the angles. -/
private theorem lintegral_sq_prod_cone_aux {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {I : Set ℝ}
    (hI : MeasurableSet I)
    (h : ∀ r : ℝ, 0 < r → ∀ θ ∈ Ioo (-π) π, ((r * cos θ, r * sin θ) ∈ S ↔ θ ∈ I)) (w₁ w₂ : ℝ) :
    ∫⁻ p in S, ENNReal.ofReal ((w₁ * p.1 + w₂ * p.2) ^ 2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      = (∫⁻ r in Ioi 0, ENNReal.ofReal r * ENNReal.ofReal (r ^ 2)
            * (gaussianPDF 0 1 r * gaussianPDF 0 1 0))
        * ∫⁻ θ in Ioo (-π) π,
            I.indicator (fun θ => ENNReal.ofReal ((w₁ * cos θ + w₂ * sin θ) ^ 2)) θ := by
  set dens : ℝ × ℝ → ℝ≥0∞ := fun p => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 with hdens
  have hdm : Measurable dens :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  set f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ((w₁ * p.1 + w₂ * p.2) ^ 2) with hf
  have hfm : Measurable f := by
    refine ENNReal.measurable_ofReal.comp ?_
    fun_prop
  set g : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal ((w₁ * cos θ + w₂ * sin θ) ^ 2) with hg
  have hgm : Measurable g := by
    refine ENNReal.measurable_ofReal.comp ?_
    fun_prop
  set ρ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r * ENNReal.ofReal (r ^ 2)
    * (gaussianPDF 0 1 r * gaussianPDF 0 1 0) with hρ
  have hρm : Measurable ρ := by
    refine (ENNReal.measurable_ofReal.mul (ENNReal.measurable_ofReal.comp ?_)).mul
      ((measurable_gaussianPDF 0 1).mul measurable_const)
    fun_prop
  rw [prod_eq_withDensity', setLIntegral_withDensity_eq_setLIntegral_mul _ hdm hfm hS,
    ← lintegral_indicator hS, ← lintegral_comp_polarCoord_symm]
  have hcongr : ∀ q ∈ polarCoord.target,
      ENNReal.ofReal q.1 • S.indicator (dens * f) (polarCoord.symm q)
        = ρ q.1 * I.indicator g q.2 := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    simp only [mem_Ioi] at hr
    have hsymm : polarCoord.symm (r, θ) = (r * cos θ, r * sin θ) := rfl
    rw [hsymm, smul_eq_mul]
    by_cases hθI : θ ∈ I
    · have hin : (r * cos θ, r * sin θ) ∈ S := (h r hr θ hθ).2 hθI
      rw [indicator_of_mem hin, indicator_of_mem hθI]
      simp only [Pi.mul_apply, hdens, hf, hg, hρ]
      rw [gaussianPDF_polar']
      have hsq : (w₁ * (r * cos θ) + w₂ * (r * sin θ)) ^ 2
          = r ^ 2 * (w₁ * cos θ + w₂ * sin θ) ^ 2 := by ring
      rw [hsq, ENNReal.ofReal_mul (sq_nonneg r)]
      ring
    · have hout : (r * cos θ, r * sin θ) ∉ S := fun hm => hθI ((h r hr θ hθ).1 hm)
      rw [indicator_of_notMem hout, indicator_of_notMem hθI, mul_zero, mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hρm.aemeasurable ((hgm.indicator hI).aemeasurable)]

/-- `∫_a^b (w₁ cos θ + w₂ sin θ)² dθ` in closed form. -/
theorem integral_sq_cos_sin (w₁ w₂ a b : ℝ) :
    ∫ θ in a..b, (w₁ * cos θ + w₂ * sin θ) ^ 2 =
      (w₁ ^ 2 + w₂ ^ 2) * (b - a) / 2 + (w₁ ^ 2 - w₂ ^ 2) * (sin b * cos b - sin a * cos a) / 2
        + w₁ * w₂ * (sin b ^ 2 - sin a ^ 2) := by
  have e : (fun θ => (w₁ * cos θ + w₂ * sin θ) ^ 2) =
      fun θ => w₁ ^ 2 * cos θ ^ 2 + (2 * w₁ * w₂ * (sin θ * cos θ) + w₂ ^ 2 * sin θ ^ 2) := by
    funext θ
    ring
  have hc : IntervalIntegrable (fun θ => w₁ ^ 2 * cos θ ^ 2) volume a b :=
    (by fun_prop : Continuous fun θ => w₁ ^ 2 * cos θ ^ 2).intervalIntegrable a b
  have hsc : IntervalIntegrable (fun θ => 2 * w₁ * w₂ * (sin θ * cos θ)) volume a b :=
    (by fun_prop : Continuous fun θ => 2 * w₁ * w₂ * (sin θ * cos θ)).intervalIntegrable a b
  have hs : IntervalIntegrable (fun θ => w₂ ^ 2 * sin θ ^ 2) volume a b :=
    (by fun_prop : Continuous fun θ => w₂ ^ 2 * sin θ ^ 2).intervalIntegrable a b
  rw [e, intervalIntegral.integral_add hc (hsc.add hs), intervalIntegral.integral_add hsc hs,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_mul_cos₁, integral_sin_sq]
  ring

/-- The same as an integral of the non-negative function over the open interval. -/
theorem setLIntegral_Ioo_sq_cos_sin (w₁ w₂ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ θ in Ioo a b, ENNReal.ofReal ((w₁ * cos θ + w₂ * sin θ) ^ 2) =
      ENNReal.ofReal ((w₁ ^ 2 + w₂ ^ 2) * (b - a) / 2
        + (w₁ ^ 2 - w₂ ^ 2) * (sin b * cos b - sin a * cos a) / 2
        + w₁ * w₂ * (sin b ^ 2 - sin a ^ 2)) := by
  have hcont : Continuous fun θ => (w₁ * cos θ + w₂ * sin θ) ^ 2 := by fun_prop
  have hint : IntegrableOn (fun θ => (w₁ * cos θ + w₂ * sin θ) ^ 2) (Ioo a b) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun θ => sq_nonneg _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, integral_sq_cos_sin]

/-- The radial factor: `∫_0^∞ r · r² φ(r) φ(0) dr = 1/π`. -/
private theorem radial_three :
    ∫⁻ r in Ioi 0, ENNReal.ofReal r * ENNReal.ofReal (r ^ 2)
        * (gaussianPDF 0 1 r * gaussianPDF 0 1 0) = (ENNReal.ofReal π)⁻¹ := by
  have h := lintegral_sq_prod_cone_aux (S := univ) MeasurableSet.univ (I := univ)
    MeasurableSet.univ (fun r _ θ _ => by simp) 1 0
  simp only [Measure.restrict_univ, indicator_univ, one_mul, zero_mul, add_zero] at h
  have hl : ∫⁻ p, ENNReal.ofReal (p.1 ^ 2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 1 := by
    have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ 2) :=
      ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 2)
    rw [lintegral_prod _ hm.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    exact lintegral_sq_gaussianReal
  have ha : ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (cos θ ^ 2) = ENNReal.ofReal π := by
    have := setLIntegral_Ioo_sq_cos_sin 1 0 (a := -π) (b := π) (by linarith [pi_pos])
    simp only [one_mul, zero_mul, add_zero, one_pow, sin_pi, sin_neg, cos_pi, cos_neg, zero_mul,
      mul_zero] at this
    rw [this]
    congr 1
    ring
  rw [hl, ha] at h
  have hπ : ENNReal.ofReal π ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact pi_pos
  exact (ENNReal.eq_inv_of_mul_eq_one_left h.symm)

/-- **Second moments on a planar set given by its angles.** If a measurable `S` takes, seen from the
origin, exactly the directions whose angle in `(-π, π)` lies in a measurable `I`, then for two
independent standard normal coordinates
`∫_S (w₁ x₁ + w₂ x₂)² = (1/π) ∫_{I ∩ (-π, π)} (w₁ cos θ + w₂ sin θ)² dθ`. -/
theorem lintegral_sq_prod_cone {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {I : Set ℝ}
    (hI : MeasurableSet I)
    (h : ∀ r : ℝ, 0 < r → ∀ θ ∈ Ioo (-π) π, ((r * cos θ, r * sin θ) ∈ S ↔ θ ∈ I)) (w₁ w₂ : ℝ) :
    ∫⁻ p in S, ENNReal.ofReal ((w₁ * p.1 + w₂ * p.2) ^ 2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      = (∫⁻ θ in I ∩ Ioo (-π) π, ENNReal.ofReal ((w₁ * cos θ + w₂ * sin θ) ^ 2))
          / ENNReal.ofReal π := by
  rw [lintegral_sq_prod_cone_aux hS hI h, radial_three, lintegral_indicator hI,
    Measure.restrict_restrict hI, ENNReal.div_eq_inv_mul]

/-- **The sector between two angles.** For the points at angles strictly between `θ₁ ≤ θ₂` in
`[-π, π]`: `∫_S (w₁ x₁ + w₂ x₂)² = ((w₁² + w₂²)(θ₂ - θ₁)/2
+ (w₁² - w₂²)(sin θ₂ cos θ₂ - sin θ₁ cos θ₁)/2 + w₁ w₂ (sin² θ₂ - sin² θ₁)) / π`. -/
theorem lintegral_sq_prod_sector {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {θ₁ θ₂ : ℝ}
    (h1 : -π ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ ≤ π)
    (h : ∀ r : ℝ, 0 < r → ∀ θ ∈ Ioo (-π) π, ((r * cos θ, r * sin θ) ∈ S ↔ θ ∈ Ioo θ₁ θ₂))
    (w₁ w₂ : ℝ) :
    ∫⁻ p in S, ENNReal.ofReal ((w₁ * p.1 + w₂ * p.2) ^ 2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      = ENNReal.ofReal (((w₁ ^ 2 + w₂ ^ 2) * (θ₂ - θ₁) / 2
          + (w₁ ^ 2 - w₂ ^ 2) * (sin θ₂ * cos θ₂ - sin θ₁ * cos θ₁) / 2
          + w₁ * w₂ * (sin θ₂ ^ 2 - sin θ₁ ^ 2)) / π) := by
  rw [lintegral_sq_prod_cone hS measurableSet_Ioo h]
  have hsub : Ioo θ₁ θ₂ ∩ Ioo (-π) π = Ioo θ₁ θ₂ := by
    refine inter_eq_left.2 fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [hsub, setLIntegral_Ioo_sq_cos_sin w₁ w₂ h12, ENNReal.ofReal_div_of_pos pi_pos]

/-- **A wedge.** For `0 ≤ α ≤ π`, over the points with `0 < x₁` and `0 < cos α x₁ + sin α x₂` (the
directions between the angles `α - π/2` and `π/2`, where `gaussianReal_prod_wedge` gives the
probability `(π - α)/(2π)`): `∫ (w₁ x₁ + w₂ x₂)² = ((w₁² + w₂²)(π - α)/2
+ (w₁² - w₂²) sin α cos α / 2 + w₁ w₂ sin² α) / π`. -/
theorem lintegral_sq_prod_wedge {α : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ π) (w₁ w₂ : ℝ) :
    ∫⁻ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < cos α * p.1 + sin α * p.2},
        ENNReal.ofReal ((w₁ * p.1 + w₂ * p.2) ^ 2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      = ENNReal.ofReal (((w₁ ^ 2 + w₂ ^ 2) * (π - α) / 2 + (w₁ ^ 2 - w₂ ^ 2) * (sin α * cos α) / 2
          + w₁ * w₂ * sin α ^ 2) / π) := by
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < cos α * p.1 + sin α * p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const
        ((measurable_fst.const_mul _).add (measurable_snd.const_mul _)))
  have hangle : ∀ r : ℝ, 0 < r → ∀ θ ∈ Ioo (-π) π,
      ((r * cos θ, r * sin θ) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < cos α * p.1 + sin α * p.2}
        ↔ θ ∈ Ioo (α - π / 2) (π / 2)) := by
    intro r hr θ hθ
    have hsum : cos α * (r * cos θ) + sin α * (r * sin θ) = r * cos (θ - α) := by
      rw [cos_sub]
      ring
    simp only [mem_ofPred_eq, hsum, mem_Ioo]
    rw [mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr]
    obtain ⟨hθ1, hθ2⟩ := hθ
    constructor
    · rintro ⟨hc1, hc2⟩
      have hup : θ < π / 2 := by
        by_contra hne
        push Not at hne
        have := cos_nonpos_of_pi_div_two_le_of_le hne (by linarith)
        linarith
      have hlow : -(π / 2) < θ := by
        by_contra hne
        push Not at hne
        have := cos_nonpos_of_pi_div_two_le_of_le (x := -θ) (by linarith) (by linarith)
        rw [cos_neg] at this
        linarith
      refine ⟨?_, hup⟩
      by_contra hne
      push Not at hne
      have := cos_nonpos_of_pi_div_two_le_of_le (x := α - θ) (by linarith) (by linarith)
      rw [← cos_neg, neg_sub] at this
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨cos_pos_of_mem_Ioo ⟨by linarith, h2⟩, cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
  rw [lintegral_sq_prod_sector hS (by linarith [pi_pos]) (by linarith) (by linarith [pi_pos])
    hangle, sin_pi_div_two, cos_pi_div_two, sin_sub_pi_div_two, cos_sub_pi_div_two]
  congr 1
  have h := sin_sq_add_cos_sq α
  field_simp
  linear_combination (-4 * w₁ * w₂) * h

/-- `lintegral_sq_prod_sector` for two coordinates given as `x : Fin 2 → ℝ`: the points with
`(x 0, x 1)` at angles strictly between `θ₁ ≤ θ₂` in `[-π, π]`. -/
theorem lintegral_sq_pi_two_sector {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {θ₁ θ₂ : ℝ}
    (h1 : -π ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ ≤ π)
    (h : ∀ r : ℝ, 0 < r → ∀ θ ∈ Ioo (-π) π, ((r * cos θ, r * sin θ) ∈ S ↔ θ ∈ Ioo θ₁ θ₂))
    (w₁ w₂ : ℝ) :
    ∫⁻ x in {x : Fin 2 → ℝ | (x 0, x 1) ∈ S}, ENNReal.ofReal ((w₁ * x 0 + w₂ * x 1) ^ 2)
        ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
      = ENNReal.ofReal (((w₁ ^ 2 + w₂ ^ 2) * (θ₂ - θ₁) / 2
          + (w₁ ^ 2 - w₂ ^ 2) * (sin θ₂ * cos θ₂ - sin θ₁ * cos θ₁) / 2
          + w₁ * w₂ * (sin θ₂ ^ 2 - sin θ₁ ^ 2)) / π) := by
  have hmp := measurePreserving_finTwoArrow (gaussianReal 0 1)
  have e := hmp.setLIntegral_comp_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
    (fun p : ℝ × ℝ => ENNReal.ofReal ((w₁ * p.1 + w₂ * p.2) ^ 2)) S
  rw [← lintegral_sq_prod_sector hS h1 h12 h2 h w₁ w₂, ← e]
  rfl

end MechLib
