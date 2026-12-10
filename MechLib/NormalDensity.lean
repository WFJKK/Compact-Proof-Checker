import MechLib.GaussianLinear
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The standard normal density: integrals, ReLU moments and bounds on Φ

`normalPdf z = exp (-z²/2) / √(2π)` is the density of the standard normal distribution, and
`normalCdf` its distribution function `Φ` (`MechLib.Gaussian`).

* Integrals over a tail: `∫_a^∞ z φ(z) dz = φ(a)` (`integral_Ioi_mul_normalPdf`),
  `∫_a^∞ φ(z) dz = Φ(-a)` (`integral_Ioi_normalPdf`) and
  `∫_a^∞ z² φ(z) dz = a φ(a) + Φ(-a)` (`integral_Ioi_sq_mul_normalPdf`).
* A normal law is the standard one moved and stretched: `N(m, v)` is the law of `√v z + m`
  (`gaussianReal_eq_map_std`).
* ReLU of a normal number, `X ~ N(m, v)` with `v ≠ 0` and `σ = √v`:
  `E[ReLU(X)] = σ φ(m/σ) + m Φ(m/σ)` (`integral_relu_gaussianReal`) and
  `E[ReLU(X)²] = (m² + v) Φ(m/σ) + m σ φ(m/σ)` (`integral_relu_sq_gaussianReal`): the mean and the
  variance of a unit after ReLU, when its input is normal.
* `Φ` grows slowly: the density is at most `1/√(2π)` (`gaussianPDFReal_le`), so
  `Φ(b) - Φ(a) ≤ (b - a)/√(2π)` (`normalCdf_sub_le`).
* Rational brackets for `Φ` near `0`, for `t ≥ 0`:
  `1/2 + (t - t³/6) φ(0) ≤ Φ(t) ≤ 1/2 + (t - t³/6 + t⁵/40) φ(0)` (`normalCdf_ge_taylor`,
  `normalCdf_le_taylor`), with `φ(0) = 1/√(2π)` (`normalPdf_zero`;
  `MechLib.sqrt_two_pi_bounds` brackets `√(2π)`). For `t < 0`, `Φ(t) = 1 - Φ(-t)`
  (`normalCdf_neg`).
* The upper tail beyond `t > 0` lies between `t φ(t)/(1 + t²)` (Gordon,
  `mul_normalPdf_div_le_one_sub_normalCdf`) and `φ(t)/t` (Mills,
  `one_sub_normalCdf_le_normalPdf_div`).
* On any interval `[a, b] ⊆ [0, ∞)` the density lies between `φ(b)` and `φ(a)`, so
  `(b - a) φ(b) ≤ Φ(b) - Φ(a) ≤ (b - a) φ(a)` (`mul_normalPdf_le_normalCdf_sub`,
  `normalCdf_sub_le_mul_normalPdf`; the `_of_nonpos` forms for `[a, b] ⊆ (-∞, 0]`). Splitting an
  interval into pieces brackets `Φ` anywhere by rationals, given rational brackets for `exp`.
* A window of fixed width catches less of a centred normal law the farther it sits from `0`:
  `|y| ≤ |x|` gives `φ(x) ≤ φ(y)` (`normalPdf_le_of_abs_le`), so
  `Φ(c - m) - Φ(-c - m)` decreases in `m ≥ 0` (`normalCdf_window_antitone`), and for
  `Z ~ N(0, v)`, `P(|m + Z| ≤ c)` decreases in `|m|` (`gaussianReal_real_abs_add_le_anti`).
* `exp (-u) ≤ 1 - u + u²/2` for `u ≥ 0` (`exp_neg_le_one_sub_add_sq_div_two`).
* About `φ` itself: continuous, integrable, also times `z` and `z²`, its derivative, and its limit
  `0` at infinity (`continuous_normalPdf`, `integrable_normalPdf`, `hasDerivAt_neg_normalPdf`,
  `tendsto_normalPdf_atTop`).
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal NNReal

/-- The standard normal density is at most `1 / √(2π)`. -/
theorem gaussianPDFReal_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ (√(2 * π))⁻¹ := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have h : rexp (-x ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := sq_nonneg x
    linarith
  calc (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) ≤ (√(2 * π))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 (Real.sqrt_nonneg _))
    _ = (√(2 * π))⁻¹ := mul_one _

/-- `normalCdf` grows by at most `(b - a) / √(2π)` from `a` to `b`. -/
theorem normalCdf_sub_le {a b : ℝ} (hab : a ≤ b) :
    normalCdf b - normalCdf a ≤ (b - a) / √(2 * π) := by
  have hsub : Iic a ⊆ Iic b := Iic_subset_Iic.2 hab
  have hdiff : Iic b \ Iic a = Ioc a b := by
    ext x
    simp only [Set.mem_sdiff, mem_Iic, mem_Ioc, not_le]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have h1 : normalCdf b - normalCdf a = (gaussianReal 0 1).real (Ioc a b) := by
    rw [normalCdf_def, normalCdf_def, ← hdiff, measureReal_sdiff hsub measurableSet_Iic]
  rw [h1, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioc fun x _ => gaussianPDFReal_nonneg _ _ _)]
  calc ∫ x in Ioc a b, gaussianPDFReal 0 1 x
      ≤ ∫ _ in Ioc a b, (√(2 * π))⁻¹ := by
        refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn ?_
          measurableSet_Ioc fun x _ => gaussianPDFReal_le x
        exact integrableOn_const (by simp)
    _ = (b - a) / √(2 * π) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul, div_eq_mul_inv]

/-- The standard normal density `φ(z) = exp (-z² / 2) / √(2π)`. -/
noncomputable def normalPdf (z : ℝ) : ℝ := (√(2 * π))⁻¹ * rexp (-z ^ 2 / 2)

theorem normalPdf_def (z : ℝ) : normalPdf z = (√(2 * π))⁻¹ * rexp (-z ^ 2 / 2) := rfl

theorem normalPdf_eq_gaussianPDFReal (z : ℝ) : normalPdf z = gaussianPDFReal 0 1 z := by
  simp [normalPdf, gaussianPDFReal_def]

theorem normalPdf_nonneg (z : ℝ) : 0 ≤ normalPdf z := by
  rw [normalPdf_eq_gaussianPDFReal]
  exact gaussianPDFReal_nonneg _ _ _

theorem normalPdf_neg (z : ℝ) : normalPdf (-z) = normalPdf z := by
  simp [normalPdf]

theorem normalPdf_zero : normalPdf 0 = (√(2 * π))⁻¹ := by
  simp [normalPdf]

/-- `φ` is continuous. -/
theorem continuous_normalPdf : Continuous normalPdf := by
  have : normalPdf = fun z => (√(2 * π))⁻¹ * rexp (-z ^ 2 / 2) := funext normalPdf_def
  rw [this]
  fun_prop

/-- The density's derivative: `-φ` has derivative `z φ(z)`. -/
theorem hasDerivAt_neg_normalPdf (z : ℝ) :
    HasDerivAt (fun z => -normalPdf z) (z * normalPdf z) z := by
  have h1 : HasDerivAt (fun z : ℝ => -z ^ 2 / 2) (-z) z := by
    have := ((hasDerivAt_pow 2 z).neg).div_const 2
    convert this using 1
    simp
    ring
  have h2 := (h1.exp).const_mul (√(2 * π))⁻¹
  have h3 := h2.neg
  convert h3 using 1
  · ext w
    simp [normalPdf]
  · simp only [normalPdf]
    ring

/-- `z φ(z)` is integrable. -/
theorem integrable_mul_normalPdf : Integrable (fun z : ℝ => z * normalPdf z) := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (√(2 * π))⁻¹
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [normalPdf]
  ring_nf

/-- `φ` is integrable. -/
theorem integrable_normalPdf : Integrable normalPdf := by
  have h := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (√(2 * π))⁻¹
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [normalPdf]
  ring_nf

/-- `z² φ(z)` is integrable. -/
theorem integrable_sq_mul_normalPdf : Integrable (fun z : ℝ => z ^ 2 * normalPdf z) := by
  have h0 := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2) (by norm_num)
  have h := h0.const_mul (√(2 * π))⁻¹
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [normalPdf, Real.rpow_two]
  ring_nf

/-- `φ(z) → 0` as `z → ∞`. -/
theorem tendsto_normalPdf_atTop : Tendsto normalPdf atTop (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ => z ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (two_ne_zero : (2 : ℕ) ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have h : Tendsto (fun z : ℝ => -z ^ 2 / 2) atTop atBot := by
    refine (tendsto_neg_atTop_atBot.comp h1).congr fun z => ?_
    simp [Function.comp, neg_div]
  have h2 : Tendsto (fun z : ℝ => (√(2 * π))⁻¹ * rexp (-z ^ 2 / 2)) atTop (𝓝 ((√(2 * π))⁻¹ * 0)) :=
    (Real.tendsto_exp_atBot.comp h).const_mul (√(2 * π))⁻¹
  rw [mul_zero] at h2
  exact h2

/-- `∫_a^∞ z φ(z) dz = φ(a)`. -/
theorem integral_Ioi_mul_normalPdf (a : ℝ) : ∫ z in Ioi a, z * normalPdf z = normalPdf a := by
  have hlim : Tendsto (fun z => -normalPdf z) atTop (𝓝 0) := by
    simpa using tendsto_normalPdf_atTop.neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (fun z _ => hasDerivAt_neg_normalPdf z)
    integrable_mul_normalPdf.integrableOn hlim
  rw [h]
  ring

/-- `∫_a^∞ φ(z) dz = 1 - normalCdf a = normalCdf (-a)`. -/
theorem integral_Ioi_normalPdf (a : ℝ) : ∫ z in Ioi a, normalPdf z = normalCdf (-a) := by
  have h1 : (gaussianReal 0 1).real (Ioi a) = ∫ z in Ioi a, normalPdf z := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal
        (setIntegral_nonneg measurableSet_Ioi fun x _ => gaussianPDFReal_nonneg _ _ _)]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ => (normalPdf_eq_gaussianPDFReal z).symm
  rw [← h1, normalCdf_neg, normalCdf_def, ← compl_Iic, measureReal_compl measurableSet_Iic,
    probReal_univ]

/-- `∫_a^∞ z² φ(z) dz = a φ(a) + normalCdf (-a)`. -/
theorem integral_Ioi_sq_mul_normalPdf (a : ℝ) :
    ∫ z in Ioi a, z ^ 2 * normalPdf z = a * normalPdf a + normalCdf (-a) := by
  -- (z² - 1) φ(z) is the derivative of -z φ(z)
  have hderiv : ∀ z : ℝ,
      HasDerivAt (fun z => -(z * normalPdf z)) ((z ^ 2 - 1) * normalPdf z) z := by
    intro z
    have h1 := hasDerivAt_neg_normalPdf z
    have h2 := (hasDerivAt_id z).mul h1
    convert h2 using 1
    · ext w
      simp
    · simp
      ring
  have hint : Integrable (fun z : ℝ => (z ^ 2 - 1) * normalPdf z) := by
    refine (integrable_sq_mul_normalPdf.sub integrable_normalPdf).congr
      (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]
    ring
  have hlim : Tendsto (fun z : ℝ => -(z * normalPdf z)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * rexp (-(1 / 2) * x ^ 2)) atTop (𝓝 0) :=
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0 : ℝ) < 1 / 2) 1).trans_tendsto
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)))
    have h1 := h0.const_mul (-(√(2 * π))⁻¹)
    rw [mul_zero] at h1
    refine h1.congr fun z => ?_
    simp only [Real.rpow_one, normalPdf]
    ring_nf
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (fun z _ => hderiv z)
    hint.integrableOn hlim
  have hsplit : ∫ z in Ioi a, (z ^ 2 - 1) * normalPdf z
      = (∫ z in Ioi a, z ^ 2 * normalPdf z) - ∫ z in Ioi a, normalPdf z := by
    rw [← integral_sub integrable_sq_mul_normalPdf.integrableOn integrable_normalPdf.integrableOn]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ => by ring
  rw [hsplit, integral_Ioi_normalPdf] at h
  linarith

/-- A normal law is the standard one moved and stretched: `N(m, v)` is the law of `√v z + m` for
standard normal `z`. -/
theorem gaussianReal_eq_map_std (m : ℝ) (v : ℝ≥0) :
    gaussianReal m v = (gaussianReal 0 1).map (fun z => √(v : ℝ) * z + m) := by
  have h1 : (gaussianReal 0 1).map (fun z => √(v : ℝ) * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  have h2 : (gaussianReal 0 v).map (fun z => z + m) = gaussianReal m v := by
    rw [gaussianReal_map_add_const]
    simp
  conv_lhs => rw [← h2, ← h1]
  rw [Measure.map_map (measurable_add_const m) (measurable_const_mul _)]
  rfl

/-- `E[h(X)]` for `X ~ N(m, v)` as an integral against the standard normal density. -/
private theorem integral_gaussianReal_eq (m : ℝ) (v : ℝ≥0) {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ x, h x ∂(gaussianReal m v) = ∫ z, normalPdf z * h (√(v : ℝ) * z + m) := by
  rw [gaussianReal_eq_map_std m v, integral_map ((measurable_const_mul _).add_const m).aemeasurable
    hh.aestronglyMeasurable, integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp [smul_eq_mul, normalPdf_eq_gaussianPDFReal])

private theorem measurable_relu' : Measurable relu :=
  (continuous_id.max continuous_const).measurable

private theorem relu_affine_eq_indicator {σ m : ℝ} (hσ : 0 < σ) (z : ℝ) :
    relu (σ * z + m) = (Ioi (-m / σ)).indicator (fun z => σ * z + m) z := by
  by_cases hz : -m / σ < z
  · rw [indicator_of_mem (mem_Ioi.2 hz), relu_of_nonneg]
    have := (div_lt_iff₀ hσ).1 hz
    linarith
  · rw [indicator_of_notMem (fun h => hz (mem_Ioi.1 h)), relu_of_nonpos]
    push Not at hz
    have := (le_div_iff₀ hσ).1 hz
    linarith

/-- The mean of ReLU of a normal number: for `X ~ N(m, v)` with `v ≠ 0` and `σ = √v`,
`E[ReLU(X)] = σ φ(m/σ) + m Φ(m/σ)`. -/
theorem integral_relu_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, relu x ∂(gaussianReal m v)
      = √(v : ℝ) * normalPdf (m / √(v : ℝ)) + m * normalCdf (m / √(v : ℝ)) := by
  set σ := √(v : ℝ) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 (lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm))
  rw [integral_gaussianReal_eq m v (h := relu) measurable_relu']
  have e : (fun z => normalPdf z * relu (σ * z + m))
      = (Ioi (-m / σ)).indicator (fun z => σ * (z * normalPdf z) + m * normalPdf z) := by
    funext z
    rw [relu_affine_eq_indicator hσ z]
    by_cases hz : z ∈ Ioi (-m / σ)
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
  rw [e, integral_indicator measurableSet_Ioi,
    integral_add (integrable_mul_normalPdf.const_mul σ).integrableOn
      (integrable_normalPdf.const_mul m).integrableOn,
    integral_const_mul, integral_const_mul, integral_Ioi_mul_normalPdf, integral_Ioi_normalPdf]
  rw [show -m / σ = -(m / σ) by ring, normalPdf_neg, neg_neg]

/-- The second moment of ReLU of a normal number: for `X ~ N(m, v)` with `v ≠ 0` and `σ = √v`,
`E[ReLU(X)²] = (m² + v) Φ(m/σ) + m σ φ(m/σ)`. -/
theorem integral_relu_sq_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, relu x ^ 2 ∂(gaussianReal m v)
      = (m ^ 2 + v) * normalCdf (m / √(v : ℝ)) + m * √(v : ℝ) * normalPdf (m / √(v : ℝ)) := by
  set σ := √(v : ℝ) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 (lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm))
  have hσ2 : σ ^ 2 = v := Real.sq_sqrt v.2
  rw [integral_gaussianReal_eq m v (h := fun x => relu x ^ 2) (measurable_relu'.pow_const 2)]
  have e : (fun z => normalPdf z * relu (σ * z + m) ^ 2)
      = (Ioi (-m / σ)).indicator
          (fun z => σ ^ 2 * (z ^ 2 * normalPdf z) +
            (2 * σ * m * (z * normalPdf z) + m ^ 2 * normalPdf z)) := by
    funext z
    rw [relu_affine_eq_indicator hσ z]
    by_cases hz : z ∈ Ioi (-m / σ)
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
      ring
  rw [e, integral_indicator measurableSet_Ioi,
    integral_add (f := fun z => σ ^ 2 * (z ^ 2 * normalPdf z))
      (g := fun z => 2 * σ * m * (z * normalPdf z) + m ^ 2 * normalPdf z)
      (integrable_sq_mul_normalPdf.const_mul (σ ^ 2)).integrableOn
      (by exact ((integrable_mul_normalPdf.const_mul (2 * σ * m)).add
        (integrable_normalPdf.const_mul (m ^ 2))).integrableOn),
    integral_add (integrable_mul_normalPdf.const_mul (2 * σ * m)).integrableOn
      (integrable_normalPdf.const_mul (m ^ 2)).integrableOn,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_Ioi_sq_mul_normalPdf,
    integral_Ioi_mul_normalPdf, integral_Ioi_normalPdf]
  rw [show -m / σ = -(m / σ) by ring, normalPdf_neg, neg_neg, hσ2.symm]
  field_simp
  ring

/-- `exp (-u) ≤ 1 - u + u²/2` for `u ≥ 0`. -/
theorem exp_neg_le_one_sub_add_sq_div_two {u : ℝ} (hu : 0 ≤ u) : rexp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  set k : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - rexp (-u) with hk
  have hderiv : ∀ x, HasDerivAt k (-1 + x + rexp (-x)) x := by
    intro x
    have hA : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hB : HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const 2
      convert this using 1
      push_cast
      ring
    have hC : HasDerivAt (fun u : ℝ => rexp (-u)) (-rexp (-x)) x := by
      have := (hasDerivAt_neg x).exp
      convert this using 1
      ring
    have := (hA.add hB).sub hC
    convert this using 1
    ring
  have hmono : MonotoneOn k (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x _ => ?_
    rw [(hderiv x).deriv]
    have := Real.add_one_le_exp (-x)
    linarith
  have h0 : k 0 = 0 := by simp [hk]
  have := hmono (Set.mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  rw [h0] at this
  simp only [hk] at this
  linarith

/-- `normalCdf t - 1/2` is the integral of the density from `0` to `t`, for `t ≥ 0`. -/
private theorem normalCdf_sub_half {t : ℝ} (ht : 0 ≤ t) :
    normalCdf t - 1 / 2 = ∫ s in (0 : ℝ)..t, normalPdf s := by
  rw [intervalIntegral.integral_of_le ht, ← normalCdf_zero]
  have hsub : Iic (0 : ℝ) ⊆ Iic t := Iic_subset_Iic.2 ht
  have hdiff : Iic t \ Iic (0 : ℝ) = Ioc 0 t := by
    ext x
    simp only [Set.mem_sdiff, mem_Iic, mem_Ioc, not_le]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [normalCdf_def, normalCdf_def, ← measureReal_sdiff hsub measurableSet_Iic, hdiff,
    measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioc fun x _ => gaussianPDFReal_nonneg _ _ _)]
  exact setIntegral_congr_fun measurableSet_Ioc fun z _ => (normalPdf_eq_gaussianPDFReal z).symm

/-- Lower bound of `Φ` near `0`: for `t ≥ 0`, `1/2 + (t - t³/6) φ(0) ≤ normalCdf t`, where
`φ(0) = 1/√(2π)`. -/
theorem normalCdf_ge_taylor {t : ℝ} (ht : 0 ≤ t) :
    1 / 2 + (t - t ^ 3 / 6) * normalPdf 0 ≤ normalCdf t := by
  have h := normalCdf_sub_half ht
  have hle : ∫ s in (0 : ℝ)..t, (1 - s ^ 2 / 2) * normalPdf 0 ≤ ∫ s in (0 : ℝ)..t, normalPdf s := by
    refine intervalIntegral.integral_mono_on ht
      ((by fun_prop : Continuous fun s : ℝ => (1 - s ^ 2 / 2) * normalPdf 0).intervalIntegrable _ _)
      (integrable_normalPdf.intervalIntegrable) fun s _ => ?_
    rw [normalPdf_zero, normalPdf_def]
    have := Real.add_one_le_exp (-s ^ 2 / 2)
    have hc : 0 ≤ (√(2 * π))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    nlinarith
  have hint : ∫ s in (0 : ℝ)..t, (1 - s ^ 2 / 2) = t - t ^ 3 / 6 := by
    rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun s => s ^ 2 / 2)
      (continuous_const.intervalIntegrable _ _)
      (((continuous_pow 2).div_const 2).intervalIntegrable _ _),
      integral_one, intervalIntegral.integral_div, integral_pow]
    ring
  have hval : ∫ s in (0 : ℝ)..t, (1 - s ^ 2 / 2) * normalPdf 0 = (t - t ^ 3 / 6) * normalPdf 0 := by
    rw [intervalIntegral.integral_mul_const, hint]
  linarith

/-- Upper bound of `Φ` near `0`: for `t ≥ 0`, `normalCdf t ≤ 1/2 + (t - t³/6 + t⁵/40) φ(0)`. -/
theorem normalCdf_le_taylor {t : ℝ} (ht : 0 ≤ t) :
    normalCdf t ≤ 1 / 2 + (t - t ^ 3 / 6 + t ^ 5 / 40) * normalPdf 0 := by
  have h := normalCdf_sub_half ht
  have hcont : Continuous fun s : ℝ => (1 - s ^ 2 / 2 + s ^ 4 / 8) * normalPdf 0 := by fun_prop
  have hle : ∫ s in (0 : ℝ)..t, normalPdf s
      ≤ ∫ s in (0 : ℝ)..t, (1 - s ^ 2 / 2 + s ^ 4 / 8) * normalPdf 0 := by
    refine intervalIntegral.integral_mono_on ht (integrable_normalPdf.intervalIntegrable)
      (hcont.intervalIntegrable _ _) fun s _ => ?_
    rw [normalPdf_zero, normalPdf_def]
    have := exp_neg_le_one_sub_add_sq_div_two (u := s ^ 2 / 2) (by positivity)
    have hc : 0 ≤ (√(2 * π))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    have e : -s ^ 2 / 2 = -(s ^ 2 / 2) := by ring
    rw [e]
    have e2 : 1 - s ^ 2 / 2 + (s ^ 2 / 2) ^ 2 / 2 = 1 - s ^ 2 / 2 + s ^ 4 / 8 := by ring
    rw [e2] at this
    nlinarith
  have hint : ∫ s in (0 : ℝ)..t, (1 - s ^ 2 / 2 + s ^ 4 / 8) = t - t ^ 3 / 6 + t ^ 5 / 40 := by
    rw [intervalIntegral.integral_add (f := fun s => 1 - s ^ 2 / 2) (g := fun s => s ^ 4 / 8)
      ((continuous_const.sub ((continuous_pow 2).div_const 2)).intervalIntegrable _ _)
      (((continuous_pow 4).div_const 8).intervalIntegrable _ _),
      intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun s => s ^ 2 / 2)
        (continuous_const.intervalIntegrable _ _)
        (((continuous_pow 2).div_const 2).intervalIntegrable _ _),
      integral_one, intervalIntegral.integral_div, intervalIntegral.integral_div, integral_pow,
      integral_pow]
    ring
  have hval : ∫ s in (0 : ℝ)..t, (1 - s ^ 2 / 2 + s ^ 4 / 8) * normalPdf 0
      = (t - t ^ 3 / 6 + t ^ 5 / 40) * normalPdf 0 := by
    rw [intervalIntegral.integral_mul_const, hint]
  linarith

/-- The upper tail beyond `t > 0` is at most the density over `t` (Mills):
`1 - normalCdf t ≤ φ(t) / t`. -/
theorem one_sub_normalCdf_le_normalPdf_div {t : ℝ} (ht : 0 < t) :
    1 - normalCdf t ≤ normalPdf t / t := by
  have h1 : 1 - normalCdf t = ∫ s in Ioi t, normalPdf s := by
    rw [integral_Ioi_normalPdf, normalCdf_neg]
  have hle : ∫ s in Ioi t, normalPdf s ≤ ∫ s in Ioi t, s * normalPdf s / t := by
    refine setIntegral_mono_on integrable_normalPdf.integrableOn
      ((integrable_mul_normalPdf.div_const t).integrableOn) measurableSet_Ioi fun s hs => ?_
    rw [le_div_iff₀ ht]
    have hs' : t < s := hs
    exact mul_le_mul_of_nonneg_right hs'.le (normalPdf_nonneg s) |>.trans_eq' (by ring)
  rw [h1]
  refine hle.trans (le_of_eq ?_)
  rw [integral_div, integral_Ioi_mul_normalPdf]

/-- Gordon's lower bound on the upper tail: for `t > 0`, `t φ(t) / (1 + t²) ≤ 1 - Φ(t)`. With
`one_sub_normalCdf_le_normalPdf_div` it brackets the tail. -/
theorem mul_normalPdf_div_le_one_sub_normalCdf {t : ℝ} (ht : 0 < t) :
    t * normalPdf t / (1 + t ^ 2) ≤ 1 - normalCdf t := by
  have hderiv : ∀ s ∈ Ici t, HasDerivAt (fun s => -(normalPdf s / s))
      (normalPdf s + normalPdf s / s ^ 2) s := by
    intro s hs
    have hs0 : s ≠ 0 := (lt_of_lt_of_le ht hs).ne'
    have h2 := (hasDerivAt_neg_normalPdf s).div (hasDerivAt_id s) hs0
    convert h2 using 1
    · ext w
      simp [neg_div]
    · simp only [id]
      field_simp
      ring
  have hint : IntegrableOn (fun s => normalPdf s + normalPdf s / s ^ 2) (Ioi t) := by
    refine integrable_normalPdf.integrableOn.add ?_
    have hb : IntegrableOn (fun s => normalPdf s / t ^ 2) (Ioi t) :=
      (integrable_normalPdf.div_const _).integrableOn
    refine hb.mono' ?_ ?_
    · exact (ContinuousOn.div continuous_normalPdf.continuousOn (continuous_pow 2).continuousOn
        fun s hs => pow_ne_zero 2 (ht.trans hs).ne').aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      have hs' : t < s := hs
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (normalPdf_nonneg s) (sq_nonneg s))]
      have hts : t ^ 2 ≤ s ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (normalPdf_nonneg s) (by positivity) hts
  have hlim : Tendsto (fun s => -(normalPdf s / s)) atTop (𝓝 0) := by
    have := (tendsto_normalPdf_atTop.mul tendsto_inv_atTop_zero).neg
    simpa [div_eq_mul_inv] using this
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  have hcmp : ∫ s in Ioi t, (normalPdf s + normalPdf s / s ^ 2)
      ≤ ∫ s in Ioi t, (1 + 1 / t ^ 2) * normalPdf s := by
    refine setIntegral_mono_on hint (integrable_normalPdf.integrableOn.const_mul _)
      measurableSet_Ioi fun s hs => ?_
    have hs' : t < s := hs
    have hts : t ^ 2 ≤ s ^ 2 := by nlinarith
    have : normalPdf s / s ^ 2 ≤ normalPdf s / t ^ 2 :=
      div_le_div_of_nonneg_left (normalPdf_nonneg s) (by positivity) hts
    calc normalPdf s + normalPdf s / s ^ 2 ≤ normalPdf s + normalPdf s / t ^ 2 := by linarith
      _ = (1 + 1 / t ^ 2) * normalPdf s := by ring
  rw [integral_const_mul, integral_Ioi_normalPdf, normalCdf_neg, h] at hcmp
  have ht2 : 0 < 1 + t ^ 2 := by positivity
  rw [div_le_iff₀ ht2]
  have key : normalPdf t / t ≤ (1 + 1 / t ^ 2) * (1 - normalCdf t) := by linarith
  calc t * normalPdf t = t ^ 2 * (normalPdf t / t) := by field_simp
    _ ≤ t ^ 2 * ((1 + 1 / t ^ 2) * (1 - normalCdf t)) := by gcongr
    _ = (1 - normalCdf t) * (1 + t ^ 2) := by field_simp; ring

/-- `normalCdf b - normalCdf a` is the integral of the density over `(a, b]`. -/
theorem normalCdf_sub_eq_integral {a b : ℝ} (hab : a ≤ b) :
    normalCdf b - normalCdf a = ∫ s in Ioc a b, normalPdf s := by
  have hsub : Iic a ⊆ Iic b := Iic_subset_Iic.2 hab
  have hdiff : Iic b \ Iic a = Ioc a b := by
    ext x
    simp only [Set.mem_sdiff, mem_Iic, mem_Ioc, not_le]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [normalCdf_def, normalCdf_def, ← measureReal_sdiff hsub measurableSet_Iic, hdiff,
    measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioc fun x _ => gaussianPDFReal_nonneg _ _ _)]
  exact setIntegral_congr_fun measurableSet_Ioc fun z _ => (normalPdf_eq_gaussianPDFReal z).symm

/-- The density decreases on `[0, ∞)`: `φ(t) ≤ φ(s)` for `0 ≤ s ≤ t`. -/
theorem normalPdf_le_normalPdf {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    normalPdf t ≤ normalPdf s := by
  rw [normalPdf_def, normalPdf_def]
  have : rexp (-t ^ 2 / 2) ≤ rexp (-s ^ 2 / 2) := by
    rw [Real.exp_le_exp]
    nlinarith
  exact mul_le_mul_of_nonneg_left this (inv_nonneg.2 (Real.sqrt_nonneg _))

private theorem setIntegral_Ioc_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ _ in Ioc a b, c = (b - a) * c := by
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 hab)]

/-- On `[a, b]` with `0 ≤ a`: `Φ(b) - Φ(a) ≤ (b - a) φ(a)`. -/
theorem normalCdf_sub_le_mul_normalPdf {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    normalCdf b - normalCdf a ≤ (b - a) * normalPdf a := by
  rw [normalCdf_sub_eq_integral hab, ← setIntegral_Ioc_const hab]
  refine setIntegral_mono_on integrable_normalPdf.integrableOn (integrableOn_const (by simp))
    measurableSet_Ioc fun s hs => normalPdf_le_normalPdf ha hs.1.le

/-- On `[a, b]` with `0 ≤ a`: `(b - a) φ(b) ≤ Φ(b) - Φ(a)`. -/
theorem mul_normalPdf_le_normalCdf_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * normalPdf b ≤ normalCdf b - normalCdf a := by
  rw [normalCdf_sub_eq_integral hab, ← setIntegral_Ioc_const hab]
  refine setIntegral_mono_on (integrableOn_const (by simp)) integrable_normalPdf.integrableOn
    measurableSet_Ioc fun s hs => normalPdf_le_normalPdf (ha.trans hs.1.le) hs.2

/-- On `[a, b]` with `b ≤ 0`: `Φ(b) - Φ(a) ≤ (b - a) φ(b)`. -/
theorem normalCdf_sub_le_mul_normalPdf_of_nonpos {a b : ℝ} (hb : b ≤ 0) (hab : a ≤ b) :
    normalCdf b - normalCdf a ≤ (b - a) * normalPdf b := by
  have h := normalCdf_sub_le_mul_normalPdf (a := -b) (b := -a) (by linarith) (by linarith)
  rw [normalCdf_neg, normalCdf_neg, normalPdf_neg] at h
  linarith

/-- On `[a, b]` with `b ≤ 0`: `(b - a) φ(a) ≤ Φ(b) - Φ(a)`. -/
theorem mul_normalPdf_le_normalCdf_sub_of_nonpos {a b : ℝ} (hb : b ≤ 0) (hab : a ≤ b) :
    (b - a) * normalPdf a ≤ normalCdf b - normalCdf a := by
  have h := mul_normalPdf_le_normalCdf_sub (a := -b) (b := -a) (by linarith) (by linarith)
  rw [normalCdf_neg, normalCdf_neg, normalPdf_neg] at h
  linarith

section Window
open intervalIntegral
/-- The density is larger nearer `0`: `|y| ≤ |x|` gives `φ(x) ≤ φ(y)`. -/
theorem normalPdf_le_of_abs_le {x y : ℝ} (h : |y| ≤ |x|) : normalPdf x ≤ normalPdf y := by
  rw [normalPdf_def, normalPdf_def]
  have hsq : y ^ 2 ≤ x ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg y) h 2
    rwa [sq_abs, sq_abs] at this
  have : rexp (-x ^ 2 / 2) ≤ rexp (-y ^ 2 / 2) := by
    rw [Real.exp_le_exp]
    linarith
  exact mul_le_mul_of_nonneg_left this (inv_nonneg.2 (Real.sqrt_nonneg _))

/-- A window of fixed width `2c` slid away from `0` catches less of the standard normal law:
for `c ≥ 0` and `0 ≤ m ≤ m'`, `Φ(c - m') - Φ(-c - m') ≤ Φ(c - m) - Φ(-c - m)`. -/
theorem normalCdf_window_antitone {c m m' : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (hmm' : m ≤ m') :
    normalCdf (c - m') - normalCdf (-c - m') ≤ normalCdf (c - m) - normalCdf (-c - m) := by
  set δ := m' - m with hδ
  have hδ0 : 0 ≤ δ := sub_nonneg.2 hmm'
  set A := -c - m with hA
  set B := c - m with hB
  have hint : ∀ a b : ℝ, IntervalIntegrable normalPdf volume a b :=
    fun a b => continuous_normalPdf.intervalIntegrable a b
  have hΦ : ∀ a b : ℝ, a ≤ b → normalCdf b - normalCdf a = ∫ s in a..b, normalPdf s := by
    intro a b hab
    rw [integral_of_le hab]
    have hsub : Iic a ⊆ Iic b := Iic_subset_Iic.2 hab
    have hdiff : Iic b \ Iic a = Ioc a b := by
      ext x
      simp only [Set.mem_sdiff, mem_Iic, mem_Ioc, not_le]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [normalCdf_def, normalCdf_def, ← measureReal_sdiff hsub measurableSet_Iic, hdiff,
      measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal
        (setIntegral_nonneg measurableSet_Ioc fun x _ => gaussianPDFReal_nonneg _ _ _)]
    exact setIntegral_congr_fun measurableSet_Ioc fun z _ => (normalPdf_eq_gaussianPDFReal z).symm
  have e1 : c - m' = B - δ := by rw [hB, hδ]; ring
  have e2 : -c - m' = A - δ := by rw [hA, hδ]; ring
  rw [e1, e2, hΦ (A - δ) (B - δ) (by rw [hA, hB]; linarith),
    hΦ A B (by rw [hA, hB]; linarith)]
  -- split both integrals at A and at B - δ
  rw [← integral_add_adjacent_intervals (hint (A - δ) A) (hint A (B - δ)),
    ← integral_add_adjacent_intervals (hint A (B - δ)) (hint (B - δ) B)]
  -- the right-hand piece is the left-hand piece moved by 2c, where the density is larger
  have hshift : ∫ s in (B - δ)..B, normalPdf s = ∫ s in (A - δ)..A, normalPdf (s + 2 * c) := by
    rw [integral_comp_add_right normalPdf (2 * c)]
    congr 1 <;> rw [hA, hB] <;> ring
  have hmono : ∫ s in (A - δ)..A, normalPdf s ≤ ∫ s in (A - δ)..A, normalPdf (s + 2 * c) := by
    refine integral_mono_on (by linarith) (hint _ _)
      ((continuous_normalPdf.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
      fun s hs => normalPdf_le_of_abs_le ?_
    have hs' : s ≤ -c := by
      have := hs.2
      rw [hA] at this
      linarith
    rcases le_or_gt 0 (s + 2 * c) with h | h
    · rw [abs_of_nonneg h, abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_neg h, abs_of_nonpos (by linarith)]
      linarith
  linarith [hshift, hmono]

end Window

/-- A centred normal law catches less of a window of width `2c` the farther its centre `-m` is from
`0`: for `c ≥ 0` and `|m| ≤ |m'|`, `P(|m' + Z| ≤ c) ≤ P(|m + Z| ≤ c)` for `Z ~ N(0, v)`. -/
theorem gaussianReal_real_abs_add_le_anti (v : ℝ≥0) {c m m' : ℝ} (hc : 0 ≤ c) (h : |m| ≤ |m'|) :
    (gaussianReal 0 v).real {z | |m' + z| ≤ c} ≤ (gaussianReal 0 v).real {z | |m + z| ≤ c} := by
  -- the law is symmetric, so only `|m|` matters
  have heven : ∀ s : ℝ, (gaussianReal 0 v).real {z | |-s + z| ≤ c}
      = (gaussianReal 0 v).real {z | |s + z| ≤ c} := by
    intro s
    have hS : MeasurableSet {z : ℝ | |s + z| ≤ c} :=
      measurableSet_le (by fun_prop) measurable_const
    have hpre : {z : ℝ | |-s + z| ≤ c} = (fun x : ℝ => -x) ⁻¹' {z | |s + z| ≤ c} := by
      ext z
      simp only [mem_ofPred_eq, mem_preimage]
      rw [← abs_neg]
      ring_nf
    rw [hpre, measureReal_def, measureReal_def, ← Measure.map_apply measurable_neg hS,
      gaussianReal_map_neg, neg_zero]
  have habs : ∀ s : ℝ, (gaussianReal 0 v).real {z | |s + z| ≤ c}
      = (gaussianReal 0 v).real {z | |(|s|) + z| ≤ c} := by
    intro s
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, heven]
  rw [habs m, habs m']
  set p := |m| with hp
  set p' := |m'| with hp'
  have hp0 : 0 ≤ p := abs_nonneg m
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var]
    have hd : ∀ q : ℝ,
        (Measure.dirac (0 : ℝ)).real {z | |q + z| ≤ c} = if |q| ≤ c then 1 else 0 := by
      intro q
      rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_le (by fun_prop) measurable_const)]
      by_cases hq : |q| ≤ c
      · simp [indicator, hq]
      · simp [indicator, hq]
    rw [hd, hd]
    by_cases h1 : |p'| ≤ c
    · have h2 : |p| ≤ c := by
        rw [abs_of_nonneg hp0]
        rw [abs_of_nonneg (hp0.trans h)] at h1
        linarith
      simp [h1, h2]
    · by_cases h2 : |p| ≤ c <;> simp [h1, h2]
  · -- through Φ
    have hv0 : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast Ne.symm hv)
    set σ := √(v : ℝ) with hσ
    have hσ0 : 0 < σ := Real.sqrt_pos.2 hv0
    haveI := nullSingletonClass_gaussianReal (μ := 0) hv
    have hwin : ∀ q : ℝ, (gaussianReal 0 v).real {z | |q + z| ≤ c}
        = normalCdf ((c - q) / σ) - normalCdf ((-c - q) / σ) := by
      intro q
      have hset : {z : ℝ | |q + z| ≤ c} = Icc (-c - q) (c - q) := by
        ext z
        simp only [mem_ofPred_eq, mem_Icc, abs_le]
        constructor <;> intro hz <;> constructor <;> linarith [hz.1, hz.2]
      have hle : -c - q ≤ c - q := by linarith
      have hdiff : Iic (c - q) \ Iic (-c - q) = Ioc (-c - q) (c - q) := by
        ext x
        simp only [Set.mem_sdiff, mem_Iic, mem_Ioc, not_le]
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      rw [hset, ← measureReal_congr (Ioc_ae_eq_Icc (a := -c - q) (b := c - q)),
        ← hdiff, measureReal_sdiff (Iic_subset_Iic.2 hle) measurableSet_Iic,
        gaussianReal_real_Iic 0 hv, gaussianReal_real_Iic 0 hv, sub_zero, sub_zero]
    rw [hwin, hwin]
    have e : ∀ q : ℝ, (c - q) / σ = c / σ - q / σ ∧ (-c - q) / σ = -(c / σ) - q / σ :=
      fun q => ⟨by ring, by ring⟩
    rw [(e p).1, (e p).2, (e p').1, (e p').2]
    exact normalCdf_window_antitone (div_nonneg hc hσ0.le) (div_nonneg hp0 hσ0.le)
      (div_le_div_of_nonneg_right h hσ0.le)

end MechLib
