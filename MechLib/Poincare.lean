import MechLib.Concentration

/-!
# The variance of a Lipschitz function of normal inputs (Poincaré)

Inputs `x : ι → ℝ` of independent standard normal numbers. For `f` that is `L`-Lipschitz for the
Euclidean distance:

* `Var f ≤ (π² / 8) E[∑ᵢ (∂ᵢ f)²]` (`variance_le_pi_sq_div_eight_mul_integral_sum_sq_fderiv`), so
  `Var f ≤ π² L² / 8` (`variance_le_of_lipschitz`). The best constant is `1`; this one comes from
  the path `θ ↦ x sin θ + y cos θ` of Maurey and Pisier (`MechLib.Concentration`), with Jensen for
  the square in place of the exponential.
* The steps: Jensen along the path, `(f x - f y)² ≤ (π / 2) ∫ (d/dθ f)²` (`ofReal_sq_sub_le_path`);
  at each angle the derivative along the path has the law of `Df(x) y` for an independent pair,
  for any measurable function of it (`lintegral_comp_deriv_path_eq`); and
  `E[(Df(x) y)²] = ∑ᵢ (∂ᵢ f(x))²` (`lintegral_sq_fderiv_stdGaussianPi`), from the second moment of a
  linear form, `E[(∑ cᵢ yᵢ)²] = ∑ cᵢ²` (`lintegral_sq_sum_mul_stdGaussianPi`).
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι]

/-- The second moment of a linear form of independent standard normal numbers:
    `E[(∑ c_i y_i)²] = ∑ c_i²`. -/
theorem lintegral_sq_sum_mul_stdGaussianPi (c : ι → ℝ) :
    ∫⁻ y, ENNReal.ofReal ((∑ i, c i * y i) ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ENNReal.ofReal (∑ i, c i ^ 2) := by
  have hm : Measurable (fun y : ι → ℝ => ∑ i, c i * y i) :=
    Finset.measurable_sum _ fun i _ => (measurable_const_mul _).comp (measurable_pi_apply i)
  have hg : Measurable (fun z : ℝ => ENNReal.ofReal (z ^ 2)) := by fun_prop
  rw [← lintegral_map hg hm, stdGaussianPi_map_sum_mul]
  set v : ℝ≥0 := .mk (∑ i, c i ^ 2) (Finset.sum_nonneg fun i _ => sq_nonneg (c i)) with hv
  have hI : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun z => sq_nonneg z)]
  congr 1
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := v) 2)
  rw [variance_id_gaussianReal] at h
  have h0 : ∫ x, id x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  rw [h0] at h
  simp only [Pi.pow_apply, id_eq] at h
  have : (v : ℝ) = ∑ i, c i ^ 2 := rfl
  linarith

/-- The derivative at `x`, applied to independent standard normal `y`, has second moment the sum of
    the squares of the partial derivatives: `E[(Df(x) y)²] = ∑ (Df(x) eᵢ)²`. -/
theorem lintegral_sq_fderiv_stdGaussianPi [DecidableEq ι] (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    ∫⁻ y, ENNReal.ofReal ((fderiv ℝ f x y) ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ENNReal.ofReal (∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2) := by
  set c : ι → ℝ := fun i => fderiv ℝ f x (Pi.single i 1) with hc
  have hform : (fun y : ι → ℝ => ENNReal.ofReal ((fderiv ℝ f x y) ^ 2))
      = fun y => ENNReal.ofReal ((∑ i, c i * y i) ^ 2) := by
    funext y
    rw [fderiv_apply_eq_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hform]
  exact lintegral_sq_sum_mul_stdGaussianPi c

/-- At each angle, the derivative along the path has the law of `Df(x) y` for an independent pair,
    for any measurable function of it, when `f` is differentiable almost everywhere. -/
theorem lintegral_comp_deriv_path_eq {f : (ι → ℝ) → ℝ}
    (hdiff : ∀ᵐ x ∂(Measure.pi fun _ : ι => gaussianReal 0 1), DifferentiableAt ℝ f x)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) (θ : ℝ) :
    ∫⁻ p, G (deriv (fun θ => f (fun i => p.1 i * sin θ + p.2 i * cos θ)) θ)
        ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod
          (Measure.pi fun _ : ι => gaussianReal 0 1))
      = ∫⁻ q, G (fderiv ℝ f q.1 q.2)
        ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod
          (Measure.pi fun _ : ι => gaussianReal 0 1)) := by
  classical
  set P := (Measure.pi fun _ : ι => gaussianReal 0 1).prod
    (Measure.pi fun _ : ι => gaussianReal 0 1) with hP
  set R : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun p =>
    (fun i => p.1 i * sin θ + p.2 i * cos θ, fun i => p.1 i * cos θ - p.2 i * sin θ) with hR
  have hRm : Measurable R := by fun_prop
  have hmap : P.map R = P := stdGaussianPi_prod_map_rotate θ
  have hH : Measurable (fun q : (ι → ℝ) × (ι → ℝ) => G (fderiv ℝ f q.1 q.2)) :=
    hG.comp (measurable_fderiv_apply_prod f)
  have h1 : ∀ᵐ q ∂P, DifferentiableAt ℝ f q.1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [hP, Measure.map_fst_prod, measure_univ, one_smul]
    exact hdiff
  rw [← hmap] at h1
  have h2 : ∀ᵐ p ∂P, DifferentiableAt ℝ f (R p).1 := ae_of_ae_map hRm.aemeasurable h1
  rw [← hmap, lintegral_map hH hRm, hmap]
  refine lintegral_congr_ae (h2.mono fun p hp => ?_)
  dsimp only
  rw [(hasDerivAt_path p.1 p.2 hp).deriv]

/-- Jensen along the path for squares: `(f x - f y)² ≤ (π/2) ∫ over (0, π/2] of
    (d/dθ f(x sin θ + y cos θ))²`. -/
theorem ofReal_sq_sub_le_path {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (x y : ι → ℝ) :
    ENNReal.ofReal ((f x - f y) ^ 2)
      ≤ ENNReal.ofReal (π / 2) * ∫⁻ θ in Ioc 0 (π / 2),
          ENNReal.ofReal ((deriv (fun θ => f (fun i => x i * sin θ + y i * cos θ)) θ) ^ 2) := by
  set g : ℝ → ℝ := fun θ => f (fun i => x i * sin θ + y i * cos θ) with hg
  set K : ℝ := L * √2 * √(∑ i, x i ^ 2 + ∑ i, y i ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hgL := lipschitzWith_path hL hf x y
  have hD : ∀ θ, |deriv g θ| ≤ K := fun θ => by
    have := norm_deriv_le_of_lipschitz (x₀ := θ) hgL
    rwa [Real.norm_eq_abs, Real.coe_toNNReal _ hK0] at this
  have hDm : Measurable (deriv g) := measurable_deriv g
  have hπ : (0 : ℝ) < π / 2 := by positivity
  have hvol : volume (Ioc (0 : ℝ) (π / 2)) ≠ ⊤ := by simp
  have hint : IntegrableOn (fun θ => deriv g θ) (Ioc 0 (π / 2)) :=
    Measure.integrableOn_of_bounded hvol hDm.aestronglyMeasurable
      (M := K) (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hD θ)
  have hint2 : IntegrableOn (fun θ => (deriv g θ) ^ 2) (Ioc 0 (π / 2)) :=
    Measure.integrableOn_of_bounded hvol (hDm.pow_const 2).aestronglyMeasurable
      (M := K ^ 2) (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hD θ) 2)
  have hconv : ConvexOn ℝ univ (fun t : ℝ => t ^ 2) := Even.convexOn_pow even_two
  have hjensen := ConvexOn.map_set_average_le hconv (continuous_pow 2).continuousOn isClosed_univ
    (by simp [Real.pi_pos]) hvol (ae_of_all _ fun _ => Set.mem_univ _) hint hint2
  have hreal : volume.real (Ioc (0 : ℝ) (π / 2)) = π / 2 := by
    rw [Real.volume_real_Ioc_of_le hπ.le, sub_zero]
  rw [setAverage_eq, setAverage_eq, hreal, smul_eq_mul, smul_eq_mul,
    ← intervalIntegral.integral_of_le hπ.le, ← sub_eq_integral_deriv_path hL hf x y] at hjensen
  -- (f x - f y)² ≤ (π/2) ∫ (deriv g)²
  have hmain : (f x - f y) ^ 2 ≤ π / 2 * ∫ θ in Ioc 0 (π / 2), (deriv g θ) ^ 2 := by
    have h2 : ((π / 2)⁻¹ * (f x - f y)) ^ 2 = (π / 2)⁻¹ ^ 2 * (f x - f y) ^ 2 := by ring
    rw [h2] at hjensen
    have hpos : 0 < (π / 2)⁻¹ := inv_pos.mpr hπ
    have : (f x - f y) ^ 2 ≤ (π / 2) * ∫ θ in Ioc 0 (π / 2), (deriv g θ) ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left hjensen (sq_nonneg (π / 2))
      have e1 : (π / 2) ^ 2 * ((π / 2)⁻¹ ^ 2 * (f x - f y) ^ 2) = (f x - f y) ^ 2 := by
        field_simp
      have e2 : (π / 2) ^ 2 * ((π / 2)⁻¹ * ∫ θ in Ioc 0 (π / 2), (deriv g θ) ^ 2)
          = (π / 2) * ∫ θ in Ioc 0 (π / 2), (deriv g θ) ^ 2 := by
        field_simp
      rw [e1, e2] at h3
      exact h3
    exact this
  rw [← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun θ => sq_nonneg _),
    ← ENNReal.ofReal_mul hπ.le]
  exact ENNReal.ofReal_le_ofReal hmain

private theorem sq_le_two_mul_exp_add_exp (t : ℝ) : t ^ 2 ≤ 2 * (rexp t + rexp (-t)) := by
  rcases le_total 0 t with h | h
  · have := Real.quadratic_le_exp_of_nonneg h
    have := Real.exp_pos (-t)
    nlinarith
  · have := Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr h)
    have := Real.exp_pos t
    nlinarith

/-- **Gaussian Poincaré inequality, constant `π² / 8`**, by the path of Maurey and Pisier: for `f`
    `L`-Lipschitz for the Euclidean distance, under independent standard normal inputs,
    `Var f ≤ (π² / 8) E[∑ᵢ (∂ᵢ f)²]`. (The best constant is `1`.) -/
theorem variance_le_pi_sq_div_eight_mul_integral_sum_sq_fderiv [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) :
    Var[f; Measure.pi fun _ : ι => gaussianReal 0 1]
      ≤ π ^ 2 / 8 * ∫ x, ∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  set μ := Measure.pi fun _ : ι => gaussianReal 0 1 with hμ
  have hcont : Continuous f := (lipschitzWith_of_lipschitz_euclidean hL hf).continuous
  have hfm : Measurable f := hcont.measurable
  have hdiff := ae_differentiableAt_of_lipschitz hL hf
  -- f is square integrable
  have hsqI : Integrable (fun x => f x ^ 2) μ := by
    refine (((integrable_exp_mul_of_lipschitz hL hf 1).add
      (integrable_exp_mul_of_lipschitz hL hf (-1))).const_mul 2).mono'
      (hfm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa using sq_le_two_mul_exp_add_exp (f x)
  have hL2 : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mpr hsqI
  have hfI : Integrable f μ := hL2.integrable one_le_two
  -- the gradient term is measurable and bounded by L²
  set G : (ι → ℝ) → ℝ := fun x => ∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 with hG
  have hGm : Measurable G := Finset.measurable_sum _ fun i _ =>
    (measurable_fderiv_apply_const ℝ f (Pi.single i 1)).pow_const 2
  have hGb : ∀ x, G x ≤ L ^ 2 := fun x => by
    by_cases hd : DifferentiableAt ℝ f x
    · exact sum_sq_fderiv_le_of_lipschitz hL hf hd
    · simp only [hG, fderiv_zero_of_not_differentiableAt hd]
      simp only [zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity
  have hG0 : ∀ x, 0 ≤ G x := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hGI : Integrable G μ := by
    refine Integrable.mono' (integrable_const (L ^ 2)) hGm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 x)]
    exact hGb x
  -- the pair's squared difference: integrable, with integral 2 Var f
  set P := μ.prod μ with hP
  have hdI : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => (f p.1 - f p.2) ^ 2) P := by
    have h1 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 ^ 2) P :=
      hsqI.comp_fst (ν := μ)
    have h2 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.2 ^ 2) P :=
      hsqI.comp_snd (μ := μ)
    have hm : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => (f p.1 - f p.2) ^ 2) :=
      ((hfm.comp measurable_fst).sub (hfm.comp measurable_snd)).pow_const 2
    refine ((h1.add h2).const_mul 2).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f p.1 + f p.2)]
  have hvar : Var[f; μ] = μ[fun x => f x ^ 2] - μ[f] ^ 2 := by
    rw [variance_eq_sub hL2]
    rfl
  have hpair : ∫ p, (f p.1 - f p.2) ^ 2 ∂P = 2 * Var[f; μ] := by
    have e : (fun p : (ι → ℝ) × (ι → ℝ) => (f p.1 - f p.2) ^ 2)
        = fun p => (f p.1 ^ 2 * 1 + 1 * f p.2 ^ 2) - 2 * (f p.1 * f p.2) :=
      funext fun p => by ring
    rw [e]
    have i1 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 ^ 2 * 1) P := by
      simpa using hsqI.comp_fst (ν := μ)
    have i2 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => 1 * f p.2 ^ 2) P := by
      simpa using hsqI.comp_snd (μ := μ)
    have i3 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 * f p.2) P :=
      hfI.mul_prod hfI
    have iA : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 ^ 2 * 1 + 1 * f p.2 ^ 2) P :=
      i1.add i2
    have iB : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => 2 * (f p.1 * f p.2)) P := i3.const_mul 2
    rw [integral_sub iA iB, integral_add i1 i2,
      integral_prod_mul (f := fun x => f x ^ 2) (g := fun _ => (1 : ℝ)),
      integral_prod_mul (f := fun _ => (1 : ℝ)) (g := fun x => f x ^ 2),
      integral_const_mul (2 : ℝ) (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 * f p.2),
      integral_prod_mul (f := f) (g := f), hvar]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul]
    ring
  -- the chain along the path, in lintegrals
  set D : (ι → ℝ) × (ι → ℝ) → ℝ → ℝ := fun p θ =>
    deriv (fun θ => f (fun i => p.1 i * sin θ + p.2 i * cos θ)) θ with hD
  have hDm : Measurable (Function.uncurry D) := by
    have := measurable_deriv_with_param (𝕜 := ℝ)
      (f := fun (p : (ι → ℝ) × (ι → ℝ)) (θ : ℝ) => f (fun i => p.1 i * sin θ + p.2 i * cos θ))
      (by fun_prop)
    exact this
  have hSq : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ 2)) := by fun_prop
  have hchain : ∫⁻ p, ENNReal.ofReal ((f p.1 - f p.2) ^ 2) ∂P
      ≤ ENNReal.ofReal (π ^ 2 / 4 * ∫ x, G x ∂μ) := by
    calc ∫⁻ p, ENNReal.ofReal ((f p.1 - f p.2) ^ 2) ∂P
        ≤ ∫⁻ p, (ENNReal.ofReal (π / 2) * ∫⁻ θ in Ioc 0 (π / 2),
            ENNReal.ofReal ((D p θ) ^ 2)) ∂P :=
          lintegral_mono fun p => ofReal_sq_sub_le_path hL hf p.1 p.2
      _ = ENNReal.ofReal (π / 2) * ∫⁻ θ in Ioc 0 (π / 2),
            (∫⁻ p, ENNReal.ofReal ((D p θ) ^ 2) ∂P) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_lintegral_swap (hSq.comp hDm).aemeasurable
      _ = ENNReal.ofReal (π / 2) * ∫⁻ _θ in Ioc 0 (π / 2),
            (∫⁻ q, ENNReal.ofReal ((fderiv ℝ f q.1 q.2) ^ 2) ∂P) := by
          congr 1
          refine lintegral_congr fun θ => ?_
          exact lintegral_comp_deriv_path_eq hdiff hSq θ
      _ = ENNReal.ofReal (π / 2) * ∫⁻ _θ in Ioc 0 (π / 2), ENNReal.ofReal (∫ x, G x ∂μ) := by
          congr 1
          refine lintegral_congr fun θ => ?_
          rw [hP, lintegral_prod (fun q : (ι → ℝ) × (ι → ℝ) =>
            ENNReal.ofReal ((fderiv ℝ f q.1 q.2) ^ 2))
            (hSq.comp (measurable_fderiv_apply_prod f)).aemeasurable]
          have hin : ∀ x : ι → ℝ, ∫⁻ y, ENNReal.ofReal ((fderiv ℝ f (x, y).1 (x, y).2) ^ 2) ∂μ
              = ENNReal.ofReal (G x) := fun x => lintegral_sq_fderiv_stdGaussianPi f x
          rw [lintegral_congr hin]
          exact (ofReal_integral_eq_lintegral_ofReal hGI (ae_of_all _ hG0)).symm
      _ = ENNReal.ofReal (π ^ 2 / 4 * ∫ x, G x ∂μ) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  rw [← ofReal_integral_eq_lintegral_ofReal hdI (ae_of_all _ fun p => sq_nonneg _), hpair] at hchain
  have hGint0 : 0 ≤ ∫ x, G x ∂μ := integral_nonneg hG0
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  linarith

/-- `variance_le_pi_sq_div_eight_mul_integral_sum_sq_fderiv` with the Lipschitz constant:
    `Var f ≤ π² L² / 8`. -/
theorem variance_le_of_lipschitz {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) :
    Var[f; Measure.pi fun _ : ι => gaussianReal 0 1] ≤ π ^ 2 * L ^ 2 / 8 := by
  classical
  refine (variance_le_pi_sq_div_eight_mul_integral_sum_sq_fderiv hL hf).trans ?_
  have hb : ∫ x, ∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ L ^ 2 := by
    calc ∫ x, ∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
        ≤ ∫ _x, L ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => Finset.sum_nonneg fun i _ =>
            sq_nonneg _) (integrable_const _) (ae_of_all _ fun x => ?_)
          by_cases hd : DifferentiableAt ℝ f x
          · exact sum_sq_fderiv_le_of_lipschitz hL hf hd
          · simp only [fderiv_zero_of_not_differentiableAt hd]
            simp only [zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              Finset.sum_const_zero]
            positivity
      _ = L ^ 2 := by simp
  have hπ : 0 ≤ π ^ 2 / 8 := by positivity
  nlinarith

end MechLib
