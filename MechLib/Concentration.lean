import MechLib.ChiSquare
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Concentration of Lipschitz functions of normal inputs

For independent standard normal inputs `x : ι → ℝ` (`n = card ι` of them) and a function `f` that is
`L`-Lipschitz for the Euclidean distance, `|f x - f y| ≤ L √(∑ (xᵢ - yᵢ)²)`:

* `E[exp(λ (f - E f))] ≤ exp(λ² π² L² / 8)` for every `λ`
  (`integral_exp_mul_sub_integral_le_of_lipschitz`). So `P(f - E f ≥ t) ≤ exp(-2t² / (π² L²))`
  for `t ≥ 0` (`stdGaussianPi_real_le_sub_integral_le_of_lipschitz`), the same for `f - E f ≤ -t`
  (`stdGaussianPi_real_sub_integral_le_neg_le_of_lipschitz`), and
  `P(|f - E f| ≥ t) ≤ 2 exp(-2t² / (π² L²))`
  (`stdGaussianPi_real_le_abs_sub_integral_le_of_lipschitz`). No dimension enters. This is Maurey
  and Pisier's argument; the sharp exponent `-t² / (2L²)` needs the log-Sobolev inequality, not
  here.
* The steps, each usable alone. A pair of independent standard normal vectors keeps its law under
  the rotation `(x, y) ↦ (x sin θ + y cos θ, x cos θ - y sin θ)` (`stdGaussianPi_prod_map_rotate`).
  `E[exp(∑ cᵢ yᵢ)] = exp(∑ cᵢ² / 2)` (`integral_exp_sum_mul_stdGaussianPi`). Such an `f` has
  `|Df(x) v| ≤ L ‖v‖` where it is differentiable (`abs_fderiv_apply_le_of_lipschitz`,
  `sum_sq_fderiv_le_of_lipschitz`), is Lipschitz for the largest coordinate with constant `L √n`
  (`lipschitzWith_of_lipschitz_euclidean`), is differentiable at almost every normal input
  (`ae_differentiableAt_of_lipschitz`, Rademacher's theorem) and has `E[exp(a f)] < ∞`
  (`integrable_exp_mul_of_lipschitz`). Along the path `θ ↦ x sin θ + y cos θ` it is Lipschitz
  (`lipschitzWith_path`), `f x - f y` is the integral of its derivative over `[0, π/2]`
  (`sub_eq_integral_deriv_path`), that derivative is `Df(x sin θ + y cos θ)(x cos θ - y sin θ)`
  (`hasDerivAt_path`), and Jensen bounds `exp(λ (f x - f y))` by its average
  (`ofReal_exp_mul_sub_le_path`).
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal InnerProductSpace

namespace MechLib

variable {ι : Type*} [Fintype ι]

/-- `∑ i, (∑ j, t j * e j i) ^ 2 = ∑ j, t j ^ 2` for orthonormal `e`. -/
private theorem sum_sq_sum_orthonormal_aux {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ)
    (he : ∀ j k, ∑ i, e j i * e k i = if j = k then 1 else 0) (t : κ → ℝ) :
    ∑ i, (∑ j, t j * e j i) ^ 2 = ∑ j, t j ^ 2 := by
  calc ∑ i, (∑ j, t j * e j i) ^ 2
      = ∑ i, ∑ j, ∑ k, (t j * e j i) * (t k * e k i) := by
        simp only [sq, Finset.sum_mul_sum]
    _ = ∑ j, ∑ k, ∑ i, (t j * e j i) * (t k * e k i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ j, ∑ k, t j * t k * ∑ i, e j i * e k i := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j, t j ^ 2 := by
        simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]

/-- Orthonormal directions see independent standard normal numbers (a private copy of the
statement used for the rotation of a pair below). -/
private theorem stdGaussianPi_map_orthonormal_aux {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ → ι → ℝ)
    (he : ∀ j k, ∑ i, e j i * e k i = if j = k then 1 else 0) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x j => ∑ i, e j i * x i)
      = Measure.pi fun _ : κ => gaussianReal 0 1 := by
  set L : (ι → ℝ) → (κ → ℝ) := fun x j => ∑ i, e j i * x i with hLdef
  have hL : Measurable L := measurable_pi_iff.2 fun j =>
    Finset.measurable_sum _ fun i _ => (measurable_const_mul _).comp (measurable_pi_apply i)
  have htoLp : Measurable (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ) :=
    WithLp.measurable_toLp 2 _
  have key : ((Measure.pi fun _ : ι => gaussianReal 0 1).map L).map (WithLp.toLp 2)
      = stdGaussian (EuclideanSpace ℝ κ) := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_stdGaussian, charFun_apply, Measure.map_map htoLp hL,
      integral_map (htoLp.comp hL).aemeasurable (by fun_prop)]
    set w : ι → ℝ := fun i => ∑ j, t j * e j i with hw
    have hinner : ∀ x : ι → ℝ,
        ⟪(WithLp.toLp 2 (L x) : EuclideanSpace ℝ κ), t⟫_ℝ = ∑ i, w i * x i := by
      intro x
      rw [show t = WithLp.toLp 2 (WithLp.ofLp t) from rfl, EuclideanSpace.inner_toLp_toLp]
      simp only [dotProduct, star_trivial, hLdef, hw, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [Function.comp_apply, hinner]
    have hs : Measurable (fun x : ι → ℝ => ∑ i, w i * x i) :=
      Finset.measurable_sum _ fun i _ => (measurable_const_mul _).comp (measurable_pi_apply i)
    rw [← integral_map (φ := fun x : ι → ℝ => ∑ i, w i * x i)
      (f := fun y : ℝ => Complex.exp (y * Complex.I)) hs.aemeasurable (by fun_prop),
      stdGaussianPi_map_sum_mul w]
    have hc := charFun_gaussianReal (μ := 0) (v := .mk (∑ i, w i ^ 2)
      (Finset.sum_nonneg fun i _ => sq_nonneg (w i))) 1
    rw [charFun_apply_real] at hc
    simp only [Complex.ofReal_one, one_mul] at hc
    rw [hc]
    congr 1
    have hsq : ∑ i, w i ^ 2 = ‖t‖ ^ 2 := by
      classical
      rw [EuclideanSpace.real_norm_sq_eq, hw]
      exact sum_sq_sum_orthonormal_aux e he (fun j => t j)
    simp only [NNReal.coe_mk, Complex.ofReal_zero, zero_mul, one_pow, mul_one, zero_sub]
    rw [hsq]
    push_cast
    ring
  have hpi := map_pi_eq_stdGaussian (ι := κ)
  have h2 := congrArg (fun μ : Measure (EuclideanSpace ℝ κ) => μ.map (WithLp.ofLp))
    (key.trans hpi.symm)
  simp only at h2
  rw [Measure.map_map (WithLp.measurable_ofLp 2 _) htoLp,
    Measure.map_map (WithLp.measurable_ofLp 2 _) htoLp] at h2
  have hid : (WithLp.ofLp ∘ WithLp.toLp 2 : (κ → ℝ) → (κ → ℝ)) = id := by
    funext x
    rfl
  rw [hid, Measure.map_id, Measure.map_id] at h2
  exact h2

/-- Rotating a pair of independent standard normal vectors: for every angle `θ`,
`(x, y) ↦ (x sin θ + y cos θ, x cos θ - y sin θ)` keeps the law of a pair of independent standard
normal vectors. -/
theorem stdGaussianPi_prod_map_rotate (θ : ℝ) :
    ((Measure.pi fun _ : ι => gaussianReal 0 1).prod (Measure.pi fun _ : ι => gaussianReal 0 1)).map
        (fun p : (ι → ℝ) × (ι → ℝ) =>
          (fun i => p.1 i * sin θ + p.2 i * cos θ, fun i => p.1 i * cos θ - p.2 i * sin θ))
      = (Measure.pi fun _ : ι => gaussianReal 0 1).prod
          (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  classical
  set Ψ := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ) with hΨdef
  have hΨ : MeasurePreserving Ψ (Measure.pi fun _ : ι ⊕ ι => gaussianReal 0 1)
      ((Measure.pi fun _ : ι => gaussianReal 0 1).prod
        (Measure.pi fun _ : ι => gaussianReal 0 1)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι => gaussianReal 0 1)
  set e : ι ⊕ ι → ι ⊕ ι → ℝ := fun r k =>
    Sum.elim (fun j => Sum.elim (fun i => if i = j then sin θ else 0)
        (fun i => if i = j then cos θ else 0))
      (fun j => Sum.elim (fun i => if i = j then cos θ else 0)
        (fun i => if i = j then -sin θ else 0)) r k with hedef
  have he : ∀ r s, ∑ k, e r k * e s k = if r = s then 1 else 0 := by
    rintro (j | j) (j' | j') <;>
      simp only [hedef, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, ite_mul, zero_mul,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, ite_false] <;>
      (rcases eq_or_ne j j' with h | h <;>
        [(subst h; simp; nlinarith [sin_sq_add_cos_sq θ]); simp [h, h.symm]])
  have hmap := stdGaussianPi_map_orthonormal_aux e he
  set L : (ι ⊕ ι → ℝ) → (ι ⊕ ι → ℝ) := fun v r => ∑ k, e r k * v k with hLdef
  have hLm : Measurable L := measurable_pi_iff.2 fun r =>
    Finset.measurable_sum _ fun k _ => (measurable_const_mul _).comp (measurable_pi_apply k)
  set R : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun p =>
    (fun i => p.1 i * sin θ + p.2 i * cos θ, fun i => p.1 i * cos θ - p.2 i * sin θ) with hRdef
  have hRm : Measurable R := by fun_prop
  have hcomm : R ∘ Ψ = Ψ ∘ L := by
    funext v
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change v (Sum.inl i) * sin θ + v (Sum.inr i) * cos θ = ∑ k, e (Sum.inl i) k * v k
      simp only [hedef, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · change v (Sum.inl i) * cos θ - v (Sum.inr i) * sin θ = ∑ k, e (Sum.inr i) k * v k
      simp only [hedef, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
  rw [← hΨ.map_eq, Measure.map_map hRm hΨ.measurable, hcomm,
    ← Measure.map_map hΨ.measurable hLm, hmap]

/-- The moment generating function of a weighted sum of independent standard normal numbers:
`E[exp(∑ cᵢ yᵢ)] = exp(∑ cᵢ² / 2)`. -/
theorem integral_exp_sum_mul_stdGaussianPi (c : ι → ℝ) :
    ∫ y, rexp (∑ i, c i * y i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = rexp ((∑ i, c i ^ 2) / 2) := by
  have h1 : ∀ t : ℝ, ∫ x, rexp (t * x) ∂(gaussianReal 0 1) = rexp (t ^ 2 / 2) := by
    intro t
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
    simp only [mgf] at h
    rw [h]
    simp
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i y => rexp (c i * y))]
  simp_rw [h1]
  rw [← Real.exp_sum, Finset.sum_div]

/-- A function that is `L`-Lipschitz for the Euclidean distance has, where it is differentiable,
derivatives of size at most `L`: `|Df(x) v| ≤ L ‖v‖`. -/
theorem abs_fderiv_apply_le_of_lipschitz {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) {x : ι → ℝ}
    (hd : DifferentiableAt ℝ f x) (v : ι → ℝ) :
    |fderiv ℝ f x v| ≤ L * √(∑ i, v i ^ 2) := by
  have hpath : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hg : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hpath (by simp)
  have hle := hg.le_of_lip' (C := L * √(∑ i, v i ^ 2)) (by positivity)
    (Filter.Eventually.of_forall fun t => by
      have h := hf (x + t • v) x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left] at h
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, zero_smul, add_zero]
      calc |f (x + t • v) - f x| ≤ L * √(∑ i, (t * v i) ^ 2) := h
        _ = L * √(∑ i, v i ^ 2) * |t| := by
          rw [show ∑ i, (t * v i) ^ 2 = t ^ 2 * ∑ i, v i ^ 2 by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
            Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
          ring)
  rwa [Real.norm_eq_abs] at hle

/-- For such a function the derivative's coefficients have `∑ cᵢ² ≤ L²`, with
`Df(x) y = ∑ cᵢ yᵢ`. -/
theorem sum_sq_fderiv_le_of_lipschitz [DecidableEq ι] {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) {x : ι → ℝ}
    (hd : DifferentiableAt ℝ f x) :
    ∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 ≤ L ^ 2 := by
  set c : ι → ℝ := fun i => fderiv ℝ f x (Pi.single i 1) with hc
  have hlin : fderiv ℝ f x c = ∑ i, c i ^ 2 := by
    have h := (fderiv ℝ f x).toLinearMap.pi_apply_eq_sum_univ c
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [hs, smul_eq_mul, sq]
  have h := abs_fderiv_apply_le_of_lipschitz hL hf hd c
  rw [hlin, abs_of_nonneg (by positivity)] at h
  have hS : 0 ≤ ∑ i, c i ^ 2 := by positivity
  have hs : √(∑ i, c i ^ 2) ≤ L := by
    by_cases h0 : ∑ i, c i ^ 2 = 0
    · rw [h0, Real.sqrt_zero]; exact hL
    · have hpos : 0 < √(∑ i, c i ^ 2) := Real.sqrt_pos.2 (lt_of_le_of_ne hS (Ne.symm h0))
      have : √(∑ i, c i ^ 2) * √(∑ i, c i ^ 2) ≤ L * √(∑ i, c i ^ 2) := by
        rw [Real.mul_self_sqrt hS]; exact h
      exact le_of_mul_le_mul_right this hpos
  calc ∑ i, c i ^ 2 = √(∑ i, c i ^ 2) ^ 2 := (Real.sq_sqrt hS).symm
    _ ≤ L ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2

/-- A function `L`-Lipschitz for the Euclidean distance is Lipschitz for the distance of `ι → ℝ`
(the largest coordinate), with constant `L √n`. -/
theorem lipschitzWith_of_lipschitz_euclidean {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) :
    LipschitzWith (Real.toNNReal (L * √(Fintype.card ι))) f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  have hsum : ∑ i, (x i - y i) ^ 2 ≤ Fintype.card ι * ‖x - y‖ ^ 2 := by
    calc ∑ i, (x i - y i) ^ 2 ≤ ∑ _i : ι, ‖x - y‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := norm_le_pi_norm (x - y) i
          rw [Pi.sub_apply, Real.norm_eq_abs] at h
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = Fintype.card ι * ‖x - y‖ ^ 2 := by simp
  calc |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2) := hf x y
    _ ≤ L * √(Fintype.card ι * ‖x - y‖ ^ 2) := by gcongr
    _ = L * √(Fintype.card ι) * ‖x - y‖ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_assoc]

/-- Rademacher's theorem under normal inputs: a function Lipschitz for the Euclidean distance is
differentiable at almost every point for independent standard normal coordinates. -/
theorem ae_differentiableAt_of_lipschitz {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) :
    ∀ᵐ x ∂(Measure.pi fun _ : ι => gaussianReal 0 1), DifferentiableAt ℝ f x := by
  have h := LipschitzWith.ae_differentiableAt (μ := (volume : Measure (ι → ℝ)))
    (lipschitzWith_of_lipschitz_euclidean hL hf)
  rw [stdGaussianPi_eq_withDensity]
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- `exp (a f)` has a finite mean under normal inputs when `f` is Lipschitz for the Euclidean
distance. -/
theorem integrable_exp_mul_of_lipschitz {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (a : ℝ) :
    Integrable (fun y => rexp (a * f y)) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hcont : Continuous f := (lipschitzWith_of_lipschitz_euclidean hL hf).continuous
  set C := |a| * |f 0| + (|a| * L) ^ 2 with hC
  have hint := (integrable_exp_mul_sum_sq_stdGaussianPi (ι := ι) (l := 1 / 4)
    (by norm_num)).const_mul (rexp C)
  refine hint.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h0 := hf y 0
  simp only [Pi.zero_apply, sub_zero] at h0
  set s := √(∑ i, y i ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = ∑ i, y i ^ 2 := Real.sq_sqrt (by positivity)
  have hfy : |f y| ≤ |f 0| + L * s := by
    have := abs_sub_abs_le_abs_sub (f y) (f 0)
    linarith
  have h1 : a * f y ≤ |a| * |f y| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |a| * |f y| ≤ |a| * |f 0| + |a| * L * s := by
    have := mul_le_mul_of_nonneg_left hfy (abs_nonneg a)
    linarith
  have h3 : |a| * L * s ≤ (|a| * L) ^ 2 + s ^ 2 / 4 := by
    nlinarith [sq_nonneg (|a| * L - s / 2)]
  rw [hC, ← hss]
  linarith

/-- Along the path `θ ↦ x sin θ + y cos θ`, a function `L`-Lipschitz for the Euclidean distance is
Lipschitz in `θ`, with constant `L √2 √(‖x‖² + ‖y‖²)`. -/
theorem lipschitzWith_path {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (x y : ι → ℝ) :
    LipschitzWith (Real.toNNReal (L * √2 * √(∑ i, x i ^ 2 + ∑ i, y i ^ 2)))
      (fun θ => f (fun i => x i * sin θ + y i * cos θ)) := by
  set K : ℝ := L * √2 * √(∑ i, x i ^ 2 + ∑ i, y i ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  refine LipschitzWith.of_dist_le_mul fun θ θ' => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK0]
  have hs := Real.abs_sin_sub_sin_le θ θ'
  have hc := Real.abs_cos_sub_cos_le θ θ'
  have hsum : ∑ i, ((x i * sin θ + y i * cos θ) - (x i * sin θ' + y i * cos θ')) ^ 2
      ≤ (2 * (θ - θ') ^ 2) * (∑ i, x i ^ 2 + ∑ i, y i ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hs2 : (sin θ - sin θ') ^ 2 ≤ (θ - θ') ^ 2 := by
      rw [← sq_abs, ← sq_abs (θ - θ')]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    have hc2 : (cos θ - cos θ') ^ 2 ≤ (θ - θ') ^ 2 := by
      rw [← sq_abs, ← sq_abs (θ - θ')]
      exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    have key : ((x i * sin θ + y i * cos θ) - (x i * sin θ' + y i * cos θ')) ^ 2
        ≤ (x i ^ 2 + y i ^ 2) * ((sin θ - sin θ') ^ 2 + (cos θ - cos θ') ^ 2) := by
      nlinarith [sq_nonneg (x i * (cos θ - cos θ') - y i * (sin θ - sin θ'))]
    nlinarith [sq_nonneg (x i), sq_nonneg (y i)]
  calc |f (fun i => x i * sin θ + y i * cos θ) - f (fun i => x i * sin θ' + y i * cos θ')|
      ≤ L * √(∑ i, ((x i * sin θ + y i * cos θ) - (x i * sin θ' + y i * cos θ')) ^ 2) := hf _ _
    _ ≤ L * √((2 * (θ - θ') ^ 2) * (∑ i, x i ^ 2 + ∑ i, y i ^ 2)) := by gcongr
    _ = K * |θ - θ'| := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs, hK]
      ring

/-- Along the path `θ ↦ x sin θ + y cos θ` from `y` (at `0`) to `x` (at `π/2`), a function Lipschitz
for the Euclidean distance changes by the integral of its derivative:
`f x - f y = ∫ over [0, π/2] of d/dθ f(x sin θ + y cos θ)`. -/
theorem sub_eq_integral_deriv_path {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (x y : ι → ℝ) :
    f x - f y = ∫ θ in (0 : ℝ)..(π / 2),
      deriv (fun θ => f (fun i => x i * sin θ + y i * cos θ)) θ := by
  have hftc := ((lipschitzWith_path hL hf x y).lipschitzOnWith
    (s := uIcc (0 : ℝ) (π / 2))).absolutelyContinuousOnInterval.integral_deriv_eq_sub
  rw [hftc]
  simp [Real.sin_pi_div_two, Real.cos_pi_div_two]

omit [Fintype ι] in
/-- The derivative along the path, where `f` is differentiable: `Df(x sin θ + y cos θ)` applied to
`x cos θ - y sin θ`. -/
theorem hasDerivAt_path [Finite ι] {f : (ι → ℝ) → ℝ} (x y : ι → ℝ) {θ : ℝ}
    (hd : DifferentiableAt ℝ f (fun i => x i * sin θ + y i * cos θ)) :
    HasDerivAt (fun θ => f (fun i => x i * sin θ + y i * cos θ))
      (fderiv ℝ f (fun i => x i * sin θ + y i * cos θ) (fun i => x i * cos θ - y i * sin θ)) θ := by
  have := Fintype.ofFinite ι
  have hpath : HasDerivAt (fun θ : ℝ => fun i => x i * sin θ + y i * cos θ)
      (fun i => x i * cos θ - y i * sin θ) θ := by
    refine hasDerivAt_pi.2 fun i => ?_
    have h := ((hasDerivAt_sin θ).const_mul (x i)).add ((hasDerivAt_cos θ).const_mul (y i))
    convert h using 1
    ring
  exact hd.hasFDerivAt.comp_hasDerivAt θ hpath

/-- Jensen along the path: `exp(λ (f x - f y))` is at most the average over `θ ∈ (0, π/2]` of
`exp(λ (π/2) d/dθ f(x sin θ + y cos θ))`. -/
theorem ofReal_exp_mul_sub_le_path {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (x y : ι → ℝ) (lam : ℝ) :
    ENNReal.ofReal (rexp (lam * (f x - f y)))
      ≤ ENNReal.ofReal (2 / π) * ∫⁻ θ in Ioc 0 (π / 2), ENNReal.ofReal (rexp (lam * (π / 2)
          * deriv (fun θ => f (fun i => x i * sin θ + y i * cos θ)) θ)) := by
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
  have hint : IntegrableOn (fun θ => lam * (π / 2) * deriv g θ) (Ioc 0 (π / 2)) :=
    Measure.integrableOn_of_bounded hvol (hDm.const_mul _).aestronglyMeasurable
      (M := |lam| * (π / 2) * K) (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hπ]
        exact mul_le_mul_of_nonneg_left (hD θ) (by positivity))
  have hint2 : IntegrableOn (fun θ => rexp (lam * (π / 2) * deriv g θ)) (Ioc 0 (π / 2)) :=
    Measure.integrableOn_of_bounded hvol
      (Real.measurable_exp.comp (hDm.const_mul _)).aestronglyMeasurable
      (M := rexp (|lam| * (π / 2) * K)) (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul, abs_mul, abs_of_pos hπ]
        exact mul_le_mul_of_nonneg_left (hD θ) (by positivity))
  have hjensen := ConvexOn.map_set_average_le convexOn_exp continuousOn_exp isClosed_univ
    (by simp [Real.pi_pos]) hvol (ae_of_all _ fun _ => Set.mem_univ _) hint hint2
  have hreal : volume.real (Ioc (0 : ℝ) (π / 2)) = π / 2 := by
    rw [Real.volume_real_Ioc_of_le hπ.le, sub_zero]
  rw [setAverage_eq, setAverage_eq, hreal, smul_eq_mul, smul_eq_mul,
    integral_const_mul, ← intervalIntegral.integral_of_le hπ.le,
    ← sub_eq_integral_deriv_path hL hf x y] at hjensen
  have hlhs : (π / 2)⁻¹ * (lam * (π / 2) * (f x - f y)) = lam * (f x - f y) := by
    field_simp
  rw [hlhs] at hjensen
  rw [← ofReal_integral_eq_lintegral_ofReal hint2
      (ae_of_all _ fun θ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hjensen.trans (le_of_eq ?_))
  rw [show (2 : ℝ) / π = (π / 2)⁻¹ by field_simp]

/-- A derivative on `ι → ℝ` in coordinates: `Df(x) v = ∑ vᵢ Df(x) eᵢ`. -/
theorem fderiv_apply_eq_sum [DecidableEq ι] (f : (ι → ℝ) → ℝ) (x v : ι → ℝ) :
    fderiv ℝ f x v = ∑ i, v i * fderiv ℝ f x (Pi.single i 1) := by
  have h := (fderiv ℝ f x).toLinearMap.pi_apply_eq_sum_univ v
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    funext j
    simp [Pi.single_apply, eq_comm]
  rw [hs, smul_eq_mul]

omit [Fintype ι] in
/-- `(x, v) ↦ Df(x) v` is measurable. -/
theorem measurable_fderiv_apply_prod [Finite ι] (f : (ι → ℝ) → ℝ) :
    Measurable (fun q : (ι → ℝ) × (ι → ℝ) => fderiv ℝ f q.1 q.2) := by
  classical
  have := Fintype.ofFinite ι
  have h : (fun q : (ι → ℝ) × (ι → ℝ) => fderiv ℝ f q.1 q.2)
      = fun q => ∑ i, q.2 i * fderiv ℝ f q.1 (Pi.single i 1) :=
    funext fun q => fderiv_apply_eq_sum f q.1 q.2
  rw [h]
  exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).mul
    ((measurable_fderiv_apply_const ℝ f (Pi.single i 1)).comp measurable_fst)

/-- Under independent standard normal `y`, the derivative of a function `L`-Lipschitz for the
Euclidean distance, applied to `y`, has `E[exp(a Df(x) y)] ≤ exp(a² L² / 2)`, at every `x`. -/
theorem lintegral_exp_fderiv_le {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (a : ℝ) (x : ι → ℝ) :
    ∫⁻ y, ENNReal.ofReal (rexp (a * fderiv ℝ f x y))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ ENNReal.ofReal (rexp (a ^ 2 * L ^ 2 / 2)) := by
  classical
  set c : ι → ℝ := fun i => a * fderiv ℝ f x (Pi.single i 1) with hc
  have hform : ∀ y : ι → ℝ, a * fderiv ℝ f x y = ∑ i, c i * y i := fun y => by
    rw [fderiv_apply_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hc]; ring
  simp_rw [hform]
  have hint : Integrable (fun y : ι → ℝ => rexp (∑ i, c i * y i))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    have h := Integrable.fintype_prod (f := fun i (y : ℝ) => rexp (c i * y))
      (μ := fun _ : ι => gaussianReal 0 1) (fun i => integrable_exp_mul_gaussianReal (c i))
    simpa only [← Real.exp_sum] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => (Real.exp_pos _).le),
    integral_exp_sum_mul_stdGaussianPi]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hsum : ∑ i, c i ^ 2 = a ^ 2 * ∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hc]; ring
  rw [hsum]
  by_cases hd : DifferentiableAt ℝ f x
  · have h := sum_sq_fderiv_le_of_lipschitz hL hf hd
    have ha : 0 ≤ a ^ 2 := sq_nonneg a
    nlinarith
  · simp only [fderiv_zero_of_not_differentiableAt hd]
    simp only [zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, zero_div]
    positivity

/-- The same for an independent pair `(x, y)`. -/
theorem lintegral_prod_exp_fderiv_le {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (a : ℝ) :
    ∫⁻ q, ENNReal.ofReal (rexp (a * fderiv ℝ f q.1 q.2))
        ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod
          (Measure.pi fun _ : ι => gaussianReal 0 1))
      ≤ ENNReal.ofReal (rexp (a ^ 2 * L ^ 2 / 2)) := by
  classical
  have hH : Measurable (fun q : (ι → ℝ) × (ι → ℝ) =>
      ENNReal.ofReal (rexp (a * fderiv ℝ f q.1 q.2))) :=
    (Real.measurable_exp.comp ((measurable_fderiv_apply_prod f).const_mul a)).ennreal_ofReal
  rw [lintegral_prod _ hH.aemeasurable]
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (rexp (a * fderiv ℝ f (x, y).1 (x, y).2))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ ∫⁻ _x, ENNReal.ofReal (rexp (a ^ 2 * L ^ 2 / 2))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) :=
        lintegral_mono fun x => lintegral_exp_fderiv_le hL hf a x
    _ = ENNReal.ofReal (rexp (a ^ 2 * L ^ 2 / 2)) := by simp

/-- At each angle, the derivative along the path has the law of `Df(x) y` for an independent pair:
`E[exp(a d/dθ f(x sin θ + y cos θ))] = E[exp(a Df(x) y)]`, when `f` is differentiable almost
everywhere. -/
theorem lintegral_exp_deriv_path_eq {f : (ι → ℝ) → ℝ}
    (hdiff : ∀ᵐ x ∂(Measure.pi fun _ : ι => gaussianReal 0 1), DifferentiableAt ℝ f x)
    (a θ : ℝ) :
    ∫⁻ p, ENNReal.ofReal (rexp (a * deriv (fun θ => f (fun i => p.1 i * sin θ + p.2 i * cos θ)) θ))
        ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod
          (Measure.pi fun _ : ι => gaussianReal 0 1))
      = ∫⁻ q, ENNReal.ofReal (rexp (a * fderiv ℝ f q.1 q.2))
        ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod
          (Measure.pi fun _ : ι => gaussianReal 0 1)) := by
  classical
  set P := (Measure.pi fun _ : ι => gaussianReal 0 1).prod
    (Measure.pi fun _ : ι => gaussianReal 0 1) with hP
  set R : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun p =>
    (fun i => p.1 i * sin θ + p.2 i * cos θ, fun i => p.1 i * cos θ - p.2 i * sin θ) with hR
  have hRm : Measurable R := by fun_prop
  have hmap : P.map R = P := stdGaussianPi_prod_map_rotate θ
  have hH : Measurable (fun q : (ι → ℝ) × (ι → ℝ) =>
      ENNReal.ofReal (rexp (a * fderiv ℝ f q.1 q.2))) :=
    (Real.measurable_exp.comp ((measurable_fderiv_apply_prod f).const_mul a)).ennreal_ofReal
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

/-- The exponential moment bound, with almost everywhere differentiability as a hypothesis. -/
private theorem integral_exp_mul_sub_integral_le_aux {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2))
    (hdiff : ∀ᵐ x ∂(Measure.pi fun _ : ι => gaussianReal 0 1), DifferentiableAt ℝ f x) (lam : ℝ) :
    ∫ x, rexp (lam * (f x - ∫ y, f y ∂(Measure.pi fun _ : ι => gaussianReal 0 1)))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ rexp (lam ^ 2 * π ^ 2 * L ^ 2 / 8) := by
  classical
  set μ := Measure.pi fun _ : ι => gaussianReal 0 1 with hμ
  set m := ∫ y, f y ∂μ with hm
  have hcont : Continuous f := (lipschitzWith_of_lipschitz_euclidean hL hf).continuous
  have hfm : Measurable f := hcont.measurable
  -- f has a finite mean: |f| ≤ exp f + exp (-f)
  have hfI : Integrable f μ := by
    refine ((integrable_exp_mul_of_lipschitz hL hf 1).add
      (integrable_exp_mul_of_lipschitz hL hf (-1))).mono' hfm.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply, one_mul, neg_one_mul]
    rcases le_total 0 (f y) with h | h
    · rw [abs_of_nonneg h]
      linarith [Real.add_one_le_exp (f y), Real.exp_pos (-f y)]
    · rw [abs_of_nonpos h]
      linarith [Real.add_one_le_exp (-f y), Real.exp_pos (f y)]
  have hexpI : ∀ a : ℝ, Integrable (fun y => rexp (a * f y)) μ :=
    integrable_exp_mul_of_lipschitz hL hf
  -- the integrand as a lintegral
  have hint1 : Integrable (fun x => rexp (lam * (f x - m))) μ := by
    have h := (hexpI lam).const_mul (rexp (-(lam * m)))
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only
    rw [← Real.exp_add]
    ring_nf
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun x => (Real.exp_pos _).le)]
  -- Jensen in the second variable: exp(λ (f x - E f)) ≤ E_y exp(λ (f x - f y))
  have hB : ∀ x, ENNReal.ofReal (rexp (lam * (f x - m)))
      ≤ ∫⁻ y, ENNReal.ofReal (rexp (lam * (f x - f y))) ∂μ := by
    intro x
    have hg1 : Integrable (fun y => lam * (f x - f y)) μ :=
      ((integrable_const (f x)).sub hfI).const_mul lam
    have hg2 : Integrable (fun y => rexp (lam * (f x - f y))) μ := by
      have h := (hexpI (-lam)).const_mul (rexp (lam * f x))
      refine h.congr (ae_of_all _ fun y => ?_)
      simp only
      rw [← Real.exp_add]
      ring_nf
    have hj := ConvexOn.map_integral_le convexOn_exp continuousOn_exp isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) hg1 hg2
    rw [integral_const_mul, integral_sub (integrable_const _) hfI, integral_const,
      probReal_univ, one_smul] at hj
    rw [← ofReal_integral_eq_lintegral_ofReal hg2 (ae_of_all _ fun y => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hj
  -- the joint function of the pair and the angle is measurable
  set D : (ι → ℝ) × (ι → ℝ) → ℝ → ℝ := fun p θ =>
    deriv (fun θ => f (fun i => p.1 i * sin θ + p.2 i * cos θ)) θ with hD
  have hDm : Measurable (Function.uncurry D) := by
    have := measurable_deriv_with_param (𝕜 := ℝ)
      (f := fun (p : (ι → ℝ) × (ι → ℝ)) (θ : ℝ) => f (fun i => p.1 i * sin θ + p.2 i * cos θ))
      (by fun_prop)
    exact this
  calc ∫⁻ x, ENNReal.ofReal (rexp (lam * (f x - m))) ∂μ
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (rexp (lam * (f x - f y))) ∂μ ∂μ := lintegral_mono hB
    _ = ∫⁻ p, ENNReal.ofReal (rexp (lam * (f p.1 - f p.2))) ∂(μ.prod μ) :=
        (lintegral_prod (fun p : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal (rexp (lam * (f p.1 - f p.2))))
          (Real.measurable_exp.comp (((hfm.comp measurable_fst).sub
            (hfm.comp measurable_snd)).const_mul lam)).ennreal_ofReal.aemeasurable).symm
    _ ≤ ∫⁻ p, (ENNReal.ofReal (2 / π) * ∫⁻ θ in Ioc 0 (π / 2),
          ENNReal.ofReal (rexp (lam * (π / 2) * D p θ))) ∂(μ.prod μ) :=
        lintegral_mono fun p => ofReal_exp_mul_sub_le_path hL hf p.1 p.2 lam
    _ = ENNReal.ofReal (2 / π) * ∫⁻ θ in Ioc 0 (π / 2), (∫⁻ p,
          ENNReal.ofReal (rexp (lam * (π / 2) * D p θ)) ∂(μ.prod μ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_lintegral_swap ?_
        exact ((Real.measurable_exp.comp (hDm.const_mul _)).ennreal_ofReal).aemeasurable
    _ = ENNReal.ofReal (2 / π) * ∫⁻ _θ in Ioc 0 (π / 2), (∫⁻ q,
          ENNReal.ofReal (rexp (lam * (π / 2) * fderiv ℝ f q.1 q.2)) ∂(μ.prod μ)) := by
        congr 1
        refine lintegral_congr fun θ => ?_
        exact lintegral_exp_deriv_path_eq hdiff (lam * (π / 2)) θ
    _ ≤ ENNReal.ofReal (2 / π) * ∫⁻ _θ in Ioc 0 (π / 2),
          ENNReal.ofReal (rexp ((lam * (π / 2)) ^ 2 * L ^ 2 / 2)) := by
        gcongr with θ
        exact lintegral_prod_exp_fderiv_le hL hf _
    _ = ENNReal.ofReal (rexp (lam ^ 2 * π ^ 2 * L ^ 2 / 8)) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hπ : π ≠ 0 := Real.pi_ne_zero
        field_simp
        ring_nf

/-- **Gaussian concentration for Lipschitz functions** (Maurey and Pisier): if `f` is
`L`-Lipschitz for the Euclidean distance, then under independent standard normal inputs
`E[exp(λ (f - E f))] ≤ exp(λ² π² L² / 8)` for every `λ`. -/
theorem integral_exp_mul_sub_integral_le_of_lipschitz {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (lam : ℝ) :
    ∫ x, rexp (lam * (f x - ∫ y, f y ∂(Measure.pi fun _ : ι => gaussianReal 0 1)))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ rexp (lam ^ 2 * π ^ 2 * L ^ 2 / 8) :=
  integral_exp_mul_sub_integral_le_aux hL hf (ae_differentiableAt_of_lipschitz hL hf) lam

/-- The upper tail of a Lipschitz function of normal inputs (Maurey and Pisier): if `f` is
`L`-Lipschitz for the Euclidean distance (`L > 0`), then `P(f - E f ≥ t) ≤ exp(-2 t² / (π² L²))`
for `t ≥ 0`. -/
theorem stdGaussianPi_real_le_sub_integral_le_of_lipschitz {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | t ≤ f x - ∫ y, f y ∂(Measure.pi fun _ : ι => gaussianReal 0 1)}
      ≤ rexp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2))) := by
  set μ := Measure.pi fun _ : ι => gaussianReal 0 1 with hμ
  set m := ∫ y, f y ∂μ with hm
  set lam := 4 * t / (π ^ 2 * L ^ 2) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hint : Integrable (fun x => rexp (lam * (f x - m))) μ := by
    have h := (integrable_exp_mul_of_lipschitz hL.le hf lam).const_mul (rexp (-(lam * m)))
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only
    rw [← Real.exp_add]
    ring_nf
  have h := measure_ge_le_exp_mul_mgf (X := fun x => f x - m) (μ := μ) t hlam0 hint
  have hmgf : mgf (fun x => f x - m) μ lam ≤ rexp (lam ^ 2 * π ^ 2 * L ^ 2 / 8) :=
    integral_exp_mul_sub_integral_le_of_lipschitz hL.le hf lam
  calc μ.real {x | t ≤ f x - m} ≤ rexp (-lam * t) * mgf (fun x => f x - m) μ lam := h
    _ ≤ rexp (-lam * t) * rexp (lam ^ 2 * π ^ 2 * L ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = rexp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2))) := by
        rw [← Real.exp_add]
        congr 1
        rw [hlam]
        have hπ : π ≠ 0 := Real.pi_ne_zero
        have hL0 : L ≠ 0 := hL.ne'
        field_simp
        ring

/-- The lower tail: `P(f - E f ≤ -t) ≤ exp(-2 t² / (π² L²))` for `t ≥ 0`. -/
theorem stdGaussianPi_real_sub_integral_le_neg_le_of_lipschitz {f : (ι → ℝ) → ℝ} {L : ℝ}
    (hL : 0 < L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | f x - ∫ y, f y ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ -t}
      ≤ rexp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2))) := by
  have hf' : ∀ x y, |(-f) x - (-f) y| ≤ L * √(∑ i, (x i - y i) ^ 2) := fun x y => by
    simp only [Pi.neg_apply, neg_sub_neg]
    rw [abs_sub_comm]
    exact hf x y
  have h := stdGaussianPi_real_le_sub_integral_le_of_lipschitz hL hf' ht
  have hset : {x | t ≤ (-f) x - ∫ y, (-f) y ∂(Measure.pi fun _ : ι => gaussianReal 0 1)}
      = {x | f x - ∫ y, f y ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ -t} := by
    ext x
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg]
    constructor <;> intro h <;> linarith
  rwa [hset] at h

/-- Both tails: `P(|f - E f| ≥ t) ≤ 2 exp(-2 t² / (π² L²))` for `t ≥ 0`. -/
theorem stdGaussianPi_real_le_abs_sub_integral_le_of_lipschitz {f : (ι → ℝ) → ℝ} {L : ℝ}
    (hL : 0 < L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | t ≤ |f x - ∫ y, f y ∂(Measure.pi fun _ : ι => gaussianReal 0 1)|}
      ≤ 2 * rexp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2))) := by
  set μ := Measure.pi fun _ : ι => gaussianReal 0 1 with hμ
  have hsub : {x | t ≤ |f x - ∫ y, f y ∂μ|}
      ⊆ {x | t ≤ f x - ∫ y, f y ∂μ} ∪ {x | f x - ∫ y, f y ∂μ ≤ -t} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases le_abs'.1 hx with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl h
  calc μ.real {x | t ≤ |f x - ∫ y, f y ∂μ|}
      ≤ μ.real ({x | t ≤ f x - ∫ y, f y ∂μ} ∪ {x | f x - ∫ y, f y ∂μ ≤ -t}) :=
        measureReal_mono hsub
    _ ≤ μ.real {x | t ≤ f x - ∫ y, f y ∂μ} + μ.real {x | f x - ∫ y, f y ∂μ ≤ -t} :=
        measureReal_union_le _ _
    _ ≤ rexp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2))) + rexp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2))) :=
        add_le_add (stdGaussianPi_real_le_sub_integral_le_of_lipschitz hL hf ht)
          (stdGaussianPi_real_sub_integral_le_neg_le_of_lipschitz hL hf ht)
    _ = 2 * rexp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2))) := by ring

end MechLib
