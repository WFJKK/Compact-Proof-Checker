import MechLib.GaussianLinear
import MechLib.Homogeneous
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Normal inputs: symmetries, wedges and cones

Inputs `x : ι → ℝ` of independent standard normal numbers (`Measure.pi` of `gaussianReal 0 1`).

* Sign symmetry: `x ↦ -x` keeps the law of centred independent normal coordinates
  (`pi_gaussianReal_map_neg`).
* Orthonormal directions see independent standard normal numbers: for orthonormal `e j : ι → ℝ`
  (`j : κ`), the projections `(∑ i, e j i * x i)_j` are independent standard normal
  (`stdGaussianPi_map_orthonormal`). With `κ = ι` this is rotation invariance.
* In the plane the angle is uniform: a measurable set that, seen from the origin, takes the
  directions of angle in `I` has probability `vol (I ∩ (-π, π)) / (2π)`
  (`gaussianReal_prod_cone`). A wedge of opening `π - α` has probability `(π - α) / (2π)`
  (`gaussianReal_prod_wedge`).
* Two half-spaces through the origin (Sheppard's formula): for nonzero `u v : ι → ℝ` with cosine
  `ρ = ⟨u, v⟩ / (‖u‖ ‖v‖)`, `P(0 < ⟨u, x⟩ ∧ 0 < ⟨v, x⟩) = (π - arccos ρ) / (2π)
  = 1/4 + arcsin ρ / (2π)` (`stdGaussianPi_real_wedge`, `stdGaussianPi_real_wedge_arcsin`).
* Three half-spaces through the origin: `P(0 < ⟨u, x⟩ ∧ 0 < ⟨v, x⟩ ∧ 0 < ⟨w, x⟩)
  = 1/8 + (arcsin ρ_uv + arcsin ρ_uw + arcsin ρ_vw) / (4π)` (`stdGaussianPi_real_three`).

A bias-free ReLU network is positively homogeneous, so the inputs it gets right form a cone
(`MechLib.Homogeneous`); pieces of such a cone cut out by at most three half-spaces through the
origin have these exact probabilities.
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal InnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- Centred independent normal coordinates are symmetric: `x ↦ -x` keeps their law. -/
theorem pi_gaussianReal_map_neg (v : ι → ℝ≥0) :
    (Measure.pi fun i => gaussianReal 0 (v i)).map (fun x => -x)
      = Measure.pi fun i => gaussianReal 0 (v i) := by
  have e : (fun x : ι → ℝ => -x) = fun x i => -(x i) := rfl
  rw [e, Measure.pi_map_pi (fun i => measurable_neg.aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_map_neg, neg_zero]

/-- `∑ i, (∑ j, t j * e j i) ^ 2 = ∑ j, t j ^ 2` for orthonormal `e`. -/
private theorem sum_sq_sum_orthonormal {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ)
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

/-- Orthonormal directions see independent standard normal numbers. If the vectors `e j : ι → ℝ`
(`j : κ`) are orthonormal, `∑ i, e j i * e k i = if j = k then 1 else 0`, the projections
`(∑ i, e j i * x i)_j` of independent standard normal `x` are independent standard normal. With
`κ = ι` (an orthogonal matrix) this says the law is unchanged by rotations. -/
theorem stdGaussianPi_map_orthonormal {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ)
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
      exact sum_sq_sum_orthonormal e he (fun j => t j)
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

section Plane

/-- The standard normal law on the plane has the density `φ(p.1) φ(p.2)`. -/
private theorem gaussianReal_prod_eq_withDensity :
    (gaussianReal 0 1).prod (gaussianReal 0 1)
      = (volume : Measure (ℝ × ℝ)).withDensity
          (fun p => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    Measure.volume_eq_prod]

/-- The density depends on the distance to the origin only. -/
private theorem gaussianPDF_polar (r θ : ℝ) :
    gaussianPDF 0 1 (r * cos θ) * gaussianPDF 0 1 (r * sin θ)
      = gaussianPDF 0 1 r * gaussianPDF 0 1 0 := by
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  have h : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 + 0 ^ 2 := by
    have := sin_sq_add_cos_sq θ
    nlinarith [this]
  have e1 : rexp (-(r * cos θ) ^ 2 / 2) * rexp (-(r * sin θ) ^ 2 / 2)
      = rexp (-(r ^ 2) / 2) * rexp (-(0 : ℝ) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith
  calc (√(2 * π))⁻¹ * rexp (-(r * cos θ) ^ 2 / 2) * ((√(2 * π))⁻¹ * rexp (-(r * sin θ) ^ 2 / 2))
      = (√(2 * π))⁻¹ * (√(2 * π))⁻¹
          * (rexp (-(r * cos θ) ^ 2 / 2) * rexp (-(r * sin θ) ^ 2 / 2)) := by
        ring
    _ = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ * (rexp (-(r ^ 2) / 2) * rexp (-(0 : ℝ) ^ 2 / 2)) := by rw [e1]
    _ = (√(2 * π))⁻¹ * rexp (-r ^ 2 / 2) * ((√(2 * π))⁻¹ * rexp (-(0 : ℝ) ^ 2 / 2)) := by ring

/-- The probability of a planar set described by its angles, through the radial factor
`K = ∫⁻ r > 0, r φ(r) φ(0)`. -/
private theorem gaussianReal_prod_cone_aux {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {I : Set ℝ}
    (hI : MeasurableSet I)
    (h : ∀ r : ℝ, 0 < r → ∀ θ ∈ Ioo (-π) π, ((r * cos θ, r * sin θ) ∈ S ↔ θ ∈ I)) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) S
      = (∫⁻ r in Ioi 0, ENNReal.ofReal r * (gaussianPDF 0 1 r * gaussianPDF 0 1 0))
        * volume (I ∩ Ioo (-π) π) := by
  set dens : ℝ × ℝ → ℝ≥0∞ := fun p => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 with hdens
  have hdm : Measurable dens :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  set ρ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r * (gaussianPDF 0 1 r * gaussianPDF 0 1 0) with hρ
  have hρm : Measurable ρ :=
    ENNReal.measurable_ofReal.mul ((measurable_gaussianPDF 0 1).mul measurable_const)
  rw [gaussianReal_prod_eq_withDensity, withDensity_apply _ hS, ← lintegral_indicator hS,
    ← lintegral_comp_polarCoord_symm]
  have hcongr : ∀ q ∈ polarCoord.target,
      ENNReal.ofReal q.1 • S.indicator dens (polarCoord.symm q) = ρ q.1 * I.indicator 1 q.2 := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    simp only [mem_Ioi] at hr
    have hsymm : polarCoord.symm (r, θ) = (r * cos θ, r * sin θ) := rfl
    rw [hsymm, smul_eq_mul]
    by_cases hθI : θ ∈ I
    · have hin : (r * cos θ, r * sin θ) ∈ S := (h r hr θ hθ).2 hθI
      rw [indicator_of_mem hin, indicator_of_mem hθI, hdens, Pi.one_apply, mul_one, hρ]
      simp only
      rw [gaussianPDF_polar]
    · have hout : (r * cos θ, r * sin θ) ∉ S := fun hm => hθI ((h r hr θ hθ).1 hm)
      rw [indicator_of_notMem hout, indicator_of_notMem hθI, mul_zero, mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hρm.aemeasurable ((measurable_one.indicator hI).aemeasurable),
    lintegral_indicator_one hI, Measure.restrict_apply hI]

/-- In the plane the angle of a standard normal point is uniform. If a measurable set `S`, seen from
the origin, takes exactly the directions whose angle in `(-π, π)` lies in a measurable `I` (for
every `r > 0` and `θ ∈ (-π, π)`, `(r cos θ, r sin θ) ∈ S ↔ θ ∈ I`), then `S` has probability
`vol (I ∩ (-π, π)) / (2π)` under two independent standard normal coordinates. -/
theorem gaussianReal_prod_cone {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {I : Set ℝ}
    (hI : MeasurableSet I)
    (h : ∀ r : ℝ, 0 < r → ∀ θ ∈ Ioo (-π) π, ((r * cos θ, r * sin θ) ∈ S ↔ θ ∈ I)) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) S
      = volume (I ∩ Ioo (-π) π) / ENNReal.ofReal (2 * π) := by
  set K := ∫⁻ r in Ioi 0, ENNReal.ofReal r * (gaussianPDF 0 1 r * gaussianPDF 0 1 0) with hK
  have hall := gaussianReal_prod_cone_aux (S := univ) MeasurableSet.univ (I := univ)
    MeasurableSet.univ (fun r _ θ _ => by simp)
  rw [measure_univ, univ_inter, Real.volume_Ioo, ← hK] at hall
  have h2π : (2 : ℝ) * π = π - -π := by ring
  have hc0 : ENNReal.ofReal (2 * π) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hct : ENNReal.ofReal (2 * π) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hKinv : K = (ENNReal.ofReal (2 * π))⁻¹ := by
    rw [h2π]
    exact ENNReal.eq_inv_of_mul_eq_one_left hall.symm
  rw [gaussianReal_prod_cone_aux hS hI h, ← hK, hKinv, mul_comm, div_eq_mul_inv]

/-- A wedge in the plane: for `0 ≤ α ≤ π`, the points with `0 < p.1` and `0 < cos α p.1 + sin α p.2`
(the directions between angle `α - π/2` and `π/2`) have probability `(π - α) / (2π)` under two
independent standard normal coordinates. -/
theorem gaussianReal_prod_wedge {α : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ π) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p | 0 < p.1 ∧ 0 < cos α * p.1 + sin α * p.2}
      = ENNReal.ofReal ((π - α) / (2 * π)) := by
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
  rw [gaussianReal_prod_cone hS measurableSet_Ioo hangle]
  have hsub : Ioo (α - π / 2) (π / 2) ∩ Ioo (-π) π = Ioo (α - π / 2) (π / 2) := by
    refine inter_eq_left.2 fun θ hθ => ⟨?_, ?_⟩
    · linarith [hθ.1, Real.pi_pos]
    · linarith [hθ.2, Real.pi_pos]
  rw [hsub, Real.volume_Ioo, ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  ring

end Plane

section Wedge

/-- Two half-spaces through the origin (Sheppard's formula). For nonzero `u v : ι → ℝ` with cosine
`ρ = (∑ u i v i) / (√(∑ u i²) √(∑ v i²))`, independent standard normal `x` has
`P(0 < ∑ u i x i ∧ 0 < ∑ v i x i) = (π - arccos ρ) / (2π)`: the share of directions between the two
half-spaces' boundaries. -/
theorem stdGaussianPi_real_wedge {u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i}
      = (π - arccos ((∑ i, u i * v i) / (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2)))) / (2 * π) := by
  classical
  set nu := √(∑ i, u i ^ 2) with hnudef
  set nv := √(∑ i, v i ^ 2) with hnvdef
  have hsu : 0 < ∑ i, u i ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (sum_sq_ne_zero_of_ne_zero hu).symm
  have hsv : 0 < ∑ i, v i ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (sum_sq_ne_zero_of_ne_zero hv).symm
  have hnu : 0 < nu := Real.sqrt_pos.2 hsu
  have hnv : 0 < nv := Real.sqrt_pos.2 hsv
  have hnu2 : nu ^ 2 = ∑ i, u i ^ 2 := Real.sq_sqrt hsu.le
  have hnv2 : nv ^ 2 = ∑ i, v i ^ 2 := Real.sq_sqrt hsv.le
  set d := ∑ i, u i * v i with hd
  set e0 : ι → ℝ := fun i => u i / nu with he0
  set a := d / nu with ha
  set w : ι → ℝ := fun i => v i - a * e0 i with hw
  -- the facts about `e0` and `w`
  have he0e0 : ∑ i, e0 i * e0 i = 1 := by
    have h : ∑ i, e0 i * e0 i = (∑ i, u i ^ 2) / nu ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by simp only [he0]; ring
    rw [h, ← hnu2]
    exact div_self (pow_pos hnu 2).ne'
  have hve0 : ∑ i, v i * e0 i = a := by
    simp only [he0, ha, hd, mul_div_assoc', ← Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hwe0 : ∑ i, w i * e0 i = 0 := by
    simp only [hw, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, he0e0, hve0]
    ring
  have hww : ∑ i, w i ^ 2 = nv ^ 2 - a ^ 2 := by
    have : ∑ i, w i ^ 2 = ∑ i, v i ^ 2 - 2 * a * ∑ i, v i * e0 i + a ^ 2 * ∑ i, e0 i * e0 i := by
      simp only [hw, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hve0, he0e0, hnv2]
    ring
  have hux : ∀ x : ι → ℝ, ∑ i, u i * x i = nu * ∑ i, e0 i * x i := by
    intro x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [he0]
      field_simp
  have hvx : ∀ x : ι → ℝ, ∑ i, v i * x i = a * ∑ i, e0 i * x i + ∑ i, w i * x i := by
    intro x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [hw]; ring
  have ha2 : a ^ 2 ≤ nv ^ 2 := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (w i))
    linarith [hww]
  have hρ : d / (nu * nv) = a / nv := by
    rw [ha, div_div]
  rw [hρ]
  clear_value a
  have hρ1 : -1 ≤ a / nv ∧ a / nv ≤ 1 := by
    have h := abs_le_of_sq_le_sq' ha2 hnv.le
    constructor
    · rw [le_div_iff₀ hnv]
      linarith [h.1]
    · rw [div_le_iff₀ hnv]
      linarith [h.2]
  by_cases hw0 : w = 0
  · -- `v` points along `u`
    have hwi : ∀ i, w i = 0 := fun i => congrFun hw0 i
    have hvx' : ∀ x : ι → ℝ, ∑ i, v i * x i = a * ∑ i, e0 i * x i := by
      intro x
      rw [hvx x]
      simp [hwi]
    have hnva : nv ^ 2 = a ^ 2 := by
      have := hww
      simp only [hwi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero] at this
      linarith
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0] at hnva
      have : nv ^ 2 = 0 := by simpa using hnva
      exact hnv.ne' (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · -- opposite directions: the two half-spaces do not meet
      have hnv' : nv = -a :=
        (sq_eq_sq₀ hnv.le (by linarith)).1 (by rw [hnva]; ring)
      have hempty : {x : ι → ℝ | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        intro h1
        rw [hux x] at h1
        rw [hvx' x]
        have : 0 < ∑ i, e0 i * x i := pos_of_mul_pos_right h1 hnu.le
        nlinarith
      rw [hempty, measureReal_empty, hnv', div_neg, div_self ha0, arccos_neg_one, sub_self,
        zero_div]
    · -- same direction: one half-space
      have hnv' : nv = a :=
        (sq_eq_sq₀ hnv.le hpos.le).1 hnva
      have hone : {x : ι → ℝ | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i}
          = {x | 0 < ∑ i, u i * x i} := by
        ext x
        simp only [mem_ofPred_eq]
        constructor
        · exact fun h => h.1
        · intro h1
          refine ⟨h1, ?_⟩
          rw [hux x] at h1
          rw [hvx' x]
          exact mul_pos hpos (pos_of_mul_pos_right h1 hnu.le)
      rw [hone, stdGaussianPi_real_sum_mul_pos hu, hnv', div_self ha0, arccos_one, sub_zero]
      field_simp
  · -- `v` has a part `w ≠ 0` orthogonal to `u`
    have hsw : 0 < ∑ i, w i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (sum_sq_ne_zero_of_ne_zero hw0).symm
    set c := √(∑ i, w i ^ 2) with hcdef
    have hc : 0 < c := Real.sqrt_pos.2 hsw
    have hc2 : c ^ 2 = ∑ i, w i ^ 2 := Real.sq_sqrt hsw.le
    set e1 : ι → ℝ := fun i => w i / c with he1
    have he1e1 : ∑ i, e1 i * e1 i = 1 := by
      have h : ∑ i, e1 i * e1 i = (∑ i, w i ^ 2) / c ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by simp only [he1]; ring
      rw [h, ← hc2]
      exact div_self (pow_pos hc 2).ne'
    have he0e1 : ∑ i, e0 i * e1 i = 0 := by
      simp only [he1, mul_div_assoc', ← Finset.sum_div]
      rw [show ∑ i, e0 i * w i = ∑ i, w i * e0 i from
        Finset.sum_congr rfl fun i _ => mul_comm _ _, hwe0, zero_div]
    have hwx : ∀ x : ι → ℝ, ∑ i, w i * x i = c * ∑ i, e1 i * x i := by
      intro x
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [he1]
        field_simp
    set E : Fin 2 → ι → ℝ := ![e0, e1] with hE
    have hON : ∀ j k : Fin 2, ∑ i, E j i * E k i = if j = k then 1 else 0 := by
      intro j k
      fin_cases j <;> fin_cases k
      · simpa [hE] using he0e0
      · simpa [hE] using he0e1
      · simpa [hE, mul_comm] using he0e1
      · simpa [hE] using he1e1
    have hlaw := stdGaussianPi_map_orthonormal E hON
    set α := arccos (a / nv) with hα
    have hcos : cos α = a / nv := cos_arccos hρ1.1 hρ1.2
    have hsin : sin α = c / nv := by
      rw [hα, sin_arccos]
      have h1 : 1 - (a / nv) ^ 2 = (c / nv) ^ 2 := by
        have hcc : c ^ 2 = nv ^ 2 - a ^ 2 := by rw [hc2, hww]
        have hnv0 : nv ^ 2 ≠ 0 := (pow_pos hnv 2).ne'
        rw [div_pow, div_pow, hcc]
        field_simp
      rw [h1, Real.sqrt_sq (div_nonneg hc.le hnv.le)]
    set P : (ι → ℝ) → (Fin 2 → ℝ) := fun x j => ∑ i, E j i * x i with hP
    have hPm : Measurable P := measurable_pi_iff.2 fun j =>
      Finset.measurable_sum _ fun i _ => (measurable_const_mul _).comp (measurable_pi_apply i)
    set S' : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < cos α * p.1 + sin α * p.2} with hS'
    have hS'm : MeasurableSet S' :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const
          ((measurable_fst.const_mul _).add (measurable_snd.const_mul _)))
    have hev : {x : ι → ℝ | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i}
        = P ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹' S') := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, hS', MeasurableEquiv.finTwoArrow_apply, hP, hE,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hux x, hvx x, hwx x, hcos, hsin]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨pos_of_mul_pos_right h1 hnu.le, ?_⟩
        have : 0 < (a * ∑ i, e0 i * x i + c * ∑ i, e1 i * x i) / nv := div_pos h2 hnv
        convert this using 1
        field_simp
      · rintro ⟨h1, h2⟩
        refine ⟨mul_pos hnu h1, ?_⟩
        have : 0 < nv * (a / nv * ∑ i, e0 i * x i + c / nv * ∑ i, e1 i * x i) := mul_pos hnv h2
        convert this using 1
        field_simp
    have hα0 : 0 ≤ α := arccos_nonneg _
    have hαπ : α ≤ π := arccos_le_pi _
    rw [hev, measureReal_def, ← Measure.map_apply hPm (MeasurableEquiv.finTwoArrow.measurable hS'm),
      hlaw, ← Measure.map_apply MeasurableEquiv.finTwoArrow.measurable hS'm,
      (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq, gaussianReal_prod_wedge hα0 hαπ,
      ENNReal.toReal_ofReal (div_nonneg (by linarith) (by positivity))]

/-- Sheppard's formula in arcsine form:
`P(0 < ∑ u i x i ∧ 0 < ∑ v i x i) = 1/4 + arcsin ρ / (2π)`. -/
theorem stdGaussianPi_real_wedge_arcsin {u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i}
      = 1 / 4 + arcsin ((∑ i, u i * v i) / (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2))) / (2 * π) := by
  rw [stdGaussianPi_real_wedge hu hv, arccos_eq_pi_div_two_sub_arcsin]
  field_simp
  ring

end Wedge

section Three

/-- `x ↦ ∑ i, u i * x i` is measurable. -/
private theorem measurable_sum_mul (u : ι → ℝ) : Measurable (fun x : ι → ℝ => ∑ i, u i * x i) :=
  Finset.measurable_sum _ fun i _ => (measurable_const_mul _).comp (measurable_pi_apply i)

/-- Two open half-spaces through the origin, intersected, as one set. -/
private theorem wedge_set_eq (u v : ι → ℝ) :
    {x : ι → ℝ | 0 < ∑ i, u i * x i} ∩ {x | 0 < ∑ i, v i * x i}
      = {x | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i} := rfl

/-- Three half-spaces through the origin. For nonzero `u v w : ι → ℝ` and independent standard
normal `x`, `P(0 < ∑ u i x i ∧ 0 < ∑ v i x i ∧ 0 < ∑ w i x i) = 1/8 + (arcsin ρ_uv + arcsin ρ_uw +
arcsin ρ_vw) / (4π)`, where `ρ_uv = (∑ u i v i) / (√(∑ u i²) √(∑ v i²))` is the cosine between `u`
and `v`. In three dimensions every pointed polyhedral cone is a union of such pieces. -/
theorem stdGaussianPi_real_three {u v w : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i ∧ 0 < ∑ i, w i * x i}
      = 1 / 8 + (arcsin ((∑ i, u i * v i) / (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2)))
          + arcsin ((∑ i, u i * w i) / (√(∑ i, u i ^ 2) * √(∑ i, w i ^ 2)))
          + arcsin ((∑ i, v i * w i) / (√(∑ i, v i ^ 2) * √(∑ i, w i ^ 2)))) / (4 * π) := by
  set γ := Measure.pi fun _ : ι => gaussianReal 0 1 with hγ
  set A : Set (ι → ℝ) := {x | 0 < ∑ i, u i * x i} with hA
  set B : Set (ι → ℝ) := {x | 0 < ∑ i, v i * x i} with hB
  set C : Set (ι → ℝ) := {x | 0 < ∑ i, w i * x i} with hC
  have hAm : MeasurableSet A := measurableSet_lt measurable_const (measurable_sum_mul u)
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (measurable_sum_mul v)
  have hCm : MeasurableSet C := measurableSet_lt measurable_const (measurable_sum_mul w)
  have hevent : {x : ι → ℝ | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i ∧ 0 < ∑ i, w i * x i}
      = A ∩ B ∩ C := by
    ext x
    simp only [hA, hB, hC, mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [hevent]
  -- the part where all three are negative has the probability of `A ∩ B ∩ C`
  set N : Set (ι → ℝ) := Aᶜ ∩ Bᶜ ∩ Cᶜ with hN
  set N' : Set (ι → ℝ) :=
    {x | ∑ i, u i * x i < 0 ∧ ∑ i, v i * x i < 0 ∧ ∑ i, w i * x i < 0} with hN'
  have hsymm : γ N' = γ (A ∩ B ∩ C) := by
    have hpre : N' = (fun x : ι → ℝ => -x) ⁻¹' (A ∩ B ∩ C) := by
      ext x
      simp only [hN', hA, hB, hC, mem_preimage, mem_inter_iff, mem_ofPred_eq, Pi.neg_apply,
        mul_neg, Finset.sum_neg_distrib, neg_pos, and_assoc]
    rw [hpre, ← Measure.map_apply measurable_neg ((hAm.inter hBm).inter hCm), hγ,
      pi_gaussianReal_map_neg (fun _ => 1)]
  have hnull : γ ({x : ι → ℝ | ∑ i, u i * x i = 0} ∪ {x | ∑ i, v i * x i = 0}
      ∪ {x | ∑ i, w i * x i = 0}) = 0 := by
    refine measure_union_null (measure_union_null ?_ ?_) ?_
    · exact stdGaussianPi_sum_mul_eq hu 0
    · exact stdGaussianPi_sum_mul_eq hv 0
    · exact stdGaussianPi_sum_mul_eq hw 0
  have hNN' : γ N = γ N' := by
    refine le_antisymm ?_ (measure_mono ?_)
    · calc γ N ≤ γ (N' ∪ ({x : ι → ℝ | ∑ i, u i * x i = 0} ∪ {x | ∑ i, v i * x i = 0}
            ∪ {x | ∑ i, w i * x i = 0})) := by
            refine measure_mono fun x hx => ?_
            simp only [hN, hN', hA, hB, hC, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt,
              mem_union] at hx ⊢
            obtain ⟨⟨h1, h2⟩, h3⟩ := hx
            rcases h1.lt_or_eq with h1 | h1
            · rcases h2.lt_or_eq with h2 | h2
              · rcases h3.lt_or_eq with h3 | h3
                · exact Or.inl ⟨h1, h2, h3⟩
                · exact Or.inr (Or.inr h3)
              · exact Or.inr (Or.inl (Or.inr h2))
            · exact Or.inr (Or.inl (Or.inl h1))
        _ ≤ γ N' + γ ({x : ι → ℝ | ∑ i, u i * x i = 0} ∪ {x | ∑ i, v i * x i = 0}
            ∪ {x | ∑ i, w i * x i = 0}) := measure_union_le _ _
        _ = γ N' := by rw [hnull, add_zero]
    · intro x hx
      simp only [hN, hN', hA, hB, hC, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt] at hx ⊢
      exact ⟨⟨hx.1.le, hx.2.1.le⟩, hx.2.2.le⟩
  have hNreal : γ.real N = γ.real (A ∩ B ∩ C) := by
    rw [measureReal_def, measureReal_def, hNN', hsymm]
  -- `N` is the complement of `A ∪ B ∪ C`
  have hcompl : γ.real (A ∪ B ∪ C) + γ.real N = 1 := by
    have hU : MeasurableSet (A ∪ B ∪ C) := (hAm.union hBm).union hCm
    have e : N = (A ∪ B ∪ C)ᶜ := by
      rw [hN, compl_union, compl_union]
    rw [e, measureReal_compl hU, probReal_univ]
    ring
  rw [measureReal_union_three hBm hCm] at hcompl
  have hA2 : γ.real A = 1 / 2 := stdGaussianPi_real_sum_mul_pos hu
  have hB2 : γ.real B = 1 / 2 := stdGaussianPi_real_sum_mul_pos hv
  have hC2 : γ.real C = 1 / 2 := stdGaussianPi_real_sum_mul_pos hw
  have hAB := stdGaussianPi_real_wedge_arcsin hu hv
  have hAC := stdGaussianPi_real_wedge_arcsin hu hw
  have hBC := stdGaussianPi_real_wedge_arcsin hv hw
  rw [← wedge_set_eq] at hAB hAC hBC
  rw [hA2, hB2, hC2, hAB, hAC, hBC, hNreal] at hcompl
  have hπ : 0 < π := Real.pi_pos
  field_simp
  field_simp at hcompl
  linarith

end Three

end MechLib
