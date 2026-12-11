import MechLib.GaussianLinear
import MechLib.Homogeneous
import MechLib.ChiSquare
import MechLib.Boxes
import MechLib.TrigBounds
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

* A cone's probability is its share of the ball: for a measurable cone `C`,
  `P(x ∈ C) = vol (C ∩ B) / vol B` with `B` the unit ball (`stdGaussianPi_cone_eq_volume_div`).
* Splitting by a hyperplane through the origin: `P(S) = P(S ∩ {0 < ⟨w, x⟩}) + P(S ∩ {⟨w, x⟩ < 0})`
  (`stdGaussianPi_split`, `stdGaussianPi_real_split`). A cone cut by any number of half-spaces, of
  which all but three are combinations of those three with coefficients `≥ 0`
  (`MechLib.forall_pos_iff_of_comb`), has the probability of the three
  (`stdGaussianPi_real_forall_pos_of_three`). In three dimensions every polyhedral cone splits by
  planes through the origin into such pieces.
* Two ReLU units (the arc-cosine kernel): with `θ` the angle between `u` and `v`,
  `E[ReLU⟨u, x⟩ ReLU⟨v, x⟩] = ‖u‖ ‖v‖ (sin θ + (π - θ) cos θ) / (2π)`
  (`integral_relu_mul_relu_stdGaussianPi`; in the plane, `integral_relu_mul_relu_prod`): the
  exact covariances of a ReLU layer's units. With `arcsin` in place of `arccos`:
  `⟨u, v⟩ / 4 + (√(‖u‖²‖v‖² - ⟨u, v⟩²) + arcsin ρ ⟨u, v⟩) / (2π)`
  (`integral_relu_mul_relu_stdGaussianPi_arcsin`). One unit: `E[ReLU⟨u, x⟩] = ‖u‖ / √(2π)`
  (`integral_relu_stdGaussianPi`).
* With rational ends, from tests a checker can run (additions, products, comparisons): three
  half-spaces from below, `1/8 + (s₁ + s₂ + s₃) / (4π)` and then a rational in place of `π`,
  when `ArcsinCert` holds for each pair (`le_stdGaussianPi_real_three_rat`; a cone of more rows
  that follow from three, `le_stdGaussianPi_real_forall_pos_of_three_rat`); the mean of one unit
  (`le_integral_relu_stdGaussianPi`, `integral_relu_stdGaussianPi_le`); the kernel between two
  rationals (`integral_relu_mul_relu_stdGaussianPi_mem`). With `div_le_measureReal_pos_of_moments`
  (`MechLib.Moments`), bounds on the first two moments of a margin bound the probability that it is
  positive.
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

section Kernel

/-- On `(-π, π)`, for `0 ≤ α ≤ π`: `cos θ > 0` and `cos (θ - α) > 0` exactly when
`α - π/2 < θ < π/2`. -/
private theorem cos_pos_and_cos_sub_pos_iff {α θ : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ π)
    (hθ : θ ∈ Ioo (-π) π) :
    (0 < cos θ ∧ 0 < cos (θ - α)) ↔ θ ∈ Ioo (α - π / 2) (π / 2) := by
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
    exact ⟨cos_pos_of_mem_Ioo ⟨by linarith, h2⟩, cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩

/-- `∫ θ in (α - π/2, π/2), cos θ cos (θ - α) = (sin α + (π - α) cos α) / 2` for `α ≤ π`. -/
private theorem integral_cos_mul_cos_sub {α : ℝ} (hπ : α ≤ π) :
    ∫ θ in Ioo (α - π / 2) (π / 2), cos θ * cos (θ - α)
      = (sin α + (π - α) * cos α) / 2 := by
  have hle : α - π / 2 ≤ π / 2 := by linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  have hderiv : ∀ θ ∈ uIcc (α - π / 2) (π / 2),
      HasDerivAt (fun θ => θ * cos α / 2 + sin (2 * θ - α) / 4) (cos θ * cos (θ - α)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ : ℝ => θ * cos α / 2) (1 * cos α / 2) θ :=
      ((hasDerivAt_id θ).mul_const (cos α)).div_const 2
    have h2 : HasDerivAt (fun θ : ℝ => sin (2 * θ - α) / 4) (cos (2 * θ - α) * (2 * 1) / 4) θ :=
      ((((hasDerivAt_id θ).const_mul 2).sub_const α).sin).div_const 4
    convert h1.add h2 using 1
    have e1 : cos (2 * θ - α) = cos θ * cos (θ - α) - sin θ * sin (θ - α) := by
      rw [show 2 * θ - α = θ + (θ - α) by ring, cos_add]
    have e2 : cos α = cos θ * cos (θ - α) + sin θ * sin (θ - α) := by
      rw [show α = θ - (θ - α) by ring, cos_sub]
      ring_nf
    rw [e1]
    nth_rewrite 1 [e2]
    ring
  have hcont : Continuous fun θ : ℝ => cos θ * cos (θ - α) :=
    continuous_cos.mul (continuous_cos.comp (continuous_id.sub continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  rw [show 2 * (π / 2) - α = π - α by ring, show 2 * (α - π / 2) - α = α - π by ring,
    sin_pi_sub, sin_sub_pi]
  ring

/-- The radial factor of the second moment in the plane: `∫ r > 0, r³ φ(r) φ(0) = 1/π`. -/
private theorem lintegral_cube_gaussianPDF :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) * (gaussianPDF 0 1 r * gaussianPDF 0 1 0)
      = ENNReal.ofReal (1 / π) := by
  have hs : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) * (gaussianPDF 0 1 r * gaussianPDF 0 1 0)
      = ENNReal.ofReal ((2 * π)⁻¹ * (r ^ 3 * rexp (-(1 / 2) * r ^ 2))) := by
    intro r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    have hz : rexp (-(0 : ℝ) ^ 2 / 2) = 1 := by norm_num
    have e3 : rexp (-r ^ 2 / 2) = rexp (-(1 / 2) * r ^ 2) := by
      congr 1
      ring
    rw [hz, e3]
    have h2 : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by rw [← mul_inv, hs]
    calc r ^ 3 * ((√(2 * π))⁻¹ * rexp (-(1 / 2) * r ^ 2) * ((√(2 * π))⁻¹ * 1))
        = ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) * (r ^ 3 * rexp (-(1 / 2) * r ^ 2)) := by ring
      _ = (2 * π)⁻¹ * (r ^ 3 * rexp (-(1 / 2) * r ^ 2)) := by rw [h2]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint :
      IntegrableOn (fun r : ℝ => (2 * π)⁻¹ * (r ^ 3 * rexp (-(1 / 2) * r ^ 2))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 3) (by norm_num)
    have h' : IntegrableOn (fun r : ℝ => r ^ 3 * rexp (-(1 / 2) * r ^ 2)) (Ioi 0) := by
      refine IntegrableOn.congr_fun h (fun r _ => ?_) measurableSet_Ioi
      simp only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h'.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
      have : (0 : ℝ) ≤ r := le_of_lt hr
      positivity)]
  congr 1
  rw [integral_const_mul]
  have h3 : ∫ r in Ioi (0 : ℝ), r ^ 3 * rexp (-(1 / 2) * r ^ 2) = 2 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := 1 / 2) two_pos
      (by norm_num) (by norm_num)
    have e : ∫ x in Ioi (0 : ℝ), x ^ (3 : ℝ) * rexp (-(1 / 2) * x ^ (2 : ℝ))
        = ∫ r in Ioi (0 : ℝ), r ^ 3 * rexp (-(1 / 2) * r ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_two]
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [← e, h, show (-(3 + 1) / 2 : ℝ) = -2 by norm_num, show ((3 + 1) / 2 : ℝ) = 2 by norm_num,
      hG2, Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  rw [h3]
  field_simp

/-- Two ReLU units in the plane. For independent standard normal `X`, `Y` and `0 ≤ α ≤ π`,
`E[ReLU(X) ReLU(cos α X + sin α Y)] = (sin α + (π - α) cos α) / (2π)`. -/
theorem integral_relu_mul_relu_prod {α : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ π) :
    ∫ p, relu p.1 * relu (cos α * p.1 + sin α * p.2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      = (sin α + (π - α) * cos α) / (2 * π) := by
  set F : ℝ × ℝ → ℝ := fun p => relu p.1 * relu (cos α * p.1 + sin α * p.2) with hF
  have hrelu : Measurable relu := (continuous_id.max continuous_const).measurable
  have hFm : Measurable F := (hrelu.comp measurable_fst).mul
    (hrelu.comp ((measurable_fst.const_mul _).add (measurable_snd.const_mul _)))
  have hF0 : ∀ p, 0 ≤ F p := fun p => mul_nonneg (relu_nonneg _) (relu_nonneg _)
  -- the angular factor
  set I := Ioo (α - π / 2) (π / 2) with hI
  have hIsub : I ⊆ Ioo (-π) π := fun θ hθ =>
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hgI : ∀ θ ∈ I, 0 < cos θ * cos (θ - α) := fun θ hθ => by
    have := (cos_pos_and_cos_sub_pos_iff h0 hπ (hIsub hθ)).2 hθ
    exact mul_pos this.1 this.2
  have hA := integral_cos_mul_cos_sub hπ
  have hA0 : 0 ≤ (sin α + (π - α) * cos α) / 2 := by
    rw [← hA]
    exact setIntegral_nonneg measurableSet_Ioo fun θ hθ => (hgI θ hθ).le
  have hcont : Continuous fun θ : ℝ => cos θ * cos (θ - α) :=
    continuous_cos.mul (continuous_cos.comp (continuous_id.sub continuous_const))
  have hgint : IntegrableOn (fun θ => cos θ * cos (θ - α)) I :=
    (hcont.integrableOn_Icc (a := α - π / 2) (b := π / 2)).mono_set Ioo_subset_Icc_self
  have hang : ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (relu (cos θ) * relu (cos (θ - α)))
      = ENNReal.ofReal ((sin α + (π - α) * cos α) / 2) := by
    have hcongr : ∀ θ ∈ Ioo (-π) π, ENNReal.ofReal (relu (cos θ) * relu (cos (θ - α)))
        = I.indicator (fun θ => ENNReal.ofReal (cos θ * cos (θ - α))) θ := by
      intro θ hθ
      by_cases hθI : θ ∈ I
      · have h := (cos_pos_and_cos_sub_pos_iff h0 hπ hθ).2 hθI
        rw [indicator_of_mem hθI, relu_of_nonneg h.1.le, relu_of_nonneg h.2.le]
      · rw [indicator_of_notMem hθI]
        have h : ¬ (0 < cos θ ∧ 0 < cos (θ - α)) := fun h =>
          hθI ((cos_pos_and_cos_sub_pos_iff h0 hπ hθ).1 h)
        rcases not_and_or.1 h with h | h
        · rw [relu_of_nonpos (not_lt.1 h), zero_mul, ENNReal.ofReal_zero]
        · rw [relu_of_nonpos (not_lt.1 h), mul_zero, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hIsub,
      ← ofReal_integral_eq_lintegral_ofReal hgint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ => (hgI θ hθ).le), hA]
  have hlin : ∫⁻ p, ENNReal.ofReal (F p) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      = ENNReal.ofReal ((sin α + (π - α) * cos α) / (2 * π)) := by
    set dens : ℝ × ℝ → ℝ≥0∞ := fun p => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 with hdens
    have hdm : Measurable dens :=
      ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
        ((measurable_gaussianPDF 0 1).comp measurable_snd)
    rw [gaussianReal_prod_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ hdm hFm.ennreal_ofReal,
      ← lintegral_comp_polarCoord_symm]
    set ρ3 : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ 3) * (gaussianPDF 0 1 r * gaussianPDF 0 1 0)
      with hρ3
    set G : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal (relu (cos θ) * relu (cos (θ - α))) with hG
    have hcongr : ∀ q ∈ polarCoord.target, ENNReal.ofReal q.1 •
        (dens * fun p => ENNReal.ofReal (F p)) (polarCoord.symm q) = ρ3 q.1 * G q.2 := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      simp only [mem_Ioi] at hr
      have hsymm : polarCoord.symm (r, θ) = (r * cos θ, r * sin θ) := rfl
      rw [hsymm, smul_eq_mul, Pi.mul_apply, hdens]
      simp only
      rw [gaussianPDF_polar]
      have hFv : F (r * cos θ, r * sin θ) = r ^ 2 * (relu (cos θ) * relu (cos (θ - α))) := by
        simp only [hF]
        have e : cos α * (r * cos θ) + sin α * (r * sin θ) = r * cos (θ - α) := by
          rw [cos_sub]
          ring
        rw [e, relu_mul_of_nonneg hr.le, relu_mul_of_nonneg hr.le]
        ring
      rw [hFv, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ 2)]
      have e3 : ENNReal.ofReal (r ^ 3) = ENNReal.ofReal r * ENNReal.ofReal (r ^ 2) := by
        rw [← ENNReal.ofReal_mul hr.le]
        ring_nf
      simp only [hρ3, hG, e3]
      ring
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr]
    have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
    have hρ3m : Measurable ρ3 :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 3)).mul
        ((measurable_gaussianPDF 0 1).mul measurable_const)
    have hGm : Measurable G :=
      ENNReal.measurable_ofReal.comp ((hrelu.comp continuous_cos.measurable).mul
        (hrelu.comp (continuous_cos.measurable.comp (measurable_id.sub_const α))))
    rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul hρ3m.aemeasurable hGm.aemeasurable]
    simp only [hρ3, hG]
    rw [lintegral_cube_gaussianPDF, hang, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hX0 : 0 ≤ (sin α + (π - α) * cos α) / (2 * π) := by
    have : (sin α + (π - α) * cos α) / (2 * π) = ((sin α + (π - α) * cos α) / 2) / π := by
      field_simp
    rw [this]
    exact div_nonneg hA0 Real.pi_pos.le
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hFm.aestronglyMeasurable, hlin,
    ENNReal.toReal_ofReal hX0]

/-- Two ReLU units of independent standard normal inputs (the arc-cosine kernel). For nonzero
`u v : ι → ℝ`, with `θ = arccos ρ` the angle between them (`ρ` their cosine),
`E[ReLU(⟨u, x⟩) ReLU(⟨v, x⟩)] = (√(‖u‖² ‖v‖² - ⟨u, v⟩²) + (π - θ) ⟨u, v⟩) / (2π)`,
that is `‖u‖ ‖v‖ (sin θ + (π - θ) cos θ) / (2π)`. With `u = v` it is `‖u‖² / 2`, and for
orthogonal `u`, `v` it is `‖u‖ ‖v‖ / (2π) = E[ReLU⟨u, x⟩] E[ReLU⟨v, x⟩]`. -/
theorem integral_relu_mul_relu_stdGaussianPi {u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∫ x, relu (∑ i, u i * x i) * relu (∑ i, v i * x i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = (√((∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2)
          + (π - arccos ((∑ i, u i * v i) / (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2))))
            * ∑ i, u i * v i) / (2 * π) := by
  classical
  have hrelu : Measurable relu := (continuous_id.max continuous_const).measurable
  have hsm : ∀ e : ι → ℝ, Measurable (fun x : ι → ℝ => ∑ i, e i * x i) := fun e =>
    Finset.measurable_sum _ fun i _ => (measurable_const_mul _).comp (measurable_pi_apply i)
  set su := ∑ i, u i ^ 2 with hsudef
  set sv := ∑ i, v i ^ 2 with hsvdef
  set nu := √su with hnudef
  set nv := √sv with hnvdef
  have hsu : 0 < su :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (sum_sq_ne_zero_of_ne_zero hu).symm
  have hsv : 0 < sv :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (sum_sq_ne_zero_of_ne_zero hv).symm
  have hnu : 0 < nu := Real.sqrt_pos.2 hsu
  have hnv : 0 < nv := Real.sqrt_pos.2 hsv
  have hnu2 : nu ^ 2 = su := Real.sq_sqrt hsu.le
  have hnv2 : nv ^ 2 = sv := Real.sq_sqrt hsv.le
  set d := ∑ i, u i * v i with hd
  set e0 : ι → ℝ := fun i => u i / nu with he0
  set a := d / nu with ha
  set w : ι → ℝ := fun i => v i - a * e0 i with hw
  have he0e0 : ∑ i, e0 i * e0 i = 1 := by
    have h : ∑ i, e0 i * e0 i = su / nu ^ 2 := by
      rw [hsudef, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by simp only [he0]; ring
    rw [h, hnu2]
    exact div_self hsu.ne'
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
  have hda : d = nu * a := by
    rw [ha]
    field_simp
  have hroot : su * sv - d ^ 2 = nu ^ 2 * ∑ i, w i ^ 2 := by
    rw [hww, hda, ← hnu2, ← hnv2]
    ring
  rw [hρ, hroot]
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
    have hw2 : ∑ i, w i ^ 2 = 0 := by simp [hwi]
    have hnva : nv ^ 2 = a ^ 2 := by linarith [hww]
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0] at hnva
      have : nv ^ 2 = 0 := by simpa using hnva
      exact hnv.ne' (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
    rw [hw2, mul_zero, Real.sqrt_zero, zero_add]
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · -- opposite directions: one unit is off whenever the other is on
      have hnv' : nv = -a := (sq_eq_sq₀ hnv.le (by linarith)).1 (by rw [hnva]; ring)
      have hzero : ∀ x : ι → ℝ, relu (∑ i, u i * x i) * relu (∑ i, v i * x i) = 0 := by
        intro x
        rw [hux x, hvx' x]
        rcases le_or_gt (∑ i, e0 i * x i) 0 with h | h
        · rw [relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hnu.le h), zero_mul]
        · rw [relu_of_nonpos (x := a * ∑ i, e0 i * x i) (by nlinarith), mul_zero]
      simp_rw [hzero, integral_zero]
      rw [hnv', div_neg, div_self ha0, arccos_neg_one, sub_self, zero_mul, zero_div]
    · -- the same direction: `ReLU(nu X) ReLU(a X) = nu a ReLU(X)²`
      have hnv' : nv = a := (sq_eq_sq₀ hnv.le hpos.le).1 hnva
      have hint : ∀ x : ι → ℝ, relu (∑ i, u i * x i) * relu (∑ i, v i * x i)
          = nu * a * relu (∑ i, e0 i * x i) ^ 2 := by
        intro x
        rw [hux x, hvx' x, relu_mul_of_nonneg hnu.le, relu_mul_of_nonneg hpos.le]
        ring
      simp_rw [hint]
      rw [integral_const_mul]
      have hlaw : (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x => ∑ i, e0 i * x i)
          = gaussianReal 0 1 := by
        rw [stdGaussianPi_map_sum_mul e0]
        congr 1
        ext
        simp only [NNReal.coe_mk, NNReal.coe_one]
        rw [← he0e0]
        exact Finset.sum_congr rfl fun i _ => sq _
      have hE : ∫ x, relu (∑ i, e0 i * x i) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
          = 1 / 2 := by
        rw [← integral_map (φ := fun x : ι → ℝ => ∑ i, e0 i * x i) (f := fun y => relu y ^ 2)
          (hsm e0).aemeasurable ((hrelu.pow_const 2).aestronglyMeasurable), hlaw,
          integral_relu_sq_gaussianReal 0 one_ne_zero]
        simp [normalCdf_zero]
      rw [hE, hnv', div_self ha0, arccos_one, sub_zero, hda]
      field_simp
  · -- `v` has a part `w ≠ 0` orthogonal to `u`
    have hsw : 0 < ∑ i, w i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _)
        (sum_sq_ne_zero_of_ne_zero hw0).symm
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
    have hPm : Measurable P := measurable_pi_iff.2 fun j => hsm (E j)
    set H : ℝ × ℝ → ℝ := fun p => relu p.1 * relu (cos α * p.1 + sin α * p.2) with hH
    have hHm : Measurable H := (hrelu.comp measurable_fst).mul
      (hrelu.comp ((measurable_fst.const_mul _).add (measurable_snd.const_mul _)))
    have hfact : ∀ x : ι → ℝ, relu (∑ i, u i * x i) * relu (∑ i, v i * x i)
        = nu * nv * H (MeasurableEquiv.finTwoArrow (P x)) := by
      intro x
      simp only [hH, MeasurableEquiv.finTwoArrow_apply, hP, hE, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [hux x, hvx x, hwx x, hcos, hsin]
      have e : a * ∑ i, e0 i * x i + c * ∑ i, e1 i * x i
          = nv * (a / nv * ∑ i, e0 i * x i + c / nv * ∑ i, e1 i * x i) := by
        field_simp
      rw [e, relu_mul_of_nonneg hnu.le, relu_mul_of_nonneg hnv.le]
      ring
    simp_rw [hfact]
    rw [integral_const_mul]
    have hmap : ∫ x, H (MeasurableEquiv.finTwoArrow (P x))
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
        = ∫ p, H p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [← integral_map (φ := P) (f := fun q => H (MeasurableEquiv.finTwoArrow q))
        hPm.aemeasurable (hHm.comp MeasurableEquiv.finTwoArrow.measurable).aestronglyMeasurable,
        hlaw]
      exact (measurePreserving_finTwoArrow (gaussianReal 0 1)).integral_comp'
        (f := MeasurableEquiv.finTwoArrow) H
    rw [hmap, integral_relu_mul_relu_prod (arccos_nonneg _) (arccos_le_pi _), hsin, hcos]
    have hsq : √(nu ^ 2 * ∑ i, w i ^ 2) = nu * c := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnu.le]
    rw [hsq, hda]
    field_simp
    rw [hα]

end Kernel

section Split

/-- Splitting by a hyperplane through the origin. For `w ≠ 0` and any set `S`, the parts of `S` on
the two sides of `⟨w, x⟩ = 0` add up to `S`: the hyperplane itself has probability zero. -/
theorem stdGaussianPi_split {w : ι → ℝ} (hw : w ≠ 0) (S : Set (ι → ℝ)) :
    (Measure.pi fun _ : ι => gaussianReal 0 1) S
      = (Measure.pi fun _ : ι => gaussianReal 0 1) (S ∩ {x | 0 < ∑ i, w i * x i})
        + (Measure.pi fun _ : ι => gaussianReal 0 1) (S ∩ {x | ∑ i, w i * x i < 0}) := by
  set γ := Measure.pi fun _ : ι => gaussianReal 0 1 with hγ
  have hm : Measurable (fun x : ι → ℝ => ∑ i, w i * x i) :=
    Finset.measurable_sum _ fun i _ => (measurable_const_mul _).comp (measurable_pi_apply i)
  have hpos : MeasurableSet {x : ι → ℝ | 0 < ∑ i, w i * x i} := measurableSet_lt measurable_const hm
  rw [← measure_inter_add_sdiff S hpos]
  congr 1
  refine le_antisymm ?_ (measure_mono ?_)
  · calc γ (S \ {x | 0 < ∑ i, w i * x i})
        ≤ γ ((S ∩ {x | ∑ i, w i * x i < 0}) ∪ {x | ∑ i, w i * x i = 0}) := by
          refine measure_mono fun x hx => ?_
          obtain ⟨hxS, hxn⟩ := hx
          simp only [mem_ofPred_eq, not_lt] at hxn
          rcases hxn.lt_or_eq with h | h
          · exact Or.inl ⟨hxS, h⟩
          · exact Or.inr h
      _ ≤ γ (S ∩ {x | ∑ i, w i * x i < 0}) + γ {x | ∑ i, w i * x i = 0} := measure_union_le _ _
      _ = γ (S ∩ {x | ∑ i, w i * x i < 0}) := by rw [stdGaussianPi_sum_mul_eq hw 0, add_zero]
  · rintro x ⟨hxS, hx⟩
    refine ⟨hxS, fun h => ?_⟩
    simp only [mem_ofPred_eq] at hx h
    linarith

/-- `stdGaussianPi_split` for probabilities as real numbers. -/
theorem stdGaussianPi_real_split {w : ι → ℝ} (hw : w ≠ 0) (S : Set (ι → ℝ)) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real S
      = (Measure.pi fun _ : ι => gaussianReal 0 1).real (S ∩ {x | 0 < ∑ i, w i * x i})
        + (Measure.pi fun _ : ι => gaussianReal 0 1).real (S ∩ {x | ∑ i, w i * x i < 0}) := by
  simp only [measureReal_def]
  rw [stdGaussianPi_split hw S, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- A cone cut by any number of half-spaces through the origin, of which three are enough. If the
constraints `0 < ⟨A j, x⟩` (`j ∈ t`) include those of `a`, `b`, `c` (nonzero), and every other one
is a combination of these three with coefficients `≥ 0`, not all `0`
(`MechLib.forall_pos_iff_of_comb`), the cone has the probability of three half-spaces
(`stdGaussianPi_real_three`). In three dimensions, splitting a cone by planes through the origin
(`stdGaussianPi_split`) leaves pieces of this kind. -/
theorem stdGaussianPi_real_forall_pos_of_three {κ : Type*} [DecidableEq κ] {A : κ → ι → ℝ}
    {t : Finset κ} {a b c : κ} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) (hA : A a ≠ 0)
    (hB : A b ≠ 0) (hC : A c ≠ 0) (Y : κ → κ → ℝ)
    (hY : ∀ k ∈ t, k ∉ ({a, b, c} : Finset κ) → (∀ j ∈ ({a, b, c} : Finset κ), 0 ≤ Y k j) ∧
      (∃ j ∈ ({a, b, c} : Finset κ), 0 < Y k j) ∧
      ∀ i, ∑ j ∈ ({a, b, c} : Finset κ), Y k j * A j i = A k i) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | ∀ j ∈ t, 0 < ∑ i, A j i * x i}
      = 1 / 8 + (arcsin ((∑ i, A a i * A b i) / (√(∑ i, A a i ^ 2) * √(∑ i, A b i ^ 2)))
          + arcsin ((∑ i, A a i * A c i) / (√(∑ i, A a i ^ 2) * √(∑ i, A c i ^ 2)))
          + arcsin ((∑ i, A b i * A c i) / (√(∑ i, A b i ^ 2) * √(∑ i, A c i ^ 2)))) / (4 * π) := by
  have hsub : ({a, b, c} : Finset κ) ⊆ t := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
  have hset : {x : ι → ℝ | ∀ j ∈ t, 0 < ∑ i, A j i * x i}
      = {x | 0 < ∑ i, A a i * x i ∧ 0 < ∑ i, A b i * x i ∧ 0 < ∑ i, A c i * x i} := by
    ext x
    simp only [mem_ofPred_eq]
    rw [forall_pos_iff_of_comb (s := Finset.univ) hsub Y
      (fun k hk hk' => ⟨(hY k hk hk').1, (hY k hk hk').2.1, fun i _ => (hY k hk hk').2.2 i⟩)]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  rw [hset, stdGaussianPi_real_three hA hB hC]

end Split

section ConeShare

open scoped Pointwise

/-- The standard normal density in the layer form `∫ t > ‖x‖², c/2 e^(-t/2) dt`, with
`c = (2π)^(-n/2)`. -/
private theorem prod_gaussianPDF_eq_lintegral (x : ι → ℝ) :
    ∏ i, gaussianPDF 0 1 (x i)
      = ∫⁻ t in Ioi (0 : ℝ), {s : ℝ | ∑ i, x i ^ 2 < s}.indicator
          (fun t => ENNReal.ofReal ((√(2 * π))⁻¹ ^ Fintype.card ι / 2
            * rexp (-(1 / 2) * t))) t := by
  set q := ∑ i, x i ^ 2 with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg _
  set c := (√(2 * π))⁻¹ ^ Fintype.card ι with hc
  have hc0 : 0 ≤ c := by positivity
  -- the left side
  have hleft : ∏ i, gaussianPDF 0 1 (x i) = ENNReal.ofReal (c * rexp (-(1 / 2) * q)) := by
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _]
    congr 1
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, hq,
      Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the right side
  have hset : {s : ℝ | q < s} = Ioi q := rfl
  rw [hleft, hset, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hq0)]
  have hint : IntegrableOn (fun t => c / 2 * rexp (-(1 / 2) * t)) (Ioi q) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2) : ℝ) < 0) q).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by positivity),
    integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-(1 / 2) : ℝ) < 0) q]
  congr 1
  ring

/-- Scaling a cone's part of a ball: `vol (C ∩ {‖x‖² < t}) = t^(n/2) vol (C ∩ {‖x‖² < 1})`. -/
private theorem volume_cone_inter_lt {C : Set (ι → ℝ)} (hcone : IsPosCone C) {t : ℝ} (ht : 0 < t) :
    volume (C ∩ {x | ∑ i, x i ^ 2 < t})
      = ENNReal.ofReal (√t ^ Fintype.card ι) * volume (C ∩ {x | ∑ i, x i ^ 2 < 1}) := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hst : √t ^ 2 = t := Real.sq_sqrt ht.le
  have hset : C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 < t} = √t • (C ∩ {x | ∑ i, x i ^ 2 < 1}) := by
    ext x
    constructor
    · rintro ⟨hxC, hxt⟩
      refine Set.mem_smul_set.2 ⟨(√t)⁻¹ • x, ⟨hcone _ (inv_pos.2 hs) x hxC, ?_⟩, ?_⟩
      · simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hxt ⊢
        have e : ∑ i, ((√t)⁻¹ * x i) ^ 2 = (∑ i, x i ^ 2) / t := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, inv_pow, hst]
          field_simp
        rw [e, div_lt_one ht]
        exact hxt
      · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    · rintro ⟨y, ⟨hyC, hy1⟩, rfl⟩
      refine ⟨hcone _ hs y hyC, ?_⟩
      simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hy1 ⊢
      have e : ∑ i, (√t * y i) ^ 2 = t * ∑ i, y i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, hst]
      rw [e]
      nlinarith
  rw [hset, Measure.addHaar_smul, Module.finrank_fintype_fun_eq_card, abs_of_pos (pow_pos hs _)]

/-- A cone's probability is its share of the ball. For a measurable cone `C` (`c • x ∈ C` whenever
`x ∈ C` and `c > 0`), independent standard normal coordinates fall in `C` with probability
`vol (C ∩ B) / vol B`, `B = {x | ∑ i, x i ^ 2 < 1}` the unit ball: the share of the directions
that `C` takes, its solid angle over the whole sphere's. -/
theorem stdGaussianPi_cone_eq_volume_div {C : Set (ι → ℝ)} (hC : MeasurableSet C)
    (hcone : IsPosCone C) :
    (Measure.pi fun _ : ι => gaussianReal 0 1) C
      = volume (C ∩ {x | ∑ i, x i ^ 2 < 1}) / volume {x : ι → ℝ | ∑ i, x i ^ 2 < 1} := by
  set k : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal ((√(2 * π))⁻¹ ^ Fintype.card ι / 2 * rexp (-(1 / 2) * t)) with hk
  have hkm : Measurable k := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hqm : Measurable (fun x : ι → ℝ => ∑ i, x i ^ 2) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2
  have hB : ∀ t : ℝ, MeasurableSet {x : ι → ℝ | ∑ i, x i ^ 2 < t} := fun t =>
    measurableSet_lt hqm measurable_const
  set K := ∫⁻ t in Ioi (0 : ℝ), k t * ENNReal.ofReal (√t ^ Fintype.card ι) with hK
  -- every measurable cone: `γ C = K * vol (C ∩ B)`
  have key : ∀ C : Set (ι → ℝ), MeasurableSet C → IsPosCone C →
      (Measure.pi fun _ : ι => gaussianReal 0 1) C = K * volume (C ∩ {x | ∑ i, x i ^ 2 < 1}) := by
    intro C hC hcone
    rw [stdGaussianPi_eq_withDensity, withDensity_apply _ hC]
    simp_rw [prod_gaussianPDF_eq_lintegral]
    have hf : AEMeasurable (Function.uncurry fun (x : ι → ℝ) (t : ℝ) =>
        {s : ℝ | ∑ i, x i ^ 2 < s}.indicator k t)
        ((volume.restrict C).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have e : (Function.uncurry fun (x : ι → ℝ) (t : ℝ) =>
            {s : ℝ | ∑ i, x i ^ 2 < s}.indicator k t)
          = {p : (ι → ℝ) × ℝ | ∑ i, p.1 i ^ 2 < p.2}.indicator (fun p => k p.2) := by
        funext p
        by_cases h : ∑ i, p.1 i ^ 2 < p.2
        · simp [Function.uncurry, indicator, h]
        · simp [Function.uncurry, indicator, h]
      rw [e]
      exact ((hkm.comp measurable_snd).indicator
        (measurableSet_lt (hqm.comp measurable_fst) measurable_snd)).aemeasurable
    rw [lintegral_lintegral_swap hf]
    have hin : ∀ t : ℝ, ∫⁻ x in C, {s : ℝ | ∑ i, x i ^ 2 < s}.indicator k t
        = k t * volume (C ∩ {x | ∑ i, x i ^ 2 < t}) := by
      intro t
      have e : (fun x : ι → ℝ => {s : ℝ | ∑ i, x i ^ 2 < s}.indicator k t)
          = {x : ι → ℝ | ∑ i, x i ^ 2 < t}.indicator (fun _ => k t) := by
        funext x
        by_cases h : ∑ i, x i ^ 2 < t
        · simp [indicator, h]
        · simp [indicator, h]
      rw [e, lintegral_indicator_const (hB t), Measure.restrict_apply (hB t), inter_comm]
    simp_rw [hin]
    rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [volume_cone_inter_lt hcone (mem_Ioi.1 ht), ← mul_assoc]]
    have hfm : Measurable fun t : ℝ => k t * ENNReal.ofReal (√t ^ Fintype.card ι) :=
      hkm.mul (ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.pow_const _))
    rw [lintegral_mul_const _ hfm]
  have h1 := key univ MeasurableSet.univ (fun _ _ _ _ => mem_univ _)
  rw [measure_univ, univ_inter] at h1
  have hKinv : K = (volume {x : ι → ℝ | ∑ i, x i ^ 2 < 1})⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left h1.symm
  rw [key C hC hcone, hKinv, div_eq_mul_inv, mul_comm]

end ConeShare

/-! ## Certified lower bounds, and the kernel between rational ends

What a checker can test with additions, products and comparisons, turned into probabilities and
moments: three half-spaces from below by `ArcsinCert` (`le_stdGaussianPi_real_three_rat`, and with
more rows that follow from three, `le_stdGaussianPi_real_forall_pos_of_three_rat`), the mean of a
ReLU of a linear form (`integral_relu_stdGaussianPi`, with rational ends) and the arc-cosine kernel
between rational ends (`integral_relu_mul_relu_stdGaussianPi_mem`). -/

section Certified

/-- The probability of three half-spaces through the origin under normal inputs, bounded below by
    certificates: angles `s₁, s₂, s₃` below the three `arcsin`s of `stdGaussianPi_real_three`, each
    shown by `ArcsinCert`, which a checker tests with additions, products and comparisons. -/
theorem le_stdGaussianPi_real_three {u v w : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    {s₁ s₂ s₃ : ℝ}
    (h₁ : ArcsinCert (∑ i, u i * v i) (∑ i, u i ^ 2) (∑ i, v i ^ 2) s₁)
    (h₂ : ArcsinCert (∑ i, u i * w i) (∑ i, u i ^ 2) (∑ i, w i ^ 2) s₂)
    (h₃ : ArcsinCert (∑ i, v i * w i) (∑ i, v i ^ 2) (∑ i, w i ^ 2) s₃) :
    1 / 8 + (s₁ + s₂ + s₃) / (4 * π) ≤ (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i ∧ 0 < ∑ i, w i * x i} := by
  rw [stdGaussianPi_real_three hu hv hw]
  have e₁ := le_arcsin_corr_of_cert hu hv h₁
  have e₂ := le_arcsin_corr_of_cert hu hw h₂
  have e₃ := le_arcsin_corr_of_cert hv hw h₃
  have hπ : 0 < 4 * π := by positivity
  gcongr

/-- `le_stdGaussianPi_real_three` with a rational left side: `π` replaced by a rational bound. -/
theorem le_stdGaussianPi_real_three_rat {u v w : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    {s₁ s₂ s₃ : ℝ}
    (h₁ : ArcsinCert (∑ i, u i * v i) (∑ i, u i ^ 2) (∑ i, v i ^ 2) s₁)
    (h₂ : ArcsinCert (∑ i, u i * w i) (∑ i, u i ^ 2) (∑ i, w i ^ 2) s₂)
    (h₃ : ArcsinCert (∑ i, v i * w i) (∑ i, v i ^ 2) (∑ i, w i ^ 2) s₃) :
    1 / 8 + (s₁ + s₂ + s₃) /
        (4 * (if 0 ≤ s₁ + s₂ + s₃ then (3.141593 : ℝ) else 3.141592)) ≤
      (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i ∧ 0 < ∑ i, w i * x i} :=
  le_trans (by linarith [div_four_pi_ge (s₁ + s₂ + s₃)])
    (le_stdGaussianPi_real_three hu hv hw h₁ h₂ h₃)

/-- `le_stdGaussianPi_real_three_rat` for a cone of more half-spaces whose other rows follow from
    three (`stdGaussianPi_real_forall_pos_of_three`): its probability, bounded below by a
    rational. -/
theorem le_stdGaussianPi_real_forall_pos_of_three_rat {κ : Type*} [DecidableEq κ] {A : κ → ι → ℝ}
    {t : Finset κ} {a b c : κ} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) (hA : A a ≠ 0) (hB : A b ≠ 0)
    (hC : A c ≠ 0) (Y : κ → κ → ℝ)
    (hY : ∀ k ∈ t, k ∉ ({a, b, c} : Finset κ) → (∀ j ∈ ({a, b, c} : Finset κ), 0 ≤ Y k j) ∧
      (∃ j ∈ ({a, b, c} : Finset κ), 0 < Y k j) ∧
        ∀ i, ∑ j ∈ ({a, b, c} : Finset κ), Y k j * A j i = A k i)
    {s₁ s₂ s₃ : ℝ}
    (h₁ : ArcsinCert (∑ i, A a i * A b i) (∑ i, A a i ^ 2) (∑ i, A b i ^ 2) s₁)
    (h₂ : ArcsinCert (∑ i, A a i * A c i) (∑ i, A a i ^ 2) (∑ i, A c i ^ 2) s₂)
    (h₃ : ArcsinCert (∑ i, A b i * A c i) (∑ i, A b i ^ 2) (∑ i, A c i ^ 2) s₃) :
    1 / 8 + (s₁ + s₂ + s₃) /
        (4 * (if 0 ≤ s₁ + s₂ + s₃ then (3.141593 : ℝ) else 3.141592)) ≤
      (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | ∀ j ∈ t, 0 < ∑ i, A j i * x i} := by
  rw [stdGaussianPi_real_forall_pos_of_three ha hb hc hA hB hC Y hY]
  have e₁ := le_arcsin_corr_of_cert hA hB h₁
  have e₂ := le_arcsin_corr_of_cert hA hC h₂
  have e₃ := le_arcsin_corr_of_cert hB hC h₃
  have hπ : 0 < 4 * π := by positivity
  have := div_four_pi_ge (s₁ + s₂ + s₃)
  have : (s₁ + s₂ + s₃) / (4 * π) ≤ (arcsin ((∑ i, A a i * A b i) / (√(∑ i, A a i ^ 2) *
      √(∑ i, A b i ^ 2))) + arcsin ((∑ i, A a i * A c i) / (√(∑ i, A a i ^ 2) *
      √(∑ i, A c i ^ 2))) + arcsin ((∑ i, A b i * A c i) / (√(∑ i, A b i ^ 2) *
      √(∑ i, A c i ^ 2)))) / (4 * π) := by
    gcongr
  linarith

/-- The mean of a ReLU of a linear form of normal inputs: `E[ReLU⟨u, x⟩] = ‖u‖ / √(2π)`. -/
theorem integral_relu_stdGaussianPi {u : ι → ℝ} (hu : u ≠ 0) :
    ∫ x, relu (∑ i, u i * x i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = √(∑ i, u i ^ 2) / √(2 * π) := by
  have hrelu : Measurable relu := (continuous_id.max continuous_const).measurable
  have hsm : Measurable (fun x : ι → ℝ => ∑ i, u i * x i) :=
    Finset.measurable_sum _ fun i _ => (measurable_const_mul _).comp (measurable_pi_apply i)
  have hv : NNReal.mk (∑ i, u i ^ 2) (Finset.sum_nonneg fun i _ => sq_nonneg (u i)) ≠ 0 := by
    intro h
    exact sum_sq_ne_zero_of_ne_zero hu (congrArg (fun r : ℝ≥0 => (r : ℝ)) h)
  rw [← integral_map hsm.aemeasurable hrelu.aestronglyMeasurable, stdGaussianPi_map_sum_mul,
    integral_relu_gaussianReal 0 hv]
  simp [normalPdf_zero, div_eq_mul_inv, mul_comm]

/-- `integral_relu_stdGaussianPi` with rational ends: `r ≤ ‖u‖` gives `r / 2.5067` below it. -/
theorem le_integral_relu_stdGaussianPi {u : ι → ℝ} (hu : u ≠ 0) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ^ 2 ≤ ∑ i, u i ^ 2) :
    r / 2.5067 ≤ ∫ x, relu (∑ i, u i * x i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  rw [integral_relu_stdGaussianPi hu]
  have hs : r ≤ √(∑ i, u i ^ 2) := Real.le_sqrt_of_sq_le hr
  have h2 := sqrt_two_pi_bounds
  have hpos : 0 < √(2 * π) := by positivity
  calc r / 2.5067 ≤ r / √(2 * π) := div_le_div_of_nonneg_left hr0 hpos h2.2.le
    _ ≤ √(∑ i, u i ^ 2) / √(2 * π) := by gcongr

/-- `integral_relu_stdGaussianPi` with rational ends: `‖u‖ ≤ R` gives `R / 2.5066` above it. -/
theorem integral_relu_stdGaussianPi_le {u : ι → ℝ} (hu : u ≠ 0) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∑ i, u i ^ 2 ≤ R ^ 2) :
    ∫ x, relu (∑ i, u i * x i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ R / 2.5066 := by
  rw [integral_relu_stdGaussianPi hu]
  have hs : √(∑ i, u i ^ 2) ≤ R := Real.sqrt_le_iff.mpr ⟨hR0, hR⟩
  have h2 := sqrt_two_pi_bounds
  calc √(∑ i, u i ^ 2) / √(2 * π) ≤ R / √(2 * π) := by gcongr
    _ ≤ R / 2.5066 := div_le_div_of_nonneg_left hR0 (by norm_num) h2.1.le

/-- The arc-cosine kernel with `arcsin` in place of `arccos`:
    `E[ReLU⟨u,x⟩ ReLU⟨v,x⟩] = ⟨u,v⟩ / 4 + (√(‖u‖²‖v‖² - ⟨u,v⟩²) + arcsin ρ ⟨u,v⟩) / (2π)`. -/
theorem integral_relu_mul_relu_stdGaussianPi_arcsin {u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∫ x, relu (∑ i, u i * x i) * relu (∑ i, v i * x i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = (∑ i, u i * v i) / 4 + (√((∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2)
          + arcsin ((∑ i, u i * v i) / (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2)))
            * ∑ i, u i * v i) / (2 * π) := by
  rw [integral_relu_mul_relu_stdGaussianPi hu hv, Real.arccos_eq_pi_div_two_sub_arcsin]
  have : (2 : ℝ) * π ≠ 0 := by positivity
  field_simp
  ring

/-- The arc-cosine kernel between rational ends, from certificates in additions, products and
    comparisons: `sLo ≤ √(‖u‖²‖v‖² - ⟨u,v⟩²) ≤ sHi` by squares, and `φLo ≤ arcsin ρ ≤ φHi` by
    `ArcsinCert` (the upper end as a certificate for `-ρ`). `π` is replaced by rational bounds. -/
theorem integral_relu_mul_relu_stdGaussianPi_mem {u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    {sLo sHi φLo φHi : ℝ} (hsLo0 : 0 ≤ sLo)
    (hsLo : sLo ^ 2 ≤ (∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2)
    (hsHi0 : 0 ≤ sHi) (hsHi : (∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2 ≤ sHi ^ 2)
    (hφLo : ArcsinCert (∑ i, u i * v i) (∑ i, u i ^ 2) (∑ i, v i ^ 2) φLo)
    (hφHi : ArcsinCert (-∑ i, u i * v i) (∑ i, u i ^ 2) (∑ i, v i ^ 2) (-φHi)) :
    (∑ i, u i * v i) / 4 + max (sLo + (if 0 ≤ ∑ i, u i * v i then φLo * ∑ i, u i * v i
        else φHi * ∑ i, u i * v i)) 0 / (2 * 3.141593)
      ≤ ∫ x, relu (∑ i, u i * x i) * relu (∑ i, v i * x i)
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∧
    ∫ x, relu (∑ i, u i * x i) * relu (∑ i, v i * x i)
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ (∑ i, u i * v i) / 4 + (sHi + (if 0 ≤ ∑ i, u i * v i then φHi * ∑ i, u i * v i
        else φLo * ∑ i, u i * v i)) / (2 * 3.141592) := by
  rw [integral_relu_mul_relu_stdGaussianPi_arcsin hu hv]
  set d := ∑ i, u i * v i with hd
  set p := ∑ i, u i ^ 2 with hp
  set q := ∑ i, v i ^ 2 with hq
  set S := √(p * q - d ^ 2) with hS
  set φ := arcsin (d / (√p * √q)) with hφ
  have pos : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i ^ 2 := by
    intro w hw
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    have hle : w j ^ 2 ≤ ∑ i, w i ^ 2 :=
      Finset.single_le_sum (f := fun i => w i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have : 0 < w j ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))
    linarith
  have hp0 := pos u hu
  have hq0 := pos v hv
  have hcs : d ^ 2 ≤ p * q := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have e1 : φLo ≤ φ := le_arcsin_of_cert hp0 hq0 hcs hφLo
  have e2 : φ ≤ φHi := by
    have := le_arcsin_of_cert hp0 hq0 (by rw [neg_sq]; exact hcs) hφHi
    rw [neg_div, Real.arcsin_neg] at this
    linarith
  have hSlo : sLo ≤ S := Real.le_sqrt_of_sq_le hsLo
  have hShi : S ≤ sHi := Real.sqrt_le_iff.mpr ⟨hsHi0, hsHi⟩
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hden : 0 < √p * √q := mul_pos (Real.sqrt_pos.mpr hp0) (Real.sqrt_pos.mpr hq0)
  have hφd : 0 ≤ φ * d := by
    rcases le_or_gt 0 d with h0 | h0
    · exact mul_nonneg (Real.arcsin_nonneg.mpr (div_nonneg h0 hden.le)) h0
    · exact mul_nonneg_of_nonpos_of_nonpos
        (Real.arcsin_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg h0.le hden.le)) h0.le
  have hN0 : 0 ≤ S + φ * d := by linarith
  have hlo : sLo + (if 0 ≤ d then φLo * d else φHi * d) ≤ S + φ * d := by
    split_ifs with h0
    · nlinarith
    · push Not at h0
      nlinarith
  have hhi : S + φ * d ≤ sHi + (if 0 ≤ d then φHi * d else φLo * d) := by
    split_ifs with h0
    · nlinarith
    · push Not at h0
      nlinarith
  have hπ1 := Real.pi_gt_d6
  have hπ2 := Real.pi_lt_d6
  have h2π : 0 < 2 * π := by positivity
  constructor
  · have hm : max (sLo + (if 0 ≤ d then φLo * d else φHi * d)) 0 ≤ S + φ * d :=
      max_le hlo hN0
    have hm0 : 0 ≤ max (sLo + (if 0 ≤ d then φLo * d else φHi * d)) 0 := le_max_right _ _
    have : max (sLo + (if 0 ≤ d then φLo * d else φHi * d)) 0 / (2 * 3.141593)
        ≤ (S + φ * d) / (2 * π) := by
      calc _ ≤ max (sLo + (if 0 ≤ d then φLo * d else φHi * d)) 0 / (2 * π) :=
            div_le_div_of_nonneg_left hm0 h2π (by linarith)
        _ ≤ (S + φ * d) / (2 * π) := by gcongr
    linarith
  · have hhi0 : 0 ≤ sHi + (if 0 ≤ d then φHi * d else φLo * d) := le_trans hN0 hhi
    have : (S + φ * d) / (2 * π)
        ≤ (sHi + (if 0 ≤ d then φHi * d else φLo * d)) / (2 * 3.141592) := by
      calc (S + φ * d) / (2 * π) ≤ (sHi + (if 0 ≤ d then φHi * d else φLo * d)) / (2 * π) := by
            gcongr
        _ ≤ _ := div_le_div_of_nonneg_left hhi0 (by norm_num) (by linarith)
    linarith

end Certified

end MechLib
