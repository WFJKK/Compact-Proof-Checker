import MechLib.ChiSquare
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

/-!
# The radius of a normal vector is independent of every cone

A cone is a set `C` with `c • x ∈ C` for every `x ∈ C` and every `c > 0`. A network with ReLU
and no biases is positively homogeneous, so the regions where it acts one way are cones, and its
outputs, errors and margins grow in proportion to the length of the input. For `x` standard
normal on `ι → ℝ`, with `‖x‖² = ∑ i, x i ^ 2`:

* `∫_C g(‖x‖²) = P(C) · E[g(‖x‖²)]` for every `g ≥ 0` (`setLIntegral_cone_comp_sum_sq`): the squared
  radius is independent of the event `x ∈ C`.
* `P(x ∈ C, ‖x‖² ≤ t) = P(C) · P(‖x‖² ≤ t)` (`measure_cone_inter_sum_sq_le`).
* `E[‖x‖² ; C] = n · P(C)` with `n` coordinates (`setLIntegral_cone_sum_sq`): a squared error at
  most `K² ‖x‖²` on a cone `C` costs at most `K² n P(C)` in the mean, and a margin at least
  `m ‖x‖` on `C` bounds the expected loss there through `E[g(‖x‖²)]` alone.

The proof compares volumes: the part of `C` with `‖x‖² ≤ t` is `√t` times the part with
`‖x‖² ≤ 1` (`cone_inter_sum_sq_le_eq_smul`), so it has `(√t)ⁿ` times that volume, the same
proportion as for the whole ball; and the normal density depends on `‖x‖²` alone
(`prod_gaussianPDF_eq`).
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise

variable {ι : Type*} [Fintype ι]

theorem measurable_sum_sq : Measurable fun x : ι → ℝ => ∑ i, x i ^ 2 :=
  Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2

theorem sum_sq_smul (c : ℝ) (x : ι → ℝ) : ∑ i, (c • x) i ^ 2 = c ^ 2 * ∑ i, x i ^ 2 := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- The part of a cone with `‖x‖² ≤ r²` is `r` times the part with `‖x‖² ≤ 1`. -/
theorem cone_inter_sum_sq_le_eq_smul {C : Set (ι → ℝ)} (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C)
    {r : ℝ} (hr : 0 < r) :
    C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ r ^ 2} = r • (C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1}) := by
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_smul_set]
  constructor
  · rintro ⟨hx, hq⟩
    refine ⟨r⁻¹ • x, ⟨hC x hx _ (inv_pos.2 hr), ?_⟩, ?_⟩
    · rw [sum_sq_smul, inv_pow]
      exact inv_mul_le_one_of_le₀ hq (by positivity)
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · rintro ⟨y, ⟨hy, hq⟩, rfl⟩
    refine ⟨hC y hy r hr, ?_⟩
    rw [sum_sq_smul]
    nlinarith [sq_nonneg r]

/-- The volume of the part of a cone with `‖x‖² ≤ t`: `(√t)ⁿ` times that of the part with
`‖x‖² ≤ 1`. -/
theorem volume_cone_inter_sum_sq_le [Nonempty ι] {C : Set (ι → ℝ)}
    (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) (t : ℝ) :
    volume (C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t}) =
      ENNReal.ofReal (√t) ^ Fintype.card ι * volume (C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1}) := by
  rcases le_or_gt t 0 with ht | ht
  · have hzero : volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 0} = 0 := by
      rw [volume_sum_sq_le le_rfl, Real.sqrt_zero, ENNReal.ofReal_zero,
        zero_pow Fintype.card_ne_zero, zero_mul]
    have hsub : C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t} ⊆ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 0} :=
      fun x hx => le_trans hx.2 ht
    rw [measure_mono_null hsub hzero, Real.sqrt_eq_zero'.2 ht, ENNReal.ofReal_zero,
      zero_pow Fintype.card_ne_zero, zero_mul]
  · have hr : 0 < √t := Real.sqrt_pos.2 ht
    have e : C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t} = C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ √t ^ 2} := by
      rw [Real.sq_sqrt ht.le]
    rw [e, cone_inter_sum_sq_le_eq_smul hC hr, Measure.addHaar_smul_of_nonneg _ hr.le,
      Module.finrank_fintype_fun_eq_card, ENNReal.ofReal_pow hr.le]

theorem volume_sum_sq_le_one_ne_zero [Nonempty ι] :
    volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} ≠ 0 := by
  rw [volume_sum_sq_le zero_le_one, Real.sqrt_one, ENNReal.ofReal_one, one_pow, one_mul]
  refine ENNReal.ofReal_ne_zero_iff.2 (div_pos (by positivity) (Real.Gamma_pos_of_pos ?_))
  positivity

theorem volume_sum_sq_le_one_ne_top [Nonempty ι] :
    volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} ≠ ∞ := by
  rw [volume_sum_sq_le zero_le_one]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

/-- Under the volume, the squared radius of a cone is distributed as that of the whole space, in
proportion: `b · ∫_C h(‖x‖²) = a · ∫ h(‖x‖²)`, with `a` the volume of the cone's part with
`‖x‖² ≤ 1` and `b` that of the ball. -/
theorem volume_mul_setLIntegral_cone [Nonempty ι] {C : Set (ι → ℝ)}
    (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} * ∫⁻ x in C, h (∑ i, x i ^ 2) =
      volume (C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1}) * ∫⁻ x : ι → ℝ, h (∑ i, x i ^ 2) := by
  have hq : Measurable fun x : ι → ℝ => ∑ i, x i ^ 2 := measurable_sum_sq
  have hb : volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} ≠ ∞ := volume_sum_sq_le_one_ne_top
  have hab : volume (C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1}) ≤ volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} :=
    measure_mono inter_subset_right
  have hcone_univ : ∀ x ∈ (univ : Set (ι → ℝ)), ∀ c : ℝ, 0 < c → c • x ∈ univ :=
    fun _ _ _ _ => mem_univ _
  have hpre : ∀ (S : Set (ι → ℝ)) (t : ℝ),
      (fun x : ι → ℝ => ∑ i, x i ^ 2) ⁻¹' Iic t ∩ S = S ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t} :=
    fun S t => inter_comm _ _
  have hvol : ∀ (S : Set (ι → ℝ)) (t : ℝ), (volume.restrict S).map
      (fun x : ι → ℝ => ∑ i, x i ^ 2) (Iic t) = volume (S ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t}) := by
    intro S t
    rw [Measure.map_apply hq measurableSet_Iic, Measure.restrict_apply (hq measurableSet_Iic),
      hpre]
  have hvol' : ∀ t : ℝ, (volume : Measure (ι → ℝ)).map (fun x : ι → ℝ => ∑ i, x i ^ 2) (Iic t) =
      volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t} := by
    intro t
    have := hvol univ t
    rwa [Measure.restrict_univ, univ_inter] at this
  have key : volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} •
      (volume.restrict C).map (fun x : ι → ℝ => ∑ i, x i ^ 2) =
      volume (C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1}) •
        (volume : Measure (ι → ℝ)).map (fun x : ι → ℝ => ∑ i, x i ^ 2) := by
    refine Measure.ext_of_generateFrom_of_iUnion (range Iic) (fun i : ℕ => Iic (i : ℝ))
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)) isPiSystem_Iic
      (eq_univ_of_forall fun x => mem_iUnion.2 ⟨⌈x⌉₊, Nat.le_ceil x⟩) (fun i => ⟨i, rfl⟩)
      (fun i => ?_) ?_
    · rw [Measure.smul_apply, hvol, volume_cone_inter_sum_sq_le hC, smul_eq_mul]
      exact ENNReal.mul_ne_top hb (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ne_top_of_le_ne_top hb hab))
    · rintro _ ⟨t, rfl⟩
      rw [Measure.smul_apply, Measure.smul_apply, hvol, hvol', volume_cone_inter_sum_sq_le hC,
        smul_eq_mul, smul_eq_mul]
      have h2 := volume_cone_inter_sum_sq_le hcone_univ t
      rw [univ_inter, univ_inter] at h2
      rw [h2]
      ring
  have := congrArg (fun μ : Measure ℝ => ∫⁻ s, h s ∂μ) key
  simp only [lintegral_smul_measure, lintegral_map hh hq, smul_eq_mul] at this
  exact this

/-- The standard normal density on `ι → ℝ` depends on `‖x‖²` alone. -/
theorem prod_gaussianPDF_eq (x : ι → ℝ) :
    ∏ i, gaussianPDF 0 1 (x i) =
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ Fintype.card ι *
        Real.exp (-(∑ i, x i ^ 2) / 2)) := by
  simp only [gaussianPDF_def, gaussianPDFReal_def]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 3
  · simp
  · rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [NNReal.coe_one, sub_zero, mul_one]
    ring

/-- **The squared radius is independent of every cone.** For `x` standard normal, a measurable
cone `C` and any `g ≥ 0`: `∫_C g(‖x‖²) = P(C) · E[g(‖x‖²)]`. -/
theorem setLIntegral_cone_comp_sum_sq [Nonempty ι] {C : Set (ι → ℝ)} (hCm : MeasurableSet C)
    (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in C, g (∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      (Measure.pi fun _ : ι => gaussianReal 0 1) C *
        ∫⁻ x, g (∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  set F : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ Fintype.card ι *
    Real.exp (-s / 2)) with hF
  have hFm : Measurable F := by
    refine ENNReal.measurable_ofReal.comp (Measurable.const_mul ?_ _)
    exact Real.measurable_exp.comp (measurable_id.neg.div_const _)
  have hq : Measurable fun x : ι → ℝ => ∑ i, x i ^ 2 := measurable_sum_sq
  have hdens : (Measure.pi fun _ : ι => gaussianReal 0 1) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => F (∑ i, x i ^ 2)) := by
    rw [stdGaussianPi_eq_withDensity]
    congr 1
    funext x
    exact prod_gaussianPDF_eq x
  have hb0 : volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} ≠ 0 := volume_sum_sq_le_one_ne_zero
  have hbt : volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} ≠ ∞ := volume_sum_sq_le_one_ne_top
  have cancel : ∀ y : ℝ≥0∞, (volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1})⁻¹ *
      (volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} * y) = y := fun y => by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hb0 hbt, one_mul]
  -- the normal law's integrals, as volume integrals of `F * k` of `‖x‖²`
  have hset : ∀ (k : ℝ → ℝ≥0∞), Measurable k → ∀ (S : Set (ι → ℝ)), MeasurableSet S →
      ∫⁻ x in S, k (∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
        ∫⁻ x in S, F (∑ i, x i ^ 2) * k (∑ i, x i ^ 2) := by
    intro k hk S hS
    rw [hdens, setLIntegral_withDensity_eq_setLIntegral_mul _ (f := fun x => F (∑ i, x i ^ 2))
      (g := fun x => k (∑ i, x i ^ 2)) (hFm.comp hq) (hk.comp hq) hS]
    rfl
  have hvol : ∀ (k : ℝ → ℝ≥0∞), Measurable k →
      volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} * ∫⁻ x in C, F (∑ i, x i ^ 2) * k (∑ i, x i ^ 2) =
        volume (C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1}) *
          ∫⁻ x : ι → ℝ, F (∑ i, x i ^ 2) * k (∑ i, x i ^ 2) :=
    fun k hk => volume_mul_setLIntegral_cone hC (h := fun s => F s * k s) (hFm.mul hk)
  have hone : ∫⁻ x : ι → ℝ, F (∑ i, x i ^ 2) * (fun _ => (1 : ℝ≥0∞)) (∑ i, x i ^ 2) = 1 := by
    have := hset (fun _ => 1) measurable_const univ MeasurableSet.univ
    rw [Measure.restrict_univ, Measure.restrict_univ, lintegral_const, measure_univ,
      one_mul] at this
    exact this.symm
  have hPC : (Measure.pi fun _ : ι => gaussianReal 0 1) C =
      (volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1})⁻¹ * volume (C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1}) := by
    have h1 := hset (fun _ => 1) measurable_const C hCm
    rw [setLIntegral_const, one_mul] at h1
    rw [h1, ← cancel (∫⁻ x in C, _), hvol (fun _ => 1) measurable_const, hone, mul_one]
  have hall := hset g hg univ MeasurableSet.univ
  rw [Measure.restrict_univ, Measure.restrict_univ] at hall
  rw [hset g hg C hCm, ← cancel (∫⁻ x in C, _), hvol g hg, hPC, hall, mul_assoc]

/-- The radius and a cone, as events: `P(x ∈ C, ‖x‖² ≤ t) = P(C) · P(‖x‖² ≤ t)`. -/
theorem measure_cone_inter_sum_sq_le [Nonempty ι] {C : Set (ι → ℝ)} (hCm : MeasurableSet C)
    (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) (t : ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1) (C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t}) =
      (Measure.pi fun _ : ι => gaussianReal 0 1) C *
        (Measure.pi fun _ : ι => gaussianReal 0 1) {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t} := by
  have hg : Measurable ((Iic t).indicator fun _ : ℝ => (1 : ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Iic
  have h := setLIntegral_cone_comp_sum_sq hCm hC hg
  have hS : MeasurableSet {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t} := measurable_sum_sq measurableSet_Iic
  have e : ∀ x : ι → ℝ, (Iic t).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (∑ i, x i ^ 2) =
      {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t}.indicator 1 x := fun x => by
    by_cases hx : ∑ i, x i ^ 2 ≤ t <;> simp [indicator, hx]
  simp only [e] at h
  rw [lintegral_indicator_one hS, lintegral_indicator_one hS, Measure.restrict_apply hS,
    inter_comm] at h
  exact h

/-- `E[‖x‖²] = n`: the squared length of a standard normal vector has mean the number of
coordinates. -/
theorem lintegral_sum_sq_stdGaussianPi :
    ∫⁻ x, ENNReal.ofReal (∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      Fintype.card ι := by
  have hone : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(gaussianReal 0 1) = 1 := by
    have hint : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => sq_nonneg y)]
    have hvar := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1)
      aemeasurable_id (by simp [integral_id_gaussianReal])
    rw [variance_id_gaussianReal] at hvar
    simp only [id] at hvar
    rw [← hvar]
    simp
  have hterm : ∀ i : ι, ∫⁻ x, ENNReal.ofReal (x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = 1 := fun i => by
    rw [← hone]
    exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).lintegral_comp
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))
  calc ∫⁻ x, ENNReal.ofReal (∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ∫⁻ x, ∑ i, ENNReal.ofReal (x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
        refine lintegral_congr fun x => ?_
        exact ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _
    _ = ∑ i, ∫⁻ x, ENNReal.ofReal (x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) :=
        lintegral_finsetSum _ fun i _ =>
          ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).pow_const 2)
    _ = Fintype.card ι := by simp [hterm]

/-- `E[‖x‖² ; C] = n · P(C)` on a cone `C`. -/
theorem setLIntegral_cone_sum_sq [Nonempty ι] {C : Set (ι → ℝ)} (hCm : MeasurableSet C)
    (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) :
    ∫⁻ x in C, ENNReal.ofReal (∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      Fintype.card ι * (Measure.pi fun _ : ι => gaussianReal 0 1) C := by
  rw [setLIntegral_cone_comp_sum_sq hCm hC ENNReal.measurable_ofReal,
    lintegral_sum_sq_stdGaussianPi, mul_comm]

/-- A bound by a function of the radius on a cone, in the mean: if `f x ≤ g (‖x‖²)` on `C`, then
`∫_C f ≤ P(C) · E[g(‖x‖²)]`. -/
theorem setLIntegral_le_of_le_comp_sum_sq [Nonempty ι] {C : Set (ι → ℝ)} (hCm : MeasurableSet C)
    (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {f : (ι → ℝ) → ℝ≥0∞} (hf : ∀ x ∈ C, f x ≤ g (∑ i, x i ^ 2)) :
    ∫⁻ x in C, f x ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      (Measure.pi fun _ : ι => gaussianReal 0 1) C *
        ∫⁻ x, g (∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  rw [← setLIntegral_cone_comp_sum_sq hCm hC hg]
  exact setLIntegral_mono' hCm hf

/-- A squared error at most `K ‖x‖²` on a cone `C` costs at most `K · n · P(C)` in the mean. -/
theorem setLIntegral_le_mul_card_mul [Nonempty ι] {C : Set (ι → ℝ)} (hCm : MeasurableSet C)
    (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) {K : ℝ} (hK : 0 ≤ K)
    {f : (ι → ℝ) → ℝ≥0∞} (hf : ∀ x ∈ C, f x ≤ ENNReal.ofReal (K * ∑ i, x i ^ 2)) :
    ∫⁻ x in C, f x ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      ENNReal.ofReal K * (Fintype.card ι * (Measure.pi fun _ : ι => gaussianReal 0 1) C) := by
  calc ∫⁻ x in C, f x ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ ∫⁻ x in C, ENNReal.ofReal K * ENNReal.ofReal (∑ i, x i ^ 2)
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
        refine setLIntegral_mono' hCm fun x hx => (hf x hx).trans_eq ?_
        exact ENNReal.ofReal_mul hK
    _ = ENNReal.ofReal K * (Fintype.card ι * (Measure.pi fun _ : ι => gaussianReal 0 1) C) := by
        rw [lintegral_const_mul _ (f := fun x : ι → ℝ => ENNReal.ofReal (∑ i, x i ^ 2))
          (ENNReal.measurable_ofReal.comp measurable_sum_sq), setLIntegral_cone_sum_sq hCm hC]

end MechLib
