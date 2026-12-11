import MechLib.ReLU
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Means and variances through a layer, and one-sided tails

For any probability measure.

* Cantelli's inequality, the one-sided Chebyshev bound: `P(X ≥ E X + t) ≤ Var X / (Var X + t²)` for
  `t > 0` (`cantelli`), and the lower tail `P(X ≤ E X - t)` (`cantelli_lower`). For a margin `M`
  with `E M > 0`: `P(M ≤ 0) ≤ Var M / (Var M + (E M)²)` (`measureReal_nonpos_le_of_integral_pos`).
  A mean and a variance of a margin bound the probability of an error; with the union bound
  (`MechLib.one_sub_sum_le_measureReal`), one margin per competitor. In moments alone:
  `P(M > 0) ≥ (E M)² / E[M²]` (`sq_integral_div_le_measureReal_pos`), and with rational ends, a mean
  at least `m > 0` and a second moment at most `Q` give `P(M > 0) ≥ m² / Q`
  (`div_le_measureReal_pos_of_moments`).
* Variance through a Lipschitz map: `Var f(X) ≤ L² Var X` for `L`-Lipschitz `f`
  (`variance_comp_le_of_lipschitzWith`); for ReLU, `Var relu(X) ≤ Var X` (`variance_relu_le`).
* Jensen for ReLU: `relu (E X) ≤ E relu(X)` (`relu_integral_le_integral_relu`). For any convex
  function, Mathlib's `ConvexOn.map_integral_le`.
* Chebyshev's integral inequality: bounded measurable `f`, `g` ordered alike,
  `(f x - f y) (g x - g y) ≥ 0` (both increasing, or both decreasing), have `E f · E g ≤ E[f g]`
  (`integral_mul_integral_le_integral_mul`).
* A set's probability under a product measure is the integral of the probabilities of its sections
  (`measureReal_prod_eq_integral`).

Mathlib has Markov's and Chebyshev's inequalities (`mul_meas_ge_le_integral_of_nonneg`,
`ProbabilityTheory.meas_ge_le_variance_div_sq`), the variance of a sum of independent variables
(`ProbabilityTheory.IndepFun.variance_sum`, `ProbabilityTheory.variance_sum_pi`) and of `c * X`
(`ProbabilityTheory.variance_const_mul`).
-/

namespace MechLib

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Cantelli's inequality, the one-sided Chebyshev bound: for `X` with a finite second moment and
`t > 0`, `P(E X + t ≤ X) ≤ Var X / (Var X + t²)`. -/
theorem cantelli [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | μ[X] + t ≤ X ω} ≤ Var[X; μ] / (Var[X; μ] + t ^ 2) := by
  set m := μ[X] with hm
  set s := Var[X; μ] with hs
  have hs0 : 0 ≤ s := variance_nonneg X μ
  set u := s / t with hu
  have hu0 : 0 ≤ u := div_nonneg hs0 ht.le
  have htu : 0 < t + u := by linarith
  have hXint : Integrable X μ := hX.integrable one_le_two
  have hc : MemLp (fun ω => X ω - m) 2 μ := hX.sub (memLp_const m)
  have hint : Integrable (fun ω => (X ω - m + u) ^ 2) μ :=
    (hc.add (memLp_const u)).integrable_sq
  have hval : ∫ ω, (X ω - m + u) ^ 2 ∂μ = s + u ^ 2 := by
    have h1 : ∀ ω, (X ω - m + u) ^ 2 = (X ω - m) ^ 2 + (2 * u * (X ω - m) + u ^ 2) :=
      fun ω => by ring
    simp_rw [h1]
    have hlin : Integrable (fun ω => 2 * u * (X ω - m)) μ :=
      (hXint.sub (integrable_const m)).const_mul (2 * u)
    rw [integral_add (f := fun ω => (X ω - m) ^ 2) (g := fun ω => 2 * u * (X ω - m) + u ^ 2)
        hc.integrable_sq (by exact hlin.add (integrable_const (u ^ 2))),
      integral_add (f := fun ω => 2 * u * (X ω - m)) (g := fun _ => u ^ 2) hlin
        (integrable_const _), integral_const_mul,
      integral_sub hXint (integrable_const m), integral_const, integral_const,
      ← variance_eq_integral hX.aemeasurable]
    simp [hm]
    rfl
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun ω => sq_nonneg (X ω - m + u)) hint ((t + u) ^ 2)
  rw [hval] at hmarkov
  have hsub : {ω | m + t ≤ X ω} ⊆ {ω | (t + u) ^ 2 ≤ (X ω - m + u) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact pow_le_pow_left₀ htu.le (by linarith) 2
  have htu2 : 0 < (t + u) ^ 2 := by positivity
  have key : μ.real {ω | (t + u) ^ 2 ≤ (X ω - m + u) ^ 2} ≤ (s + u ^ 2) / (t + u) ^ 2 := by
    rw [le_div_iff₀ htu2]
    linarith [hmarkov]
  have hst : s + t ^ 2 ≠ 0 := by positivity
  calc μ.real {ω | m + t ≤ X ω} ≤ (s + u ^ 2) / (t + u) ^ 2 := (measureReal_mono hsub).trans key
    _ = s / (s + t ^ 2) := by
      rw [hu]
      field_simp
      ring

/-- Cantelli's inequality for the lower tail: `P(X ≤ E X - t) ≤ Var X / (Var X + t²)`, `t > 0`. -/
theorem cantelli_lower [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {t : ℝ}
    (ht : 0 < t) : μ.real {ω | X ω ≤ μ[X] - t} ≤ Var[X; μ] / (Var[X; μ] + t ^ 2) := by
  have h := cantelli hX.neg ht
  rw [variance_neg] at h
  simp only [Pi.neg_apply, integral_neg] at h
  have e : {ω | X ω ≤ μ[X] - t} = {ω | -μ[X] + t ≤ -X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [e]
  exact h

/-- A margin with a positive mean is negative with small probability: for `M` with a finite second
moment and `0 < E M`, `P(M ≤ 0) ≤ Var M / (Var M + (E M)²)`. -/
theorem measureReal_nonpos_le_of_integral_pos [IsProbabilityMeasure μ] {M : Ω → ℝ}
    (hM : MemLp M 2 μ) (h : 0 < μ[M]) :
    μ.real {ω | M ω ≤ 0} ≤ Var[M; μ] / (Var[M; μ] + μ[M] ^ 2) := by
  have := cantelli_lower hM h
  simpa using this

/-- Variance through a Lipschitz map: `Var f(X) ≤ L² Var X` for `L`-Lipschitz `f` and `X` with a
finite second moment. -/
theorem variance_comp_le_of_lipschitzWith [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    Var[fun ω => f (X ω); μ] ≤ (L : ℝ) ^ 2 * Var[X; μ] := by
  set m := μ[X] with hm
  have hfX : AEStronglyMeasurable (fun ω => f (X ω)) μ :=
    hf.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  rw [← variance_sub_const hfX (f m)]
  refine (variance_le_expectation_sq (hfX.sub aestronglyMeasurable_const)).trans ?_
  rw [variance_eq_integral hX.aemeasurable, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
    ((hX.sub (memLp_const m)).integrable_sq.const_mul _) (Filter.Eventually.of_forall fun ω => ?_)
  · simp only [Pi.pow_apply, Pi.zero_apply]
    exact sq_nonneg _
  · have hd := hf.dist_le_mul (X ω) m
    rw [Real.dist_eq, Real.dist_eq] at hd
    simp only [Pi.pow_apply]
    calc (f (X ω) - f m) ^ 2 = |f (X ω) - f m| ^ 2 := (sq_abs _).symm
      _ ≤ ((L : ℝ) * |X ω - m|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
      _ = (L : ℝ) ^ 2 * (X ω - m) ^ 2 := by rw [mul_pow, sq_abs]

/-- ReLU is 1-Lipschitz. -/
theorem lipschitzWith_relu : LipschitzWith 1 relu :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_relu_sub_relu_le x y

/-- ReLU does not increase the variance: `Var relu(X) ≤ Var X`. -/
theorem variance_relu_le [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Var[fun ω => relu (X ω); μ] ≤ Var[X; μ] := by
  have h := variance_comp_le_of_lipschitzWith hX lipschitzWith_relu
  simpa using h

/-- Jensen for ReLU: `relu (E X) ≤ E relu(X)` for integrable `X`. -/
theorem relu_integral_le_integral_relu {X : Ω → ℝ} (hX : Integrable X μ) :
    relu (μ[X]) ≤ ∫ ω, relu (X ω) ∂μ := by
  have hcont : Continuous relu := continuous_id.max continuous_const
  have hr : Integrable (fun ω => relu (X ω)) μ := by
    refine hX.mono (hcont.comp_aestronglyMeasurable hX.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (relu_nonneg _)]
    exact relu_le_of_le (le_abs_self _) (abs_nonneg _)
  exact max_le (integral_mono hX hr fun ω => le_relu _)
    (integral_nonneg fun ω => relu_nonneg _)

/-- Chebyshev's integral inequality: two bounded measurable functions ordered alike,
`(f x - f y) (g x - g y) ≥ 0` for all `x, y` (both increasing, both decreasing, or both
decreasing in `|x|`), satisfy `E[f] E[g] ≤ E[f g]` under any probability measure. -/
theorem integral_mul_integral_le_integral_mul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) {C D : ℝ}
    (hfC : ∀ x, |f x| ≤ C) (hgD : ∀ x, |g x| ≤ D)
    (hfg : ∀ x y, 0 ≤ (f x - f y) * (g x - g y)) :
    (∫ x, f x ∂ν) * (∫ x, g x ∂ν) ≤ ∫ x, f x * g x ∂ν := by
  obtain ⟨a0⟩ := nonempty_of_isProbabilityMeasure ν
  have hC : 0 ≤ C := (abs_nonneg _).trans (hfC a0)
  have hD : 0 ≤ D := (abs_nonneg _).trans (hgD a0)
  have bnd : ∀ a b : α, |f a * g b| ≤ C * D := fun a b => by
    rw [abs_mul]
    exact mul_le_mul (hfC a) (hgD b) (abs_nonneg _) hC
  set μ2 := ν.prod ν with hμ2
  have hint : ∀ h : α × α → ℝ, Measurable h → (∀ z, |h z| ≤ C * D) → Integrable h μ2 :=
    fun h hm hb => Integrable.of_bound hm.aestronglyMeasurable (C * D)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have i11 : Integrable (fun z : α × α => f z.1 * g z.1) μ2 :=
    hint _ ((hf.comp measurable_fst).mul (hg.comp measurable_fst)) fun z => bnd _ _
  have i22 : Integrable (fun z : α × α => f z.2 * g z.2) μ2 :=
    hint _ ((hf.comp measurable_snd).mul (hg.comp measurable_snd)) fun z => bnd _ _
  have i12 : Integrable (fun z : α × α => f z.1 * g z.2) μ2 :=
    hint _ ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) fun z => bnd _ _
  have i21 : Integrable (fun z : α × α => f z.2 * g z.1) μ2 :=
    hint _ ((hf.comp measurable_snd).mul (hg.comp measurable_fst)) fun z => bnd _ _
  have h0 : 0 ≤ ∫ z, (f z.1 - f z.2) * (g z.1 - g z.2) ∂μ2 :=
    integral_nonneg fun z => hfg z.1 z.2
  have e : ∀ z : α × α, (f z.1 - f z.2) * (g z.1 - g z.2)
      = (f z.1 * g z.1 + f z.2 * g z.2) - (f z.1 * g z.2 + f z.2 * g z.1) := fun z => by ring
  simp_rw [e] at h0
  rw [integral_sub (f := fun z : α × α => f z.1 * g z.1 + f z.2 * g z.2)
      (g := fun z : α × α => f z.1 * g z.2 + f z.2 * g z.1) (i11.add i22) (i12.add i21),
    integral_add (f := fun z : α × α => f z.1 * g z.1) (g := fun z : α × α => f z.2 * g z.2)
      i11 i22,
    integral_add (f := fun z : α × α => f z.1 * g z.2) (g := fun z : α × α => f z.2 * g z.1)
      i12 i21,
    integral_fun_fst (fun x => f x * g x), integral_fun_snd (fun x => f x * g x),
    integral_prod_mul f g] at h0
  have h21 : ∫ z, f z.2 * g z.1 ∂μ2 = (∫ x, g x ∂ν) * ∫ x, f x ∂ν := by
    rw [← integral_prod_mul g f]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  rw [h21] at h0
  simp only [probReal_univ, one_smul] at h0
  nlinarith [h0]


/-- The probability of a set under a product measure, as the integral of its sections. -/
theorem measureReal_prod_eq_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] {s : Set (α × β)} (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∫ x, ν.real (Prod.mk x ⁻¹' s) ∂μ := by
  rw [measureReal_def, Measure.prod_apply hs,
    ← integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
      (ae_of_all _ fun x => measure_lt_top ν _)]
  rfl

private theorem variance_eq_sub' [IsProbabilityMeasure μ] {M : Ω → ℝ} (hM : MemLp M 2 μ) :
    Var[M; μ] = μ[fun ω => M ω ^ 2] - μ[M] ^ 2 := by
  rw [variance_eq_sub hM]
  rfl

/-- One-sided Chebyshev in moment form: a variable with a positive mean is positive with probability
    at least its squared mean over its second moment. -/
theorem sq_integral_div_le_measureReal_pos [IsProbabilityMeasure μ] {M : Ω → ℝ}
    (hm : Measurable M) (hM : MemLp M 2 μ) (h : 0 < μ[M]) :
    μ[M] ^ 2 / μ[fun ω => M ω ^ 2] ≤ μ.real {ω | 0 < M ω} := by
  have hc := measureReal_nonpos_le_of_integral_pos hM h
  have hvar := variance_eq_sub' hM
  have hV0 : 0 ≤ Var[M; μ] := variance_nonneg M μ
  have hpos2 : 0 < μ[fun ω => M ω ^ 2] := by nlinarith
  have hcompl : μ.real {ω | 0 < M ω} = 1 - μ.real {ω | M ω ≤ 0} := by
    have hms : MeasurableSet {ω | M ω ≤ 0} := measurableSet_le hm measurable_const
    rw [← probReal_compl_eq_one_sub hms]
    congr 1
    ext ω
    simp [not_le]
  rw [hcompl]
  have hsum : Var[M; μ] + μ[M] ^ 2 = μ[fun ω => M ω ^ 2] := by rw [hvar]; ring
  rw [hsum, hvar] at hc
  have : (μ[fun ω => M ω ^ 2] - μ[M] ^ 2) / μ[fun ω => M ω ^ 2] =
      1 - μ[M] ^ 2 / μ[fun ω => M ω ^ 2] := by
    field_simp
  linarith

/-- `sq_integral_div_le_measureReal_pos` with bounds for the moments: a mean at least `m > 0` and a
    second moment at most `Q` give probability at least `m ^ 2 / Q`. -/
theorem div_le_measureReal_pos_of_moments [IsProbabilityMeasure μ] {M : Ω → ℝ}
    (hm : Measurable M) (hM : MemLp M 2 μ) {m Q : ℝ} (hm0 : 0 < m) (hmean : m ≤ μ[M])
    (hsecond : μ[fun ω => M ω ^ 2] ≤ Q) :
    m ^ 2 / Q ≤ μ.real {ω | 0 < M ω} := by
  have h := sq_integral_div_le_measureReal_pos hm hM (lt_of_lt_of_le hm0 hmean)
  have hvar := variance_eq_sub' hM
  have hV0 : 0 ≤ Var[M; μ] := variance_nonneg M μ
  have hE2 : 0 < μ[fun ω => M ω ^ 2] := by nlinarith
  have hQ : 0 < Q := lt_of_lt_of_le hE2 hsecond
  refine le_trans ?_ h
  rw [div_le_div_iff₀ hQ hE2]
  have : m ^ 2 ≤ μ[M] ^ 2 := by nlinarith
  calc m ^ 2 * μ[fun ω => M ω ^ 2] ≤ μ[M] ^ 2 * μ[fun ω => M ω ^ 2] := by gcongr
    _ ≤ μ[M] ^ 2 * Q := by gcongr

end MechLib
