import MechLib.ReLU
import Mathlib.Probability.Moments.Variance

/-!
# Means and variances through a layer, and one-sided tails

For any probability measure.

* Cantelli's inequality, the one-sided Chebyshev bound: `P(X ≥ E X + t) ≤ Var X / (Var X + t²)` for
  `t > 0` (`cantelli`), and the lower tail `P(X ≤ E X - t)` (`cantelli_lower`). For a margin `M`
  with `E M > 0`: `P(M ≤ 0) ≤ Var M / (Var M + (E M)²)` (`measureReal_nonpos_le_of_integral_pos`).
  A mean and a variance of a margin bound the probability of an error; with the union bound
  (`MechLib.one_sub_sum_le_measureReal`), one margin per competitor.
* Variance through a Lipschitz map: `Var f(X) ≤ L² Var X` for `L`-Lipschitz `f`
  (`variance_comp_le_of_lipschitzWith`); for ReLU, `Var relu(X) ≤ Var X` (`variance_relu_le`).
* Jensen for ReLU: `relu (E X) ≤ E relu(X)` (`relu_integral_le_integral_relu`). For any convex
  function, Mathlib's `ConvexOn.map_integral_le`.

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

end MechLib
