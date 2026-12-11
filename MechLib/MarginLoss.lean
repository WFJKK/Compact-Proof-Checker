import MechLib.CrossEntropy
import MechLib.GaussianLinear
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The expected loss over regions, and under normal inputs from linear margins

* Over a cover: if the loss is at most `c k` on the set `S k`, and the sets cover every input, the
  expected loss is at most `∑ c k μ (S k)` (`lintegral_le_sum_mul_of_le_on`).
* The loss is at most the sum of the exponentials of the other logits minus the right one
  (`crossEntropy_le_sum_exp`), from `log (1 + a) ≤ a`.
* Under normal inputs, a margin at least a linear form `∑ w i x i ≥ 0`: the density of `N(0, v)` is
  at most `1 / √(2πv)` (`gaussianPDFReal_le_inv_sqrt`), so the expected `exp (-∑ w i x i)` where
  the form is nonnegative is at most `1 / (‖w‖ √(2π))` (`setLIntegral_exp_neg_sum_mul_le`).
* So for a network without biases, where every logit is positively homogeneous in the input: on a
  region where each other class's margin is at least a linear form `∑ w_j i x i ≥ 0`, the expected
  loss over the region is at most `∑_j 1 / (‖w_j‖ √(2π))`
  (`setLIntegral_crossEntropy_le_of_margin_ge_sum_mul`). The bound does not depend on how far the
  region reaches: inputs far out have large margins and cost almost nothing.
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set Finset Real
open scoped ENNReal NNReal

/-- The expected value over a cover: a function at most `c k` on each set `S k` of a finite cover
has its integral at most `∑ c k μ (S k)`. The sets may overlap. -/
theorem lintegral_le_sum_mul_of_le_on {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset κ) {S : κ → Set α} {L : α → ℝ≥0∞} {c : κ → ℝ≥0∞}
    (hS : ∀ k ∈ s, MeasurableSet (S k)) (hcover : ∀ x, ∃ k ∈ s, x ∈ S k)
    (hL : ∀ k ∈ s, ∀ x ∈ S k, L x ≤ c k) :
    ∫⁻ x, L x ∂μ ≤ ∑ k ∈ s, c k * μ (S k) := by
  classical
  calc ∫⁻ x, L x ∂μ ≤ ∫⁻ x, ∑ k ∈ s, (S k).indicator (fun _ => c k) x ∂μ := by
        refine lintegral_mono fun x => ?_
        obtain ⟨k, hk, hx⟩ := hcover x
        calc L x ≤ c k := hL k hk x hx
          _ = (S k).indicator (fun _ => c k) x := (indicator_of_mem hx (fun _ => c k)).symm
          _ ≤ ∑ k ∈ s, (S k).indicator (fun _ => c k) x :=
            single_le_sum (f := fun k => (S k).indicator (fun _ => c k) x)
              (fun _ _ => zero_le) hk
    _ = ∑ k ∈ s, c k * μ (S k) := by
        rw [lintegral_finsetSum _ fun k hk => (measurable_const.indicator (hS k hk))]
        exact sum_congr rfl fun k hk => lintegral_indicator_const (hS k hk) _

variable {ι : Type*} {s : Finset ι} {z : ι → ℝ} {y : ι}

/-- The loss is at most the sum, over the other classes, of `exp (z j - z y)`. -/
theorem crossEntropy_le_sum_exp [DecidableEq ι] (hy : y ∈ s) :
    crossEntropy s z y ≤ ∑ j ∈ s.erase y, Real.exp (z j - z y) := by
  rw [crossEntropy_eq_log_one_add hy]
  have h0 : 0 ≤ ∑ j ∈ s.erase y, Real.exp (z j - z y) :=
    sum_nonneg fun j _ => (Real.exp_pos _).le
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + ∑ j ∈ s.erase y, Real.exp (z j - z y) by
    linarith)
  linarith

/-- The density of `N(0, v)` is at most `1 / √(2πv)`. -/
theorem gaussianPDFReal_le_inv_sqrt (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v x ≤ (√(2 * π * v))⁻¹ := by
  rw [gaussianPDFReal_def]
  have h1 : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (x - 0) ^ 2 / (2 * (v : ℝ)) := div_nonneg (sq_nonneg _) (by positivity)
    rw [neg_div]
    linarith
  calc (√(2 * π * v))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ (√(2 * π * v))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Real.sqrt_nonneg _))
    _ = (√(2 * π * v))⁻¹ := mul_one _

/-- Under `N(0, v)`, `v ≠ 0`: the expected `exp (-s)` over `s ≥ 0` is at most `1 / √(2πv)`. -/
theorem setLIntegral_exp_neg_Ici_gaussianReal_le {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) ∂gaussianReal 0 v ≤
      ENNReal.ofReal (√(2 * π * v))⁻¹ := by
  have hf : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) := by fun_prop
  rw [gaussianReal_of_var_ne_zero 0 hv, setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_gaussianPDF 0 v) hf measurableSet_Ici]
  calc ∫⁻ t in Ici (0 : ℝ), (gaussianPDF 0 v * fun t => ENNReal.ofReal (Real.exp (-t))) t
      ≤ ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (√(2 * π * v))⁻¹ * ENNReal.ofReal (Real.exp (-t)) := by
        refine lintegral_mono fun t => ?_
        simp only [Pi.mul_apply, gaussianPDF]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (gaussianPDFReal_le_inv_sqrt v t)) le_rfl
    _ = ENNReal.ofReal (√(2 * π * v))⁻¹ * ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) :=
        lintegral_const_mul _ hf
    _ = ENNReal.ofReal (√(2 * π * v))⁻¹ := by
        have hI : ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal]
          · rw [integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
          · exact (integrableOn_Ici_iff_integrableOn_Ioi).2 (exp_neg_integrableOn_Ioi 0 one_pos
              |>.congr_fun (fun t _ => by simp) measurableSet_Ioi)
          · exact Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
        rw [hI, mul_one]

/-- Standard normal inputs and a linear form `∑ w i x i`, `w ≠ 0`: the expected
`exp (-∑ w i x i)` where the form is nonnegative is at most `1 / (‖w‖ √(2π))`. -/
theorem setLIntegral_exp_neg_sum_mul_le [Fintype ι] {w : ι → ℝ} (hw : w ≠ 0) :
    ∫⁻ x in {x : ι → ℝ | 0 ≤ ∑ i, w i * x i},
        ENNReal.ofReal (Real.exp (-∑ i, w i * x i)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      ENNReal.ofReal (√(2 * π * ∑ i, w i ^ 2))⁻¹ := by
  set v : ℝ≥0 := ⟨∑ i, w i ^ 2, Finset.sum_nonneg fun i _ => sq_nonneg (w i)⟩
  have hv : v ≠ 0 := by
    intro h
    apply sum_sq_ne_zero_of_ne_zero hw
    exact congrArg NNReal.toReal h
  have hm : Measurable fun x : ι → ℝ => ∑ i, w i * x i :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _
  have hmap := stdGaussianPi_map_sum_mul (ι := ι) w
  have hpre : {x : ι → ℝ | 0 ≤ ∑ i, w i * x i} = (fun x : ι → ℝ => ∑ i, w i * x i) ⁻¹' Ici 0 := by
    ext x
    simp
  have hf : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) := by fun_prop
  have key := setLIntegral_map (μ := Measure.pi fun _ : ι => gaussianReal 0 1)
    (measurableSet_Ici (a := (0 : ℝ))) hf hm
  rw [hmap] at key
  rw [hpre, ← key]
  exact setLIntegral_exp_neg_Ici_gaussianReal_le hv

/-- The expected loss of a network without biases over a region, from linear margins. Standard
normal inputs `x`, logits `z x` on the classes `s`, right class `y`. If on the measurable set `S`
every other class `j` has margin `z x y - z x j` at least a linear form `∑ i, w j i * x i` that is
nonnegative there, with every `w j ≠ 0`, then the expected loss over `S` is at most
`∑_{j ≠ y} 1 / (‖w j‖ √(2π))`. -/
theorem setLIntegral_crossEntropy_le_of_margin_ge_sum_mul [DecidableEq ι] {κ : Type*} [Fintype κ]
    {Z : (κ → ℝ) → ι → ℝ} (hy : y ∈ s) {S : Set (κ → ℝ)} (hS : MeasurableSet S)
    {w : ι → κ → ℝ} (hw : ∀ j ∈ s.erase y, w j ≠ 0)
    (hpos : ∀ j ∈ s.erase y, ∀ x ∈ S, 0 ≤ ∑ i, w j i * x i)
    (hmargin : ∀ j ∈ s.erase y, ∀ x ∈ S, ∑ i, w j i * x i ≤ Z x y - Z x j) :
    ∫⁻ x in S, ENNReal.ofReal (crossEntropy s (Z x) y) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) ≤
      ∑ j ∈ s.erase y, ENNReal.ofReal (√(2 * π * ∑ i, w j i ^ 2))⁻¹ := by
  set μ := Measure.pi fun _ : κ => gaussianReal 0 1
  have hmj : ∀ j, Measurable fun x : κ → ℝ => ENNReal.ofReal (Real.exp (-∑ i, w j i * x i)) :=
    fun j => (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal.comp
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _)
  calc ∫⁻ x in S, ENNReal.ofReal (crossEntropy s (Z x) y) ∂μ
      ≤ ∫⁻ x in S, ∑ j ∈ s.erase y, ENNReal.ofReal (Real.exp (-∑ i, w j i * x i)) ∂μ := by
        refine setLIntegral_mono' hS fun x hx => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ((crossEntropy_le_sum_exp hy).trans
          (sum_le_sum fun j hj => Real.exp_le_exp.2 ?_))
        have := hmargin j hj x hx
        linarith
    _ = ∑ j ∈ s.erase y, ∫⁻ x in S, ENNReal.ofReal (Real.exp (-∑ i, w j i * x i)) ∂μ :=
        lintegral_finsetSum _ fun j _ => hmj j
    _ ≤ ∑ j ∈ s.erase y, ∫⁻ x in {x : κ → ℝ | 0 ≤ ∑ i, w j i * x i},
          ENNReal.ofReal (Real.exp (-∑ i, w j i * x i)) ∂μ :=
        sum_le_sum fun j hj => lintegral_mono_set fun x hx => hpos j hj x hx
    _ ≤ ∑ j ∈ s.erase y, ENNReal.ofReal (√(2 * π * ∑ i, w j i ^ 2))⁻¹ :=
        sum_le_sum fun j hj => setLIntegral_exp_neg_sum_mul_le (hw j hj)

end MechLib
