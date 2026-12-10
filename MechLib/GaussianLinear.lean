import MechLib.Gaussian
import MechLib.Events
import Mathlib.Probability.Independence.Basic

/-!
# Normal inputs through a linear layer

Inputs `x : ι → ℝ` with independent normal coordinates, `x i ~ N(m i, v i)` (`Measure.pi` of
`gaussianReal (m i) (v i)`); the standard case is `m = 0`, `v = 1`.

* A weighted sum is normal: `∑ i, w i * x i ~ N(∑ w i m i, ∑ w i² v i)`
  (`hasLaw_sum_mul_gaussianReal`, `pi_gaussianReal_map_sum_mul`; standard inputs:
  `stdGaussianPi_map_sum_mul`).
* A normal law's distribution function through the standard one:
  `P(X ≤ t) = normalCdf ((t - m) / √v)` (`gaussianReal_real_Iic`).
* Half-spaces: `P(∑ w i x i ≤ t) = normalCdf ((t - ∑ w i m i) / √(∑ w i² v i))`
  (`pi_gaussianReal_real_sum_mul_le`; standard inputs, `w ≠ 0`:
  `stdGaussianPi_real_sum_mul_le`, with `normalCdf (t / √(∑ w i²))`), and the open side
  (`stdGaussianPi_real_lt_sum_mul`).
* Hyperplanes have probability zero (`pi_gaussianReal_sum_mul_eq`), so strict and weak inequalities
  give the same probabilities.
* Through the origin: `P(0 < ∑ w i x i) = 1 / 2` for standard inputs and `w ≠ 0`
  (`stdGaussianPi_real_sum_mul_pos`). `normalCdf 0 = 1 / 2` and
  `normalCdf (-x) = 1 - normalCdf x` (`normalCdf_zero`, `normalCdf_neg`).
* ReLU of an affine unit: it is zero with probability `normalCdf (-b / √(∑ w i²))`
  (`stdGaussianPi_real_relu_eq_zero`).
* Orderings: each of the `n!` orderings of `n` independent standard normal numbers has probability
  `1 / n!` (`stdGaussianPi_strictMono_comp_perm`).
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι]

/-- A weighted sum of independent normal coordinates is normal: under independent
`x i ~ N(m i, v i)`, `∑ i ∈ s, w i * x i` has law `N(∑ i ∈ s, w i * m i, ∑ i ∈ s, w i² * v i)`. -/
theorem hasLaw_sum_mul_gaussianReal (m : ι → ℝ) (v : ι → ℝ≥0) (w : ι → ℝ) (s : Finset ι) :
    HasLaw (fun x : ι → ℝ => ∑ i ∈ s, w i * x i)
      (gaussianReal (∑ i ∈ s, w i * m i) (∑ i ∈ s, .mk (w i ^ 2) (sq_nonneg _) * v i))
      (Measure.pi fun i => gaussianReal (m i) (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, gaussianReal_zero_var]
  | insert a s ha ih =>
    set μ := Measure.pi fun i => gaussianReal (m i) (v i) with hμ
    have heval : HasLaw (fun x : ι → ℝ => x a) (gaussianReal (m a) (v a)) μ :=
      ⟨(measurable_pi_apply a).aemeasurable, (measurePreserving_eval _ a).map_eq⟩
    have hXa := gaussianReal_const_mul heval (w a)
    have hmeas : ∀ i, Measurable (fun x : ι → ℝ => w i * x i) := fun i =>
      (measurable_const_mul (w i)).comp (measurable_pi_apply i)
    have hind0 : iIndepFun (fun i (x : ι → ℝ) => w i * x i) μ :=
      iIndepFun_pi (μ := fun i => gaussianReal (m i) (v i)) (X := fun i (y : ℝ) => w i * y)
        (fun i => (measurable_const_mul (w i)).aemeasurable)
    have hind1 := hind0.indepFun_finsetSum_of_notMem hmeas ha
    have hind : IndepFun (fun x : ι → ℝ => w a * x a) (fun x : ι → ℝ => ∑ i ∈ s, w i * x i) μ := by
      have e : (∑ j ∈ s, fun x : ι → ℝ => w j * x j) = fun x => ∑ i ∈ s, w i * x i := by
        ext x
        simp [Finset.sum_apply]
      rw [e] at hind1
      exact hind1.symm
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hind hXa ih
    refine ⟨(Finset.measurable_sum _ fun i _ => hmeas i).aemeasurable, ?_⟩
    have e2 : (fun x : ι → ℝ => ∑ i ∈ insert a s, w i * x i) =
        (fun x : ι → ℝ => w a * x a) + fun x : ι → ℝ => ∑ i ∈ s, w i * x i := by
      ext x
      simp [Finset.sum_insert ha]
    rw [e2, hsum, Finset.sum_insert ha, Finset.sum_insert ha]

/-- The law of a weighted sum of independent normal coordinates. -/
theorem pi_gaussianReal_map_sum_mul (m : ι → ℝ) (v : ι → ℝ≥0) (w : ι → ℝ) :
    (Measure.pi fun i => gaussianReal (m i) (v i)).map (fun x => ∑ i, w i * x i)
      = gaussianReal (∑ i, w i * m i) (∑ i, .mk (w i ^ 2) (sq_nonneg _) * v i) :=
  (hasLaw_sum_mul_gaussianReal m v w Finset.univ).map_eq

/-- Standard normal inputs: `∑ i, w i * x i` has law `N(0, ∑ w i²)`. -/
theorem stdGaussianPi_map_sum_mul (w : ι → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x => ∑ i, w i * x i)
      = gaussianReal 0 (.mk (∑ i, w i ^ 2) (Finset.sum_nonneg fun i _ => sq_nonneg (w i))) := by
  rw [pi_gaussianReal_map_sum_mul (fun _ => 0) (fun _ => 1) w]
  congr 1
  · simp
  · ext
    simp [NNReal.coe_sum]

/-- The variance of a weighted sum, as a real number. -/
private theorem coe_sum_var (v : ι → ℝ≥0) (w : ι → ℝ) :
    (((∑ i, .mk (w i ^ 2) (sq_nonneg _) * v i : ℝ≥0)) : ℝ) = ∑ i, w i ^ 2 * (v i : ℝ) := by
  push_cast
  rfl

/-- The distribution function of `N(m, v)`, `v ≠ 0`, through the standard one:
`P(X ≤ t) = normalCdf ((t - m) / √v)`. -/
theorem gaussianReal_real_Iic (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    (gaussianReal m v).real (Iic t) = normalCdf ((t - m) / √(v : ℝ)) := by
  have hv0 : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv0
  have h1 : (gaussianReal 0 1).map (fun z => √(v : ℝ) * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt hv0.le]
  have h2 : (gaussianReal 0 v).map (fun z => z + m) = gaussianReal m v := by
    rw [gaussianReal_map_add_const]
    simp
  have hm1 : Measurable (fun z : ℝ => √(v : ℝ) * z) := measurable_const_mul _
  have hm2 : Measurable (fun z : ℝ => z + m) := measurable_add_const m
  rw [← h2, ← h1, Measure.map_map hm2 hm1, map_measureReal_apply (hm2.comp hm1) measurableSet_Iic,
    normalCdf_def]
  congr 1
  ext z
  simp only [mem_preimage, Function.comp_apply, mem_Iic]
  rw [le_div_iff₀ hs]
  constructor <;> intro h <;> nlinarith [mul_comm z √(v : ℝ)]

/-- Half-spaces under independent normal coordinates: when the weighted sum's variance
`∑ w i² v i` is not zero, `P(∑ w i x i ≤ t) = normalCdf ((t - ∑ w i m i) / √(∑ w i² v i))`. -/
theorem pi_gaussianReal_real_sum_mul_le (m : ι → ℝ) (v : ι → ℝ≥0) (w : ι → ℝ)
    (hvar : ∑ i, w i ^ 2 * (v i : ℝ) ≠ 0) (t : ℝ) :
    (Measure.pi fun i => gaussianReal (m i) (v i)).real {x | ∑ i, w i * x i ≤ t}
      = normalCdf ((t - ∑ i, w i * m i) / √(∑ i, w i ^ 2 * (v i : ℝ))) := by
  have hL := hasLaw_sum_mul_gaussianReal m v w Finset.univ
  rw [hL.measureReal_eq (p := fun y => y ≤ t) measurableSet_Iic]
  have hv : (∑ i, .mk (w i ^ 2) (sq_nonneg _) * v i) ≠ 0 := by
    intro h
    apply hvar
    rw [← coe_sum_var v w, h]
    rfl
  have := gaussianReal_real_Iic (∑ i, w i * m i) hv t
  rw [coe_sum_var v w] at this
  exact this

/-- The squares of the entries of a nonzero vector do not sum to zero. -/
theorem sum_sq_ne_zero_of_ne_zero {w : ι → ℝ} (hw : w ≠ 0) : ∑ i, w i ^ 2 ≠ 0 := by
  intro h
  apply hw
  ext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (w j)).1 h i (Finset.mem_univ i)
  simpa using this

/-- Half-spaces under standard normal inputs: `P(∑ w i x i ≤ t) = normalCdf (t / √(∑ w i²))` for
`w ≠ 0`. -/
theorem stdGaussianPi_real_sum_mul_le {w : ι → ℝ} (hw : w ≠ 0) (t : ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | ∑ i, w i * x i ≤ t}
      = normalCdf (t / √(∑ i, w i ^ 2)) := by
  have h := pi_gaussianReal_real_sum_mul_le (fun _ => 0) (fun _ => 1) w
    (by simpa using sum_sq_ne_zero_of_ne_zero hw) t
  simpa using h

/-- Hyperplanes have probability zero when the weighted sum's variance is not zero. -/
theorem pi_gaussianReal_sum_mul_eq (m : ι → ℝ) (v : ι → ℝ≥0) (w : ι → ℝ)
    (hvar : ∑ i, w i ^ 2 * (v i : ℝ) ≠ 0) (t : ℝ) :
    (Measure.pi fun i => gaussianReal (m i) (v i)) {x | ∑ i, w i * x i = t} = 0 := by
  have hL := hasLaw_sum_mul_gaussianReal m v w Finset.univ
  rw [hL.measure_eq (p := fun y => y = t) (measurableSet_singleton t)]
  have hv : (∑ i, .mk (w i ^ 2) (sq_nonneg _) * v i) ≠ 0 := by
    intro h
    apply hvar
    rw [← coe_sum_var v w, h]
    rfl
  have := nullSingletonClass_gaussianReal (μ := ∑ i, w i * m i) hv
  exact measure_singleton t

/-- Standard normal inputs: hyperplanes `∑ w i x i = t` with `w ≠ 0` have probability zero. -/
theorem stdGaussianPi_sum_mul_eq {w : ι → ℝ} (hw : w ≠ 0) (t : ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1) {x | ∑ i, w i * x i = t} = 0 :=
  pi_gaussianReal_sum_mul_eq (fun _ => 0) (fun _ => 1) w
    (by simpa using sum_sq_ne_zero_of_ne_zero hw) t

/-- The standard normal distribution is symmetric: `normalCdf (-x) = 1 - normalCdf x`. -/
theorem normalCdf_neg (x : ℝ) : normalCdf (-x) = 1 - normalCdf x := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hneg : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg]
    simp
  have h1 : normalCdf (-x) = (gaussianReal 0 1).real (Ici x) := by
    rw [normalCdf_def]
    conv_lhs => rw [← hneg]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1
    ext z
    simp
  have h2 : (gaussianReal 0 1).real (Ici x) = 1 - (gaussianReal 0 1).real (Iio x) := by
    rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  have h3 : (gaussianReal 0 1).real (Iio x) = normalCdf x := by
    rw [normalCdf_def, measureReal_def, measureReal_def,
      measure_congr (Iio_ae_eq_Iic' (measure_singleton x))]
  rw [h1, h2, h3]

/-- `normalCdf 0 = 1 / 2`. -/
theorem normalCdf_zero : normalCdf 0 = 1 / 2 := by
  have h := normalCdf_neg 0
  rw [neg_zero] at h
  linarith

/-- The open side of a half-space under standard normal inputs:
`P(t < ∑ w i x i) = 1 - normalCdf (t / √(∑ w i²))` for `w ≠ 0`. -/
theorem stdGaussianPi_real_lt_sum_mul {w : ι → ℝ} (hw : w ≠ 0) (t : ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | t < ∑ i, w i * x i}
      = 1 - normalCdf (t / √(∑ i, w i ^ 2)) := by
  have hmeas : MeasurableSet {x : ι → ℝ | ∑ i, w i * x i ≤ t} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ =>
      (measurable_const_mul (w i)).comp (measurable_pi_apply i)) measurable_const
  have e : {x : ι → ℝ | t < ∑ i, w i * x i} = {x | ∑ i, w i * x i ≤ t}ᶜ := by
    ext x
    simp
  rw [e, measureReal_compl hmeas, probReal_univ, stdGaussianPi_real_sum_mul_le hw t]

/-- Through the origin: for standard normal inputs and `w ≠ 0`, `P(0 < ∑ w i x i) = 1 / 2`. -/
theorem stdGaussianPi_real_sum_mul_pos {w : ι → ℝ} (hw : w ≠ 0) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | 0 < ∑ i, w i * x i} = 1 / 2 := by
  rw [stdGaussianPi_real_lt_sum_mul hw 0, zero_div, normalCdf_zero]
  norm_num

/-- ReLU of an affine unit on standard normal inputs is zero with probability
`normalCdf (-b / √(∑ w i²))` (`w ≠ 0`). -/
theorem stdGaussianPi_real_relu_eq_zero {w : ι → ℝ} (hw : w ≠ 0) (b : ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | relu (∑ i, w i * x i + b) = 0}
      = normalCdf (-b / √(∑ i, w i ^ 2)) := by
  have e : {x : ι → ℝ | relu (∑ i, w i * x i + b) = 0} = {x | ∑ i, w i * x i ≤ -b} := by
    ext x
    simp only [mem_ofPred_eq, relu_def]
    constructor
    · intro h
      have := le_max_left (∑ i, w i * x i + b) 0
      linarith
    · intro h
      exact max_eq_right (by linarith)
  rw [e, stdGaussianPi_real_sum_mul_le hw]

/-- Orderings of independent standard normal numbers: each of the `n!` orderings has probability
`1 / n!`. For every permutation `σ`, `P(x (σ 0) < x (σ 1) < ...) = 1 / n!`. -/
theorem stdGaussianPi_strictMono_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) {x | StrictMono (x ∘ σ)}
      = ((n.factorial : ℝ≥0∞))⁻¹ := by
  refine measure_strictMono_comp_perm (fun τ => map_comp_perm_pi τ) (fun i j hij => ?_) σ
  set w : Fin n → ℝ := Pi.single i 1 - Pi.single j 1 with hw
  have hsum : ∀ x : Fin n → ℝ, ∑ k, w k * x k = x i - x j := by
    intro x
    simp [hw, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have hw0 : w ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp [hw, hij] at this
  have e : {x : Fin n → ℝ | x i = x j} = {x : Fin n → ℝ | ∑ k, w k * x k = 0} := by
    ext x
    simp only [mem_ofPred_eq, hsum, sub_eq_zero]
  rw [e]
  exact stdGaussianPi_sum_mul_eq hw0 0

end MechLib
