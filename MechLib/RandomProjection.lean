import MechLib.ChiSquare
import MechLib.GaussianLinear

/-!
# Random projections (Johnson–Lindenstrauss)

A `k × d` matrix `G` of independent standard normal entries (`stdGaussianMatrix`, rows indexed by
`κ`, `k` of them) applied to a vector `x ≠ 0` of `ℝ^d`.

* Applied to a unit vector it gives `k` independent standard normal numbers
  (`stdGaussianMatrix_map_mulVec`), so `‖G x‖² / ‖x‖²` has the chi-square law with `k` degrees.
* Its tails (`MechLib.ChiSquare`): `P(‖G x‖² ≥ (1 + ε) k ‖x‖²) ≤ (√((1 + ε) e^(-ε)))^k` for `ε ≥ 0`
  (`stdGaussianMatrix_real_le_sum_sq_mulVec_le`), and
  `P(‖G x‖² ≤ (1 - ε) k ‖x‖²) ≤ (√((1 - ε) e^ε))^k` for `0 ≤ ε < 1`
  (`stdGaussianMatrix_real_sum_sq_mulVec_le_le`). Both are about `e^(-k ε² / 4)` for small `ε`. With
  the union bound (`MechLib.one_sub_sum_le_measureReal`) over the differences of `n` points, a
  random `G / √k` keeps all their distances within a factor `1 ± ε` once `k` is of order
  `log n / ε²`.
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The law of a matrix of independent standard normal entries, rows indexed by `κ`. -/
noncomputable abbrev stdGaussianMatrix (κ ι : Type*) [Fintype κ] [Fintype ι] :
    Measure (κ → ι → ℝ) :=
  Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1

/-- A matrix of independent standard normal entries applied to a unit vector gives independent
    standard normal entries. -/
theorem stdGaussianMatrix_map_mulVec {u : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    (stdGaussianMatrix κ ι).map (fun G j => ∑ i, G j i * u i)
      = Measure.pi fun _ : κ => gaussianReal 0 1 := by
  have hm : ∀ j : κ, AEMeasurable (fun g : ι → ℝ => ∑ i, g i * u i)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := fun j =>
    (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _).aemeasurable
  have h1 : ∀ j : κ, (Measure.pi fun _ : ι => gaussianReal 0 1).map
      (fun g : ι → ℝ => ∑ i, g i * u i) = gaussianReal 0 1 := by
    intro j
    have e : (fun g : ι → ℝ => ∑ i, g i * u i) = fun g => ∑ i, u i * g i := by
      funext g
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e, stdGaussianPi_map_sum_mul]
    congr
  have := Measure.pi_map_pi (μ := fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1)
    (f := fun _ : κ => fun g : ι → ℝ => ∑ i, g i * u i) hm
  rw [stdGaussianMatrix, this]
  exact congrArg Measure.pi (funext h1)

/-- The squared size of `G x` is `‖x‖²` times that of `G u`, for `u = x / ‖x‖`. -/
private theorem sum_sq_mulVec_eq {x : ι → ℝ} (G : κ → ι → ℝ) (n : ℝ) (hn : n ≠ 0) :
    ∑ j, (∑ i, G j i * x i) ^ 2 = n ^ 2 * ∑ j, (∑ i, G j i * (x i / n)) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ∑ i, G j i * (x i / n) = (∑ i, G j i * x i) / n := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  field_simp

private theorem measureReal_preimage_mulVec {x : ι → ℝ} (hx : x ≠ 0) (S : Set (κ → ℝ))
    (hS : MeasurableSet S) :
    (stdGaussianMatrix κ ι).real
        {G | (fun j => ∑ i, G j i * (x i / √(∑ i, x i ^ 2))) ∈ S}
      = (Measure.pi fun _ : κ => gaussianReal 0 1).real S := by
  have hn : 0 < ∑ i, x i ^ 2 := by
    have := sum_sq_ne_zero_of_ne_zero hx
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm this)
  have hu : ∑ i, (x i / √(∑ i, x i ^ 2)) ^ 2 = 1 := by
    simp_rw [div_pow, Real.sq_sqrt hn.le, ← Finset.sum_div]
    exact div_self hn.ne'
  have hM : Measurable (fun G : κ → ι → ℝ => fun j => ∑ i, G j i * (x i / √(∑ i, x i ^ 2))) := by
    fun_prop
  rw [← stdGaussianMatrix_map_mulVec (κ := κ) hu]
  simp only [measureReal_def]
  rw [Measure.map_apply hM hS]
  rfl

/-- **Johnson–Lindenstrauss**, the upper tail: for `x ≠ 0` and a `k × d` matrix `G` of independent
    standard normal entries, `P(‖G x‖² ≥ (1 + ε) k ‖x‖²) ≤ (√((1 + ε) e^(-ε)))^k` for `ε ≥ 0`. -/
theorem stdGaussianMatrix_real_le_sum_sq_mulVec_le {x : ι → ℝ} (hx : x ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (stdGaussianMatrix κ ι).real
        {G | (Fintype.card κ : ℝ) * (1 + ε) * ∑ i, x i ^ 2 ≤ ∑ j, (∑ i, G j i * x i) ^ 2}
      ≤ (√((1 + ε) * rexp (-ε))) ^ Fintype.card κ := by
  have hn : 0 < ∑ i, x i ^ 2 := by
    have := sum_sq_ne_zero_of_ne_zero hx
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm this)
  set n := √(∑ i, x i ^ 2) with hndef
  have hn0 : n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hnn : n ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt hn.le
  have hset : {G : κ → ι → ℝ | (Fintype.card κ : ℝ) * (1 + ε) * ∑ i, x i ^ 2
        ≤ ∑ j, (∑ i, G j i * x i) ^ 2}
      = {G | (fun j => ∑ i, G j i * (x i / n)) ∈
          {y : κ → ℝ | (Fintype.card κ : ℝ) * (1 + ε) ≤ ∑ j, y j ^ 2}} := by
    ext G
    simp only [Set.mem_ofPred_eq]
    rw [sum_sq_mulVec_eq G n hn0, ← hnn]
    constructor
    · intro h
      have hp : 0 < n ^ 2 := by positivity
      nlinarith
    · intro h
      have hp : 0 < n ^ 2 := by positivity
      nlinarith
  rw [hset, measureReal_preimage_mulVec hx _ (measurableSet_le measurable_const (by fun_prop))]
  have := stdGaussianPi_real_sum_sq_ge_le (ι := κ) (s := 1 + ε) (by linarith)
  simpa [sub_add_cancel_left, add_sub_cancel_left] using this

/-- **Johnson–Lindenstrauss**, the lower tail: `P(‖G x‖² ≤ (1 - ε) k ‖x‖²) ≤ (√((1 - ε) e^ε))^k`
    for `0 ≤ ε < 1`. -/
theorem stdGaussianMatrix_real_sum_sq_mulVec_le_le {x : ι → ℝ} (hx : x ≠ 0) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (stdGaussianMatrix κ ι).real
        {G | ∑ j, (∑ i, G j i * x i) ^ 2 ≤ (Fintype.card κ : ℝ) * (1 - ε) * ∑ i, x i ^ 2}
      ≤ (√((1 - ε) * rexp ε)) ^ Fintype.card κ := by
  have hn : 0 < ∑ i, x i ^ 2 := by
    have := sum_sq_ne_zero_of_ne_zero hx
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm this)
  set n := √(∑ i, x i ^ 2) with hndef
  have hn0 : n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hnn : n ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt hn.le
  have hset : {G : κ → ι → ℝ | ∑ j, (∑ i, G j i * x i) ^ 2
        ≤ (Fintype.card κ : ℝ) * (1 - ε) * ∑ i, x i ^ 2}
      = {G | (fun j => ∑ i, G j i * (x i / n)) ∈
          {y : κ → ℝ | ∑ j, y j ^ 2 ≤ (Fintype.card κ : ℝ) * (1 - ε)}} := by
    ext G
    simp only [Set.mem_ofPred_eq]
    rw [sum_sq_mulVec_eq G n hn0, ← hnn]
    constructor
    · intro h
      have hp : 0 < n ^ 2 := by positivity
      nlinarith
    · intro h
      have hp : 0 < n ^ 2 := by positivity
      nlinarith
  rw [hset, measureReal_preimage_mulVec hx _ (measurableSet_le (by fun_prop) measurable_const)]
  have := stdGaussianPi_real_sum_sq_le_le (ι := κ) (s := 1 - ε) (by linarith) (by linarith)
  simpa [sub_sub_cancel] using this

end MechLib
