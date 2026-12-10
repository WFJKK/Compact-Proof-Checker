import MechLib.ChiSquare
import MechLib.GaussianCones
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Caps of directions inside cones

The cap around a unit vector `u` (`∑ uᵢ² = 1`) with `0 < c` is the set of points `x ≠ 0` with
`c ‖x‖ ≤ u·x`: the directions within the angle `arccos c` of `u`. A cap is a cone. These say when
a cap lies inside a cone cut out by half-spaces through the origin, so that a probability bound for
the cap bounds the cone from below.

* Cauchy and Schwarz with a unit vector: `(w·u)² ≤ ‖w‖²` (`sq_sum_mul_le_of_unit`).
* The cap lies in the half-space `w·x > 0` when `0 < w·u` and `(1 - c²) ‖w‖² < (w·u)²`
  (`sum_mul_pos_of_mem_cap`): both conditions are rational in `u`, `w` and `c²`.
* So it lies in the cone `{x | w_k·x > 0 for every k ∈ S}` when each `w_k` meets them
  (`cap_subset_setOf_forall_pos`).
* Its probability in three dimensions, under independent standard normal coordinates: for
  `0 < c ≤ 1`, `P(c ‖x‖ ≤ u·x) = (1 - c)/2` around any unit vector `u`
  (`stdGaussianPi_fin_three_cap_unit`; around the first axis `stdGaussianPi_fin_three_cap`).
  Archimedes: on the sphere the height `u·x / ‖x‖` is uniform on `[-1, 1]`.
-/

namespace MechLib

open Real Finset

variable {ι : Type*} [Fintype ι]

/-- Cauchy and Schwarz with a unit vector: `(∑ w u)² ≤ ∑ w²` when `∑ u² = 1`. -/
theorem sq_sum_mul_le_of_unit {u w : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    (∑ i, w i * u i) ^ 2 ≤ ∑ i, w i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w u
  rwa [hu, mul_one] at this

/-- A cap of directions around a unit vector `u`, the points `x ≠ 0` with `c ‖x‖ ≤ u·x`, lies in the
open half-space `w·x > 0` when `0 < c`, `0 < w·u` and `(1 - c²) ‖w‖² < (w·u)²`. -/
theorem sum_mul_pos_of_mem_cap {u w x : ι → ℝ} {c : ℝ} (hu : ∑ i, u i ^ 2 = 1) (hc : 0 < c)
    (hwu : 0 < ∑ i, w i * u i) (hcap : (1 - c ^ 2) * ∑ i, w i ^ 2 < (∑ i, w i * u i) ^ 2)
    (hx : x ≠ 0) (hxc : c * √(∑ i, x i ^ 2) ≤ ∑ i, u i * x i) : 0 < ∑ i, w i * x i := by
  have hX : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hi' : x i ≠ 0 := by simpa using hi
    have : 0 < x i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi'))
    exact lt_of_lt_of_le this
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  -- the parts of `w` and `x` across `u`, and Cauchy and Schwarz on them
  have e1 : ∑ i, (w i - (∑ j, w j * u j) * u i) * (x i - (∑ j, u j * x j) * u i)
      = ∑ i, w i * x i - (∑ j, u j * x j) * (∑ j, w j * u j) := by
    have h : ∀ i, (w i - (∑ j, w j * u j) * u i) * (x i - (∑ j, u j * x j) * u i)
        = w i * x i - (∑ j, u j * x j) * (w i * u i) - (∑ j, w j * u j) * (u i * x i)
          + (∑ j, u j * x j) * (∑ j, w j * u j) * u i ^ 2 := fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
    ring
  have e2 : ∑ i, (w i - (∑ j, w j * u j) * u i) ^ 2 = ∑ i, w i ^ 2 - (∑ j, w j * u j) ^ 2 := by
    have h : ∀ i, (w i - (∑ j, w j * u j) * u i) ^ 2
        = w i ^ 2 - 2 * (∑ j, w j * u j) * (w i * u i) + (∑ j, w j * u j) ^ 2 * u i ^ 2 :=
      fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
    ring
  have e3 : ∑ i, (x i - (∑ j, u j * x j) * u i) ^ 2 = ∑ i, x i ^ 2 - (∑ j, u j * x j) ^ 2 := by
    have h : ∀ i, (x i - (∑ j, u j * x j) * u i) ^ 2
        = x i ^ 2 - 2 * (∑ j, u j * x j) * (u i * x i) + (∑ j, u j * x j) ^ 2 * u i ^ 2 :=
      fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
    ring
  have hcs : (∑ i, (w i - (∑ j, w j * u j) * u i) * (x i - (∑ j, u j * x j) * u i)) ^ 2
      ≤ (∑ i, (w i - (∑ j, w j * u j) * u i) ^ 2) * ∑ i, (x i - (∑ j, u j * x j) * u i) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hWb : 0 ≤ ∑ i, (w i - (∑ j, w j * u j) * u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [e1, e2, e3] at hcs
  rw [e2] at hWb
  generalize ∑ j, u j * x j = a at *
  generalize ∑ j, w j * u j = b at *
  generalize ∑ j, w j ^ 2 = W at *
  generalize ∑ j, x j ^ 2 = X at *
  generalize ∑ j, w j * x j = p at *
  have hsX : √X ^ 2 = X := Real.sq_sqrt hX.le
  have ha0 : 0 < a := lt_of_lt_of_le (mul_pos hc (Real.sqrt_pos.2 hX)) hxc
  have ha2 : c ^ 2 * X ≤ a ^ 2 := by
    have h1 : 0 ≤ c * √X := by positivity
    have h2 : (c * √X) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ h1 hxc 2
    rw [mul_pow, hsX] at h2
    exact h2
  have hc2 : 0 < c ^ 2 := by positivity
  have hXa : c ^ 2 * (X - a ^ 2) ≤ a ^ 2 * (1 - c ^ 2) := by nlinarith
  have hkey : c ^ 2 * ((W - b ^ 2) * (X - a ^ 2)) < c ^ 2 * (a * b) ^ 2 := by
    have h1 : c ^ 2 * ((W - b ^ 2) * (X - a ^ 2)) ≤ (W - b ^ 2) * (a ^ 2 * (1 - c ^ 2)) := by
      nlinarith
    have h2 : (W - b ^ 2) * (1 - c ^ 2) < b ^ 2 * c ^ 2 := by nlinarith
    have ha2' : 0 < a ^ 2 := by positivity
    nlinarith
  have hlt : (W - b ^ 2) * (X - a ^ 2) < (a * b) ^ 2 := lt_of_mul_lt_mul_left hkey hc2.le
  by_contra hp
  push Not at hp
  have hab : 0 < a * b := mul_pos ha0 hwu
  have : (a * b) ^ 2 ≤ (p - a * b) ^ 2 := by nlinarith
  linarith

/-- A cap of directions around a unit vector `u` lies in a cone cut out by half-spaces `w_k·x > 0`
(`k ∈ S`) when it lies in each of them (`sum_mul_pos_of_mem_cap`). -/
theorem cap_subset_setOf_forall_pos {κ : Type*} (S : Finset κ) {u : ι → ℝ} {w : κ → ι → ℝ}
    {c : ℝ} (hu : ∑ i, u i ^ 2 = 1) (hc : 0 < c)
    (hw : ∀ k ∈ S, 0 < ∑ i, w k i * u i ∧
      (1 - c ^ 2) * ∑ i, w k i ^ 2 < (∑ i, w k i * u i) ^ 2) :
    {x : ι → ℝ | x ≠ 0 ∧ c * √(∑ i, x i ^ 2) ≤ ∑ i, u i * x i} ⊆
      {x | ∀ k ∈ S, 0 < ∑ i, w k i * x i} :=
  fun _ hx k hk => sum_mul_pos_of_mem_cap hu hc (hw k hk).1 (hw k hk).2 hx.1 hx.2

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

/-- The cap around the first axis in three dimensions: for independent standard normal
`x₀, x₁, x₂` and `0 < c ≤ 1`, `P(c ‖x‖ ≤ x₀) = (1 - c)/2` (Archimedes: on the sphere, the height
`x₀/‖x‖` is uniform on `[-1, 1]`). -/
theorem stdGaussianPi_fin_three_cap {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (Measure.pi fun _ : Fin 3 => gaussianReal 0 1) {x | c * √(∑ i, x i ^ 2) ≤ x 0}
      = ENNReal.ofReal ((1 - c) / 2) := by
  set μ := gaussianReal 0 1 with hμ
  set k := (1 - c ^ 2) / (2 * c ^ 2) with hk
  have hc2 : 0 < c ^ 2 := by positivity
  have hk0 : 0 ≤ k := by
    have : c ^ 2 ≤ 1 := by nlinarith
    rw [hk]
    apply div_nonneg <;> linarith
  set B : Set (ℝ × (Fin 2 → ℝ)) := {p | c * √(p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2) ≤ p.1} with hBdef
  have hB : MeasurableSet B := measurableSet_le (by fun_prop) (by fun_prop)
  have hA : {x : Fin 3 → ℝ | c * √(∑ i, x i ^ 2) ≤ x 0}
      = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ⁻¹' B := by
    ext x
    simp [hBdef, Fin.sum_univ_three, MeasurableEquiv.piFinSuccAbove_apply, add_assoc, Fin.tail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0
  rw [hA, hmp.measure_preimage hB.nullMeasurableSet, Measure.prod_apply hB]
  have hslice : ∀ y : ℝ, (Measure.pi fun _ : Fin 2 => μ) (Prod.mk y ⁻¹' B)
      = (Ici (0 : ℝ)).indicator (fun y => ENNReal.ofReal (1 - rexp (-(k * y ^ 2)))) y := by
    intro y
    by_cases hy : 0 ≤ y
    · rw [indicator_of_mem (show y ∈ Ici (0 : ℝ) from hy)]
      have hset : Prod.mk y ⁻¹' B = MeasurableEquiv.finTwoArrow ⁻¹'
          {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ y ^ 2 * (1 - c ^ 2) / c ^ 2} := by
        ext q
        simp only [hBdef, Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.finTwoArrow_apply]
        have hQ : 0 ≤ y ^ 2 + q 0 ^ 2 + q 1 ^ 2 := by positivity
        rw [le_div_iff₀ hc2]
        constructor
        · intro h
          have h' : (c * √(y ^ 2 + q 0 ^ 2 + q 1 ^ 2)) ^ 2 ≤ y ^ 2 :=
            pow_le_pow_left₀ (by positivity) h 2
          rw [mul_pow, Real.sq_sqrt hQ] at h'
          nlinarith
        · intro h
          have h' : (c * √(y ^ 2 + q 0 ^ 2 + q 1 ^ 2)) ^ 2 ≤ y ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hQ]
            nlinarith
          exact (pow_le_pow_iff_left₀ (by positivity) hy (by norm_num)).1 h'
      rw [hset, (measurePreserving_finTwoArrow μ).measure_preimage
        (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet,
        gaussianReal_prod_sq_add_sq_le
          (div_nonneg (mul_nonneg (sq_nonneg y) (by nlinarith)) hc2.le)]
      congr 2
      rw [hk]
      field_simp
    · rw [indicator_of_notMem (show y ∉ Ici (0 : ℝ) from hy)]
      have hempty : Prod.mk y ⁻¹' B = ∅ := by
        ext q
        simp only [hBdef, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_le]
        have : 0 ≤ c * √(y ^ 2 + q 0 ^ 2 + q 1 ^ 2) := by positivity
        linarith
      rw [hempty, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ici]
  have hle : ∀ y : ℝ, rexp (-(k * y ^ 2)) ≤ 1 := fun y => by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ k * y ^ 2 := by positivity
    linarith
  have hint : Integrable (fun y : ℝ => rexp (-(k * y ^ 2))) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hle y)
  have hint2 : Integrable (fun y : ℝ => 1 - rexp (-(k * y ^ 2))) μ := (integrable_const 1).sub hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint2.integrableOn
    (ae_of_all _ fun y => by have := hle y; simp only [Pi.zero_apply]; linarith)]
  congr 1
  rw [integral_sub (integrable_const 1).integrableOn hint.integrableOn, setIntegral_const,
    smul_eq_mul, mul_one, hμ, gaussianReal_real_Ici_zero,
    setIntegral_Ici_exp_neg_mul_sq_gaussianReal hk0]
  have h1 : 1 + 2 * k = 1 / c ^ 2 := by
    rw [hk]
    field_simp
    ring
  rw [h1, Real.sqrt_div' 1 hc2.le, Real.sqrt_one, Real.sqrt_sq hc0.le]
  field_simp


/-- The cap around any unit vector `u` in three dimensions: for independent standard normal
`x₀, x₁, x₂`, `∑ uᵢ² = 1` and `0 < c ≤ 1`, `P(c ‖x‖ ≤ u·x) = (1 - c)/2`. -/
theorem stdGaussianPi_fin_three_cap_unit {u : Fin 3 → ℝ} (hu : ∑ i, u i ^ 2 = 1) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (Measure.pi fun _ : Fin 3 => gaussianReal 0 1) {x | c * √(∑ i, x i ^ 2) ≤ ∑ i, u i * x i}
      = ENNReal.ofReal ((1 - c) / 2) := by
  classical
  have hv : Orthonormal ℝ
      (({0} : Set (Fin 3)).domRestrict
        (fun _ : Fin 3 => (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3)))) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [mem_singleton_iff] at hi hj
    subst hi
    subst hj
    simp only [Set.domRestrict, if_true]
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, star_trivial]
    rw [← hu]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = WithLp.toLp 2 u := hb 0 (Set.mem_singleton 0)
  set e : Fin 3 → Fin 3 → ℝ := fun j i => (b j).ofLp i with he
  have horth : ∀ j k, ∑ i, e j i * e k i = if j = k then 1 else 0 := by
    intro j k
    have h := orthonormal_iff_ite.1 b.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [dotProduct, star_trivial] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by simp only [he]; ring
  set L : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x j => ∑ i, e j i * x i with hL
  have hLm : Measurable L := measurable_pi_iff.2 fun j =>
    Finset.measurable_sum _ fun i _ => (measurable_const_mul _).comp (measurable_pi_apply i)
  have hmap := stdGaussianPi_map_orthonormal e horth
  have hLinner : ∀ x j, L x j = ⟪b j, (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    intro x j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, hL, he, WithLp.ofLp_toLp]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpars : ∀ x : Fin 3 → ℝ, ∑ j, L x j ^ 2 = ∑ i, x i ^ 2 := by
    intro x
    have h := b.sum_inner_mul_inner (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 x)
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq] at h
    simp only [WithLp.ofLp_toLp] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hLinner, real_inner_comm (b j), sq]
  have hL0 : ∀ x, L x 0 = ∑ i, u i * x i := by
    intro x
    simp only [hL, he, hb0, WithLp.ofLp_toLp]
  set T := {y : Fin 3 → ℝ | c * √(∑ i, y i ^ 2) ≤ y 0} with hTdef
  have hT : MeasurableSet T := measurableSet_le (by fun_prop) (measurable_pi_apply 0)
  have hset : {x : Fin 3 → ℝ | c * √(∑ i, x i ^ 2) ≤ ∑ i, u i * x i} = L ⁻¹' T := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hTdef, hpars, hL0]
  rw [hset, ← Measure.map_apply hLm hT, hmap, stdGaussianPi_fin_three_cap hc0 hc1]

end MechLib
