import MechLib.ChiSquare
import MechLib.GaussianCones
import MechLib.TrigBounds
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
* Caps in every dimension `d`, written `P_d(c) = P(c ‖x‖ ≤ x₀)`. Two dimensions:
  `P_2(c) = arccos c / π` (`stdGaussianPi_fin_two_cap`). Two dimensions up, for `d ≥ 2`:
  `P_{d+2}(c) = P_d(c) - c (1 - c²)^((d-1)/2) Γ(d/2) / (2 √π Γ((d+1)/2))`
  (`stdGaussianPi_real_cap_add_two`, through the integral `lintegral_cap_exp_eq`). Closed forms:
  odd `d = 2m + 3`, `P = 1/2 - (c/2) ∑_{j ≤ m} C(2j, j)/4^j (1 - c²)^j`
  (`stdGaussianPi_real_fin_odd_cap`); even `d = 2m + 2`,
  `P = arccos c / π - (c/π) ∑_{j < m} 4^j/((2j + 1) C(2j, j)) (1 - c²)^(j + 1/2)`
  (`stdGaussianPi_real_fin_even_cap`); ten dimensions written out
  (`stdGaussianPi_real_fin_ten_cap`).
  Around any unit vector a cap has the probability it has around the first axis
  (`stdGaussianPi_cap_unit_eq`).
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
    simp only [Set.domRestrict, ite_true]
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
    simp only [dotProduct, star_trivial, hL, he]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpars : ∀ x : Fin 3 → ℝ, ∑ j, L x j ^ 2 = ∑ i, x i ^ 2 := by
    intro x
    have h := b.sum_inner_mul_inner (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 x)
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq] at h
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


/-- `(1/(2c²))^(-(q+1)/2) = (√2 c)^(q+1)` for the exponent `q + 1 = n + 2`. -/
private theorem one_div_two_mul_sq_rpow (n : ℕ) {c : ℝ} (hc0 : 0 < c) :
    (1 / (2 * c ^ 2)) ^ (-(((n + 1 : ℕ) : ℝ) + 1) / 2) = √2 ^ (n + 2) * c ^ (n + 2) := by
  have h2 : (0 : ℝ) ≤ 2 * c ^ 2 := by positivity
  rw [one_div, neg_div, Real.rpow_neg (inv_nonneg.2 h2), Real.inv_rpow h2, inv_inv]
  have : (((n + 1 : ℕ) : ℝ) + 1) / 2 = (1 / 2) * ((n + 2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [this, Real.rpow_mul h2, ← Real.sqrt_eq_rpow, Real.rpow_natCast,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hc0.le, mul_pow]


/-- The integral that links caps two dimensions apart: over the cap `c‖y‖ ≤ y₀` in `n + 2`
dimensions, the mean of `exp(-(y₀² - c²‖y‖²)/(2c²))` under independent standard normal coordinates
is `c (1 - c²)^((n+1)/2) Γ((n+2)/2) / (2 √π Γ((n+3)/2))`. -/
theorem lintegral_cap_exp_eq (n : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∫⁻ y, {y : Fin (n + 2) → ℝ | c * √(∑ i, y i ^ 2) ≤ y 0}.indicator
        (fun y => ENNReal.ofReal (rexp (-((y 0 ^ 2 - c ^ 2 * ∑ i, y i ^ 2) / (2 * c ^ 2))))) y
        ∂(Measure.pi fun _ : Fin (n + 2) => gaussianReal 0 1)
      = ENNReal.ofReal (c * √(1 - c ^ 2) ^ (n + 1) * Gamma ((n + 2 : ℝ) / 2)
          / (2 * √π * Gamma ((n + 3 : ℝ) / 2))) := by
  classical
  set A := {y : Fin (n + 2) → ℝ | c * √(∑ i, y i ^ 2) ≤ y 0} with hAdef
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) (measurable_pi_apply 0)
  have hc2 : 0 < c ^ 2 := by positivity
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  set C : ℝ := (√(2 * π))⁻¹ ^ (n + 2) with hC
  have hC0 : 0 ≤ C := by positivity
  -- the density: the factor `exp(‖y‖²/2)` cancels the normal density
  have hpdf : ∀ y : Fin (n + 2) → ℝ, ∏ i, gaussianPDFReal 0 1 (y i)
      = C * rexp (-(∑ i, y i ^ 2) / 2) := by
    intro y
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    simp only [neg_div, Finset.sum_div, Finset.sum_neg_distrib]
    rfl
  have hint : ∀ y : Fin (n + 2) → ℝ,
      (∏ i, gaussianPDF 0 1 (y i)) * A.indicator
        (fun y => ENNReal.ofReal (rexp (-((y 0 ^ 2 - c ^ 2 * ∑ i, y i ^ 2) / (2 * c ^ 2))))) y
      = A.indicator (fun y => ENNReal.ofReal (C * rexp (-(y 0 ^ 2 / (2 * c ^ 2))))) y := by
    intro y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      simp only [gaussianPDF]
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (y i),
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (y i)),
        hpdf, mul_assoc, ← Real.exp_add]
      congr 3
      field_simp
      ring
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  have hmeas : Measurable (fun x : Fin (n + 2) → ℝ => ∏ i, gaussianPDF 0 1 (x i)) :=
    Finset.measurable_prod _ fun i _ => (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
  rw [stdGaussianPi_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hmeas
    ((Measurable.ennreal_ofReal (by fun_prop)).indicator hA)]
  simp only [Pi.mul_apply]
  simp_rw [hint]
  -- split off the first coordinate
  set ρ : ℝ := √(1 - c ^ 2) / c with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set B := {p : ℝ × (Fin (n + 1) → ℝ) | c * √(p.1 ^ 2 + ∑ j, p.2 j ^ 2) ≤ p.1} with hBdef
  have hB : MeasurableSet B := measurableSet_le (by fun_prop) measurable_fst
  set F : ℝ × (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
    B.indicator (fun p => ENNReal.ofReal (C * rexp (-(p.1 ^ 2 / (2 * c ^ 2))))) with hFdef
  have hF : Measurable F := (Measurable.ennreal_ofReal (by fun_prop)).indicator hB
  set φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0 with hφ
  have hAF : ∀ y, A.indicator (fun y => ENNReal.ofReal (C * rexp (-(y 0 ^ 2 / (2 * c ^ 2))))) y
      = F (φ y) := by
    intro y
    have hmem : y ∈ A ↔ φ y ∈ B := by
      simp [hAdef, hBdef, hφ, MeasurableEquiv.piFinSuccAbove_apply, Fin.sum_univ_succ, Fin.tail]
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, hFdef, indicator_of_mem (hmem.1 hy)]
      simp [hφ, MeasurableEquiv.piFinSuccAbove_apply]
    · rw [indicator_of_notMem hy, hFdef, indicator_of_notMem (fun h => hy (hmem.2 h))]
  simp_rw [hAF]
  rw [(volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0).lintegral_comp_emb
    φ.measurableEmbedding F, Measure.volume_eq_prod, lintegral_prod F hF.aemeasurable]
  -- the slice at `x` is a ball of radius `x ρ` for `x > 0`, and null otherwise
  have hinner : ∀ x : ℝ, ∫⁻ z, F (x, z) = (Ioi (0 : ℝ)).indicator
      (fun x => ENNReal.ofReal (C * rexp (-(x ^ 2 / (2 * c ^ 2))))
        * (ENNReal.ofReal (x * ρ) ^ (n + 1)
          * ENNReal.ofReal (√π ^ (n + 1) / Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)))) x := by
    intro x
    set T := {z : Fin (n + 1) → ℝ | c * √(x ^ 2 + ∑ j, z j ^ 2) ≤ x} with hTdef
    have hT : MeasurableSet T := measurableSet_le (by fun_prop) measurable_const
    have hFx : (fun z => F (x, z))
        = T.indicator (fun _ => ENNReal.ofReal (C * rexp (-(x ^ 2 / (2 * c ^ 2))))) := by
      funext z
      simp only [hFdef, hBdef, hTdef, Set.indicator, Set.mem_ofPred_eq]
    rw [hFx, lintegral_indicator_const hT]
    by_cases hx : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
      congr 1
      have hset : T = {z : Fin (n + 1) → ℝ | ∑ j, z j ^ 2 ≤ (x * ρ) ^ 2} := by
        ext z
        simp only [hTdef, Set.mem_ofPred_eq]
        have hQ : 0 ≤ x ^ 2 + ∑ j, z j ^ 2 := by positivity
        have hxr : (x * ρ) ^ 2 = x ^ 2 * (1 - c ^ 2) / c ^ 2 := by
          rw [hρ, mul_pow, div_pow, Real.sq_sqrt h1c]
          ring
        rw [hxr, le_div_iff₀ hc2]
        constructor
        · intro h
          have h' : (c * √(x ^ 2 + ∑ j, z j ^ 2)) ^ 2 ≤ x ^ 2 :=
            pow_le_pow_left₀ (by positivity) h 2
          rw [mul_pow, Real.sq_sqrt hQ] at h'
          nlinarith
        · intro h
          have h' : (c * √(x ^ 2 + ∑ j, z j ^ 2)) ^ 2 ≤ x ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hQ]
            nlinarith
          exact (pow_le_pow_iff_left₀ (by positivity) hx.le (by norm_num)).1 h'
      rw [hset, volume_sum_sq_le (sq_nonneg _), Real.sqrt_sq (mul_nonneg hx.le hρ0)]
      simp only [Fintype.card_fin]
    · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
      have hsub : T ⊆ {z : Fin (n + 1) → ℝ | ∑ j, z j ^ 2 ≤ 0} := by
        intro z hz
        simp only [hTdef, Set.mem_ofPred_eq] at hz ⊢
        have h0 : 0 ≤ c * √(x ^ 2 + ∑ j, z j ^ 2) := by positivity
        have hx0 : x ≤ 0 := not_lt.1 hx
        have hsq : √(x ^ 2 + ∑ j, z j ^ 2) = 0 := by
          have : c * √(x ^ 2 + ∑ j, z j ^ 2) = 0 := le_antisymm (hz.trans hx0) h0
          rcases mul_eq_zero.1 this with h | h
          · exact absurd h hc0.ne'
          · exact h
        rw [Real.sqrt_eq_zero (by positivity)] at hsq
        nlinarith [sq_nonneg x]
      have hvol0 : volume {z : Fin (n + 1) → ℝ | ∑ j, z j ^ 2 ≤ 0} = 0 := by
        rw [volume_sum_sq_le le_rfl, Real.sqrt_zero, ENNReal.ofReal_zero, zero_pow (by simp),
          zero_mul]
      rw [measure_mono_null hsub hvol0, mul_zero]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioi]
  -- on `x > 0` the integrand is a constant times `x^(n+1) e^(-x²/(2c²))`
  set V : ℝ := √π ^ (n + 1) / Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) with hV
  have hG1 : 0 < Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hV0 : 0 ≤ V := by positivity
  have hK0 : 0 ≤ C * ρ ^ (n + 1) * V := by positivity
  have hcongr : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (C * rexp (-(x ^ 2 / (2 * c ^ 2))))
      * (ENNReal.ofReal (x * ρ) ^ (n + 1) * ENNReal.ofReal V)
      = ENNReal.ofReal (C * ρ ^ (n + 1) * V)
        * ENNReal.ofReal (x ^ (n + 1) * rexp (-(x ^ 2 / (2 * c ^ 2)))) := by
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [← ENNReal.ofReal_pow (mul_nonneg hx0 hρ0), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK0]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))]
  have hb : 0 < 1 / (2 * c ^ 2) := by positivity
  have hIint : IntegrableOn (fun x : ℝ => x ^ (n + 1) * rexp (-(x ^ 2 / (2 * c ^ 2)))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := ((n + 1 : ℕ) : ℝ))
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast]
    ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal hIint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
      have : 0 ≤ x := le_of_lt hx
      positivity)]
  have hI : ∫ x in Ioi (0 : ℝ), x ^ (n + 1) * rexp (-(x ^ 2 / (2 * c ^ 2)))
      = √2 ^ (n + 2) * c ^ (n + 2) * (1 / 2) * Gamma ((((n + 1 : ℕ) : ℝ) + 1) / 2) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((n + 1 : ℕ) : ℝ))
      two_pos (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) hb
    rw [one_div_two_mul_sq_rpow n hc0] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [Real.rpow_natCast, Real.rpow_two]
    ring_nf
  rw [hI, ← ENNReal.ofReal_mul hK0]
  congr 1
  have hg1 : (((n + 1 : ℕ) : ℝ) / 2 + 1) = ((n : ℝ) + 3) / 2 := by
    push_cast
    ring
  have hg2 : ((((n + 1 : ℕ) : ℝ) + 1) / 2) = ((n : ℝ) + 2) / 2 := by
    push_cast
    ring
  have hG3 : 0 < Gamma (((n : ℝ) + 3) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [hV, hC, hρ, hg1, hg2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) π]
  have hs2 : 0 < √2 := by positivity
  have hsπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  rw [div_pow, div_pow, one_pow, mul_pow]
  field_simp
  ring


/-- Caps two dimensions apart: for independent standard normal coordinates and `0 < c ≤ 1`, the cap
`c‖x‖ ≤ x₀` in `n + 4` dimensions has probability
`P_{n+2} - c (1 - c²)^((n+1)/2) Γ((n+2)/2) / (2 √π Γ((n+3)/2))`, with `P_{n+2}` the cap in `n + 2`
dimensions. -/
theorem stdGaussianPi_real_cap_add_two (n : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (Measure.pi fun _ : Fin (n + 2 + 2) => gaussianReal 0 1).real
        {x | c * √(∑ i, x i ^ 2) ≤ x 0}
      = (Measure.pi fun _ : Fin (n + 2) => gaussianReal 0 1).real
          {x | c * √(∑ i, x i ^ 2) ≤ x 0}
        - c * √(1 - c ^ 2) ^ (n + 1) * Gamma ((n + 2 : ℝ) / 2)
          / (2 * √π * Gamma ((n + 3 : ℝ) / 2)) := by
  classical
  set A := {y : Fin (n + 2) → ℝ | c * √(∑ i, y i ^ 2) ≤ y 0} with hAdef
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) (measurable_pi_apply 0)
  have hc2 : 0 < c ^ 2 := by positivity
  -- split `Fin (n + 2 + 2)` into the first `n + 2` coordinates and the last two
  set Ψ := (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 2 + 2) => ℝ)
    (finSumFinEquiv (m := n + 2) (n := 2))).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n + 2) ⊕ Fin 2 => ℝ)) with hΨ
  have hmp : MeasurePreserving Ψ (Measure.pi fun _ : Fin (n + 2 + 2) => gaussianReal 0 1)
      ((Measure.pi fun _ : Fin (n + 2) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)) :=
    (MeasurePreserving.symm _ (measurePreserving_piCongrLeft
      (fun _ : Fin (n + 2 + 2) => gaussianReal 0 1) finSumFinEquiv)).trans
      (measurePreserving_sumPiEquivProdPi (fun _ : Fin (n + 2) ⊕ Fin 2 => gaussianReal 0 1))
  set B := {p : (Fin (n + 2) → ℝ) × (Fin 2 → ℝ) |
    c * √(∑ i, p.1 i ^ 2 + (p.2 0 ^ 2 + p.2 1 ^ 2)) ≤ p.1 0} with hBdef
  have hB : MeasurableSet B := measurableSet_le (by fun_prop) (by fun_prop)
  have hkey : ∀ x : Fin (n + 2 + 2) → ℝ,
      Ψ x = (fun i => x (Fin.castAdd 2 i), fun j => x (Fin.natAdd (n + 2) j)) := by
    intro x
    rfl
  have hsum : ∀ x : Fin (n + 2 + 2) → ℝ, ∑ i, x i ^ 2
      = ∑ i : Fin (n + 2), x (Fin.castAdd 2 i) ^ 2
        + (x (Fin.natAdd (n + 2) 0) ^ 2 + x (Fin.natAdd (n + 2) 1) ^ 2) := by
    intro x
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
  have hset : {x : Fin (n + 2 + 2) → ℝ | c * √(∑ i, x i ^ 2) ≤ x 0} = Ψ ⁻¹' B := by
    ext x
    rw [Set.mem_preimage, hkey x]
    simp only [hBdef, Set.mem_ofPred_eq]
    rw [hsum]
    rfl
  rw [measureReal_def, hset, hmp.measure_preimage hB.nullMeasurableSet, Measure.prod_apply hB]
  -- the slice at `y` is a disk, whose probability the disk law gives
  have hslice : ∀ y : Fin (n + 2) → ℝ,
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) (Prod.mk y ⁻¹' B)
        = A.indicator (fun y => ENNReal.ofReal
            (1 - rexp (-((y 0 ^ 2 - c ^ 2 * ∑ i, y i ^ 2) / (2 * c ^ 2))))) y := by
    intro y
    have hS0 : 0 ≤ ∑ i, y i ^ 2 := by positivity
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      have hyA : c * √(∑ i, y i ^ 2) ≤ y 0 := hy
      have hy0 : 0 ≤ y 0 := le_trans (by positivity) hyA
      have hsq : c ^ 2 * ∑ i, y i ^ 2 ≤ y 0 ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hyA 2
        rwa [mul_pow, Real.sq_sqrt hS0] at this
      have hs0 : 0 ≤ (y 0 ^ 2 - c ^ 2 * ∑ i, y i ^ 2) / c ^ 2 := div_nonneg (by linarith) hc2.le
      have hset2 : Prod.mk y ⁻¹' B = MeasurableEquiv.finTwoArrow ⁻¹'
          {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ (y 0 ^ 2 - c ^ 2 * ∑ i, y i ^ 2) / c ^ 2} := by
        ext q
        simp only [hBdef, Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.finTwoArrow_apply]
        have hQ : 0 ≤ ∑ i, y i ^ 2 + (q 0 ^ 2 + q 1 ^ 2) := by positivity
        rw [le_div_iff₀ hc2]
        constructor
        · intro h
          have h' := pow_le_pow_left₀ (by positivity) h 2
          rw [mul_pow, Real.sq_sqrt hQ] at h'
          nlinarith
        · intro h
          have h' : (c * √(∑ i, y i ^ 2 + (q 0 ^ 2 + q 1 ^ 2))) ^ 2 ≤ y 0 ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hQ]
            nlinarith
          exact (pow_le_pow_iff_left₀ (by positivity) hy0 (by norm_num)).1 h'
      rw [hset2, (measurePreserving_finTwoArrow (gaussianReal 0 1)).measure_preimage
        (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet,
        gaussianReal_prod_sq_add_sq_le hs0]
      congr 3
      ring
    · rw [indicator_of_notMem hy]
      have hyA : y 0 < c * √(∑ i, y i ^ 2) := not_le.1 hy
      have hempty : Prod.mk y ⁻¹' B = ∅ := by
        ext q
        simp only [hBdef, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_le]
        have : c * √(∑ i, y i ^ 2) ≤ c * √(∑ i, y i ^ 2 + (q 0 ^ 2 + q 1 ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
            hc0.le
        linarith
      rw [hempty, measure_empty]
  simp_rw [hslice]
  -- with the linking integral, the two pieces add up to the cap in `n + 2` dimensions
  have hJ := lintegral_cap_exp_eq n hc0 hc1
  rw [← hAdef] at hJ
  have hfm : Measurable (A.indicator (fun y : Fin (n + 2) → ℝ => ENNReal.ofReal
      (1 - rexp (-((y 0 ^ 2 - c ^ 2 * ∑ i, y i ^ 2) / (2 * c ^ 2)))))) :=
    (Measurable.ennreal_ofReal (by fun_prop)).indicator hA
  have hsum : ∀ y : Fin (n + 2) → ℝ,
      A.indicator (fun y => ENNReal.ofReal
          (1 - rexp (-((y 0 ^ 2 - c ^ 2 * ∑ i, y i ^ 2) / (2 * c ^ 2))))) y
        + A.indicator (fun y => ENNReal.ofReal
          (rexp (-((y 0 ^ 2 - c ^ 2 * ∑ i, y i ^ 2) / (2 * c ^ 2))))) y
      = A.indicator 1 y := by
    intro y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem hy, Pi.one_apply]
      have hyA : c * √(∑ i, y i ^ 2) ≤ y 0 := hy
      have hS0 : 0 ≤ ∑ i, y i ^ 2 := by positivity
      have hsq : c ^ 2 * ∑ i, y i ^ 2 ≤ y 0 ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hyA 2
        rwa [mul_pow, Real.sq_sqrt hS0] at this
      have hexp : rexp (-((y 0 ^ 2 - c ^ 2 * ∑ i, y i ^ 2) / (2 * c ^ 2))) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact div_nonneg (by linarith) (by positivity)
      rw [← ENNReal.ofReal_add (by linarith) (Real.exp_pos _).le, sub_add_cancel,
        ENNReal.ofReal_one]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, indicator_of_notMem hy, add_zero]
  have htot := lintegral_add_left hfm (fun y => A.indicator (fun y => ENNReal.ofReal
    (rexp (-((y 0 ^ 2 - c ^ 2 * ∑ i, y i ^ 2) / (2 * c ^ 2))))) y)
    (μ := Measure.pi fun _ : Fin (n + 2) => gaussianReal 0 1)
  simp_rw [hsum] at htot
  rw [lintegral_indicator_one hA, hJ] at htot
  have hK0 : 0 ≤ c * √(1 - c ^ 2) ^ (n + 1) * Gamma ((n + 2 : ℝ) / 2)
      / (2 * √π * Gamma ((n + 3 : ℝ) / 2)) := by
    have h1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < (n + 2 : ℝ) / 2 by positivity)
    have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < (n + 3 : ℝ) / 2 by positivity)
    positivity
  have hne : ∫⁻ y, A.indicator (fun y => ENNReal.ofReal
      (1 - rexp (-((y 0 ^ 2 - c ^ 2 * ∑ i, y i ^ 2) / (2 * c ^ 2))))) y
      ∂(Measure.pi fun _ : Fin (n + 2) => gaussianReal 0 1) ≠ ⊤ :=
    (ENNReal.add_ne_top.1 (htot ▸ measure_ne_top _ _)).1
  rw [measureReal_def, htot, ENNReal.toReal_add hne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hK0]
  ring


/-- The cap in two dimensions: for independent standard normal `x₀, x₁` and `0 < c ≤ 1`,
`P(c‖x‖ ≤ x₀) = arccos c / π`. -/
theorem stdGaussianPi_fin_two_cap {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) {x | c * √(∑ i, x i ^ 2) ≤ x 0}
      = ENNReal.ofReal (arccos c / π) := by
  set S := {p : ℝ × ℝ | c * √(p.1 ^ 2 + p.2 ^ 2) ≤ p.1} with hSdef
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_fst
  have hset : {x : Fin 2 → ℝ | c * √(∑ i, x i ^ 2) ≤ x 0}
      = MeasurableEquiv.finTwoArrow ⁻¹' S := by
    ext x
    simp [hSdef, Fin.sum_univ_two, MeasurableEquiv.finTwoArrow_apply]
  have ha0 : 0 ≤ arccos c := Real.arccos_nonneg c
  have haπ : arccos c < π := lt_of_lt_of_le (Real.arccos_lt_pi_div_two.2 hc0)
    (by linarith [Real.pi_pos])
  have hcone := gaussianReal_prod_cone hS (measurableSet_Icc (a := -arccos c) (b := arccos c))
    (fun r hr θ hθ => by
      simp only [hSdef, Set.mem_ofPred_eq]
      have hn : √((r * cos θ) ^ 2 + (r * sin θ) ^ 2) = r := by
        rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]
      rw [hn, mul_comm c r, mul_le_mul_iff_right₀ hr]
      exact le_cos_iff_mem_Icc_arccos hc0 hc1 hθ)
  rw [hset, (measurePreserving_finTwoArrow (gaussianReal 0 1)).measure_preimage
    hS.nullMeasurableSet, hcone,
    Set.inter_eq_left.2 (Set.Icc_subset_Ioo (by linarith) haπ), Real.volume_Icc,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp
  ring


/-- Caps in odd dimension `2m + 3`: for independent standard normal coordinates and `0 < c ≤ 1`,
`P(c‖x‖ ≤ x₀) = 1/2 - (c/2) ∑_{j ≤ m} C(2j, j)/4^j · (1 - c²)^j`. -/
theorem stdGaussianPi_real_fin_odd_cap (m : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (Measure.pi fun _ : Fin (2 * m + 3) => gaussianReal 0 1).real
        {x | c * √(∑ i, x i ^ 2) ≤ x 0}
      = 1 / 2 - c / 2 * ∑ j ∈ Finset.range (m + 1),
          (j.centralBinom : ℝ) / 4 ^ j * (1 - c ^ 2) ^ j := by
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  induction m with
  | zero =>
    change (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).real {x | c * √(∑ i, x i ^ 2) ≤ x 0} = _
    rw [measureReal_def, stdGaussianPi_fin_three_cap hc0 hc1, ENNReal.toReal_ofReal (by linarith)]
    simp
    ring
  | succ m ih =>
    have h : (Measure.pi fun _ : Fin (2 * (m + 1) + 3) => gaussianReal 0 1).real
          {x | c * √(∑ i, x i ^ 2) ≤ x 0}
        = (Measure.pi fun _ : Fin (2 * m + 3) => gaussianReal 0 1).real
            {x | c * √(∑ i, x i ^ 2) ≤ x 0}
          - c * √(1 - c ^ 2) ^ (2 * m + 1 + 1) * Gamma ((((2 * m + 1 : ℕ) : ℝ) + 2) / 2)
            / (2 * √π * Gamma ((((2 * m + 1 : ℕ) : ℝ) + 3) / 2)) :=
      stdGaussianPi_real_cap_add_two (2 * m + 1) hc0 hc1
    have hg1 : (((2 * m + 1 : ℕ) : ℝ) + 2) / 2 = ((m + 1 : ℕ) : ℝ) + 1 / 2 := by
      push_cast
      ring
    have hg2 : (((2 * m + 1 : ℕ) : ℝ) + 3) / 2 = ((m + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    have hG : 0 < Gamma (((m + 1 : ℕ) : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hratio := Gamma_add_half_div_Gamma_add_one (m + 1)
    have hΓ : Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2)
        = √π * (m + 1).centralBinom / 4 ^ (m + 1) * Gamma (((m + 1 : ℕ) : ℝ) + 1) := by
      rw [← hratio]
      field_simp
    have hpow : √(1 - c ^ 2) ^ (2 * m + 1 + 1) = (1 - c ^ 2) ^ (m + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, Real.sq_sqrt h1c]
    rw [h, ih, hg1, hg2, hΓ, hpow, Finset.sum_range_succ _ (m + 1)]
    have hsπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    field_simp
    ring


/-- Caps in even dimension `2m + 2`: for independent standard normal coordinates and `0 < c ≤ 1`,
`P(c‖x‖ ≤ x₀) = arccos c / π - (c/π) ∑_{j < m} 4^j / ((2j + 1) C(2j, j)) · (1 - c²)^(j + 1/2)`. -/
theorem stdGaussianPi_real_fin_even_cap (m : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (Measure.pi fun _ : Fin (2 * m + 2) => gaussianReal 0 1).real
        {x | c * √(∑ i, x i ^ 2) ≤ x 0}
      = arccos c / π - c / π * ∑ j ∈ Finset.range m,
          (4 : ℝ) ^ j / ((2 * j + 1) * j.centralBinom) * √(1 - c ^ 2) ^ (2 * j + 1) := by
  induction m with
  | zero =>
    change (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).real {x | c * √(∑ i, x i ^ 2) ≤ x 0} = _
    rw [measureReal_def, stdGaussianPi_fin_two_cap hc0 hc1,
      ENNReal.toReal_ofReal (div_nonneg (Real.arccos_nonneg c) Real.pi_pos.le)]
    simp
  | succ m ih =>
    have h : (Measure.pi fun _ : Fin (2 * (m + 1) + 2) => gaussianReal 0 1).real
          {x | c * √(∑ i, x i ^ 2) ≤ x 0}
        = (Measure.pi fun _ : Fin (2 * m + 2) => gaussianReal 0 1).real
            {x | c * √(∑ i, x i ^ 2) ≤ x 0}
          - c * √(1 - c ^ 2) ^ (2 * m + 1) * Gamma ((((2 * m : ℕ) : ℝ) + 2) / 2)
            / (2 * √π * Gamma ((((2 * m : ℕ) : ℝ) + 3) / 2)) :=
      stdGaussianPi_real_cap_add_two (2 * m) hc0 hc1
    have hg1 : (((2 * m : ℕ) : ℝ) + 2) / 2 = (m : ℝ) + 1 := by
      push_cast
      ring
    have hg2 : (((2 * m : ℕ) : ℝ) + 3) / 2 = ((m : ℝ) + 1 / 2) + 1 := by
      push_cast
      ring
    have hG : 0 < Gamma ((m : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hΓ : Gamma ((m : ℝ) + 1 / 2) = √π * m.centralBinom / 4 ^ m * Gamma ((m : ℝ) + 1) := by
      rw [← Gamma_add_half_div_Gamma_add_one m]
      field_simp
    have hcb : (0 : ℝ) < m.centralBinom := by exact_mod_cast Nat.centralBinom_pos m
    rw [h, ih, hg1, hg2, Real.Gamma_add_one (s := (m : ℝ) + 1 / 2) (by positivity), hΓ,
      Finset.sum_range_succ _ m]
    set q := √π with hq
    have hq0 : 0 < q := Real.sqrt_pos.2 Real.pi_pos
    have hqq : q ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    rw [← hqq]
    field_simp
    ring


/-- A cap has the same probability around every unit vector: for independent standard normal
coordinates and `∑ uᵢ² = 1`, `P(c‖x‖ ≤ u·x) = P(c‖x‖ ≤ x₀)`, for every `c`. -/
theorem stdGaussianPi_cap_unit_eq (n : ℕ) {u : Fin (n + 1) → ℝ} (hu : ∑ i, u i ^ 2 = 1) (c : ℝ) :
    (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1)
        {x | c * √(∑ i, x i ^ 2) ≤ ∑ i, u i * x i}
      = (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) {x | c * √(∑ i, x i ^ 2) ≤ x 0} := by
  classical
  have hv : Orthonormal ℝ
      (({0} : Set (Fin (n + 1))).domRestrict
        (fun _ : Fin (n + 1) => (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (n + 1))))) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [mem_singleton_iff] at hi hj
    subst hi
    subst hj
    simp only [Set.domRestrict, ite_true]
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, star_trivial]
    rw [← hu]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = WithLp.toLp 2 u := hb 0 (Set.mem_singleton 0)
  set e : Fin (n + 1) → Fin (n + 1) → ℝ := fun j i => (b j).ofLp i with he
  have horth : ∀ j k, ∑ i, e j i * e k i = if j = k then 1 else 0 := by
    intro j k
    have h := orthonormal_iff_ite.1 b.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [dotProduct, star_trivial] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by simp only [he]; ring
  set L : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x j => ∑ i, e j i * x i with hL
  have hLm : Measurable L := measurable_pi_iff.2 fun j =>
    Finset.measurable_sum _ fun i _ => (measurable_const_mul _).comp (measurable_pi_apply i)
  have hmap := stdGaussianPi_map_orthonormal e horth
  have hLinner : ∀ x j, L x j
      = ⟪b j, (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ := by
    intro x j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, hL, he]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpars : ∀ x : Fin (n + 1) → ℝ, ∑ j, L x j ^ 2 = ∑ i, x i ^ 2 := by
    intro x
    have h := b.sum_inner_mul_inner (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (n + 1)))
      (WithLp.toLp 2 x)
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hLinner, real_inner_comm (b j), sq]
  have hL0 : ∀ x, L x 0 = ∑ i, u i * x i := by
    intro x
    simp only [hL, he, hb0, WithLp.ofLp_toLp]
  set T := {y : Fin (n + 1) → ℝ | c * √(∑ i, y i ^ 2) ≤ y 0} with hTdef
  have hT : MeasurableSet T := measurableSet_le (by fun_prop) (measurable_pi_apply 0)
  have hset : {x : Fin (n + 1) → ℝ | c * √(∑ i, x i ^ 2) ≤ ∑ i, u i * x i} = L ⁻¹' T := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hTdef, hpars, hL0]
  rw [hset, ← Measure.map_apply hLm hT, hmap]


/-- The cap in ten dimensions, written out: for independent standard normal coordinates,
`0 < c ≤ 1` and `s = 1 - c²`,
`P(c‖x‖ ≤ x₀) = arccos c / π - (c/π) (√s + (2/3) s√s + (8/15) s²√s + (16/35) s³√s)`. -/
theorem stdGaussianPi_real_fin_ten_cap {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (Measure.pi fun _ : Fin 10 => gaussianReal 0 1).real {x | c * √(∑ i, x i ^ 2) ≤ x 0}
      = arccos c / π - c / π * (√(1 - c ^ 2) + 2 / 3 * (1 - c ^ 2) * √(1 - c ^ 2)
          + 8 / 15 * (1 - c ^ 2) ^ 2 * √(1 - c ^ 2)
          + 16 / 35 * (1 - c ^ 2) ^ 3 * √(1 - c ^ 2)) := by
  have h : (Measure.pi fun _ : Fin 10 => gaussianReal 0 1).real {x | c * √(∑ i, x i ^ 2) ≤ x 0}
      = arccos c / π - c / π * ∑ j ∈ Finset.range 4,
          (4 : ℝ) ^ j / ((2 * j + 1) * j.centralBinom) * √(1 - c ^ 2) ^ (2 * j + 1) :=
    stdGaussianPi_real_fin_even_cap 4 hc0 hc1
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hs : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : (Nat.centralBinom 0 : ℝ) = 1 := by exact_mod_cast (by decide : Nat.centralBinom 0 = 1)
  have h1 : (Nat.centralBinom 1 : ℝ) = 2 := by exact_mod_cast (by decide : Nat.centralBinom 1 = 2)
  have h2 : (Nat.centralBinom 2 : ℝ) = 6 := by exact_mod_cast (by decide : Nat.centralBinom 2 = 6)
  have h3 : (Nat.centralBinom 3 : ℝ) = 20 := by
    exact_mod_cast (by decide : Nat.centralBinom 3 = 20)
  rw [h0, h1, h2, h3]
  push_cast
  set t := √(1 - c ^ 2) with ht
  have hts : t ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c
  rw [← hts]
  ring

end MechLib
