import MechLib.NormalDensity
import MechLib.ChiSquare

/-!
# Thin slabs and near ties under normal inputs

For independent standard normal inputs `x : ι → ℝ`, the inputs close to a hyperplane are few:
that is where a proof about a network usually fails (near a threshold of a unit, or near a tie
of the label).

* A thin slab: `P(|∑ w i x i - b| ≤ t) ≤ 2t / (‖w‖ √(2π))` for `w ≠ 0`
  (`stdGaussianPi_real_abs_sub_le`), with `‖w‖ = √(∑ w i²)`.
* A finite union of slabs, by the union bound (`stdGaussianPi_real_exists_slab_le`).
* Near ties: for a set `s` of pairs of different positions,
  `P(some (i, j) ∈ s has |x i - x j| ≤ t) ≤ |s| t / √π` (`stdGaussianPi_real_exists_close_le`).
* Both relative to the size of the input, with the chi-square tail (`MechLib.ChiSquare`) for
  `‖x‖² ≥ n s`, `s ≥ 1`: `P(|w·x| ≤ t ‖x‖) ≤ 2t √(n s) / (‖w‖ √(2π)) + (√(s exp (1 - s)))ⁿ`
  (`stdGaussianPi_real_abs_le_mul_norm_le`) and the same for near ties
  (`stdGaussianPi_real_exists_close_mul_norm_le`).
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι]

/-- A thin slab has small probability: for standard normal inputs, `w ≠ 0` and `t ≥ 0`,
`P(|∑ w i x i - b| ≤ t) ≤ 2t / (√(∑ w i²) √(2π))`. -/
theorem stdGaussianPi_real_abs_sub_le {w : ι → ℝ} (hw : w ≠ 0) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | |∑ i, w i * x i - b| ≤ t}
      ≤ 2 * t / (√(∑ i, w i ^ 2) * √(2 * π)) := by
  set γ := Measure.pi fun _ : ι => gaussianReal 0 1 with hγ
  set σ := √(∑ i, w i ^ 2) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _)
    (sum_sq_ne_zero_of_ne_zero hw).symm)
  have hs : Measurable (fun x : ι → ℝ => ∑ i, w i * x i) :=
    Finset.measurable_sum _ fun i _ => (measurable_const_mul _).comp (measurable_pi_apply i)
  set S1 := {x : ι → ℝ | ∑ i, w i * x i ≤ b + t} with hS1
  set S0 := {x : ι → ℝ | ∑ i, w i * x i ≤ b - t} with hS0
  set H := {x : ι → ℝ | ∑ i, w i * x i = b - t} with hH
  have hS0m : MeasurableSet S0 := measurableSet_le hs measurable_const
  have hsub : S0 ⊆ S1 := fun x hx => by
    simp only [hS0, hS1, mem_ofPred_eq] at hx ⊢
    linarith
  have hslab : {x : ι → ℝ | |∑ i, w i * x i - b| ≤ t} ⊆ (S1 \ S0) ∪ H := by
    intro x hx
    simp only [hS0, hS1, hH, mem_union, mem_sdiff, mem_ofPred_eq, not_le, abs_le] at hx ⊢
    rcases (show b - t ≤ ∑ i, w i * x i by linarith [hx.1]).lt_or_eq with h | h
    · exact Or.inl ⟨by linarith [hx.2], h⟩
    · exact Or.inr h.symm
  have hH0 : γ.real H = 0 := by
    rw [measureReal_def, stdGaussianPi_sum_mul_eq hw (b - t), ENNReal.toReal_zero]
  calc γ.real {x : ι → ℝ | |∑ i, w i * x i - b| ≤ t}
      ≤ γ.real ((S1 \ S0) ∪ H) := measureReal_mono hslab
    _ ≤ γ.real (S1 \ S0) + γ.real H := measureReal_union_le _ _
    _ = normalCdf ((b + t) / σ) - normalCdf ((b - t) / σ) := by
        rw [hH0, add_zero, measureReal_sdiff hsub hS0m, stdGaussianPi_real_sum_mul_le hw (b + t),
          stdGaussianPi_real_sum_mul_le hw (b - t)]
    _ ≤ ((b + t) / σ - (b - t) / σ) / √(2 * π) :=
        normalCdf_sub_le (div_le_div_of_nonneg_right (by linarith) hσ0.le)
    _ = 2 * t / (σ * √(2 * π)) := by
        field_simp
        ring

variable {n : ℕ}

/-- A finite union of thin slabs: for standard normal inputs and nonzero `w k`,
`P(∃ k ∈ s, |∑ w k i x i - b k| ≤ t k) ≤ ∑ k ∈ s, 2 t k / (√(∑ w k i²) √(2π))`. -/
theorem stdGaussianPi_real_exists_slab_le {κ : Type*} (s : Finset κ)
    {w : κ → ι → ℝ} (hw : ∀ k ∈ s, w k ≠ 0) (b t : κ → ℝ) (ht : ∀ k ∈ s, 0 ≤ t k) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | ∃ k ∈ s, |∑ i, w k i * x i - b k| ≤ t k}
      ≤ ∑ k ∈ s, 2 * t k / (√(∑ i, w k i ^ 2) * √(2 * π)) := by
  have e : {x : ι → ℝ | ∃ k ∈ s, |∑ i, w k i * x i - b k| ≤ t k}
      = ⋃ k ∈ s, {x : ι → ℝ | |∑ i, w k i * x i - b k| ≤ t k} := by
    ext x
    simp
  rw [e]
  refine (measureReal_biUnion_finset_le s _).trans (Finset.sum_le_sum fun k hk => ?_)
  exact stdGaussianPi_real_abs_sub_le (hw k hk) (b k) (ht k hk)

/-- Near ties are rare: for independent standard normal numbers and a finite set `s` of pairs of
different positions, `P(some pair (i, j) ∈ s has |x i - x j| ≤ t) ≤ |s| t / √π`. -/
theorem stdGaussianPi_real_exists_close_le (s : Finset (Fin n × Fin n))
    (hs : ∀ p ∈ s, p.1 ≠ p.2) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real {x | ∃ p ∈ s, |x p.1 - x p.2| ≤ t}
      ≤ s.card * (t / √π) := by
  classical
  set w : Fin n × Fin n → Fin n → ℝ := fun p => Pi.single p.1 1 - Pi.single p.2 1 with hw
  have hsum : ∀ p ∈ s, ∀ x : Fin n → ℝ, ∑ k, w p k * x k = x p.1 - x p.2 := by
    intro p _ x
    simp [hw, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have hsq : ∀ p ∈ s, ∑ k, w p k ^ 2 = 2 := by
    intro p hp
    have hne := hs p hp
    have : ∀ k, w p k ^ 2 = (if k = p.1 then 1 else 0) + (if k = p.2 then 1 else 0) := by
      intro k
      simp only [hw, Pi.sub_apply, Pi.single_apply]
      by_cases h1 : k = p.1 <;> by_cases h2 : k = p.2
      · exact absurd (h1.symm.trans h2) hne
      · simp [h1, hne]
      · simp [h2, Ne.symm hne]
      · simp [h1, h2]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  have hw0 : ∀ p ∈ s, w p ≠ 0 := by
    intro p hp h0
    have := hsq p hp
    rw [h0] at this
    simp at this
  have e : {x : Fin n → ℝ | ∃ p ∈ s, |x p.1 - x p.2| ≤ t}
      = {x : Fin n → ℝ | ∃ p ∈ s, |∑ k, w p k * x k - 0| ≤ t} := by
    ext x
    simp only [mem_ofPred_eq, sub_zero]
    constructor
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, by rw [hsum p hp x]; exact h⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, by rw [← hsum p hp x]; exact h⟩
  rw [e]
  refine (stdGaussianPi_real_exists_slab_le s hw0 (fun _ => 0) (fun _ => t) fun _ _ => ht).trans ?_
  have hterm : ∀ p ∈ s, 2 * t / (√(∑ k, w p k ^ 2) * √(2 * π)) = t / √π := by
    intro p hp
    rw [hsq p hp, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * (2 * π) = 2 ^ 2 * π by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- A slab relative to the size of the input: for `w ≠ 0`, `t ≥ 0` and `s ≥ 1`,
`P(|w·x| ≤ t ‖x‖) ≤ 2 t √(n s) / (‖w‖ √(2π)) + (√(s exp (1 - s)))ⁿ` with `n = card ι`. -/
theorem stdGaussianPi_real_abs_le_mul_norm_le {w : ι → ℝ} (hw : w ≠ 0) {t s : ℝ} (ht : 0 ≤ t)
    (hs : 1 ≤ s) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | |∑ i, w i * x i| ≤ t * √(∑ i, x i ^ 2)}
      ≤ 2 * (t * √((Fintype.card ι : ℝ) * s)) / (√(∑ i, w i ^ 2) * √(2 * π))
        + (√(s * rexp (1 - s))) ^ Fintype.card ι := by
  set r := √((Fintype.card ι : ℝ) * s) with hr
  have hsub : {x : ι → ℝ | |∑ i, w i * x i| ≤ t * √(∑ i, x i ^ 2)} ⊆
      {x | |∑ i, w i * x i - 0| ≤ t * r} ∪ {x | (Fintype.card ι : ℝ) * s ≤ ∑ i, x i ^ 2} := by
    intro x hx
    have hx' : |∑ i, w i * x i| ≤ t * √(∑ i, x i ^ 2) := hx
    by_cases h : (Fintype.card ι : ℝ) * s ≤ ∑ i, x i ^ 2
    · exact Or.inr h
    · left
      push Not at h
      have hle : √(∑ i, x i ^ 2) ≤ r := Real.sqrt_le_sqrt h.le
      change |∑ i, w i * x i - 0| ≤ t * r
      rw [sub_zero]
      exact hx'.trans (mul_le_mul_of_nonneg_left hle ht)
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add (stdGaussianPi_real_abs_sub_le hw 0 (by positivity))
        (stdGaussianPi_real_sum_sq_ge_le hs)

/-- Near ties relative to the size of the input: for a set `S` of pairs of different positions,
`t ≥ 0` and `s ≥ 1`,
`P(some (i, j) ∈ S has |x i - x j| ≤ t ‖x‖) ≤ |S| t √(n s) / √π + (√(s exp (1 - s)))ⁿ`. -/
theorem stdGaussianPi_real_exists_close_mul_norm_le (S : Finset (Fin n × Fin n))
    (hS : ∀ p ∈ S, p.1 ≠ p.2) {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
        {x | ∃ p ∈ S, |x p.1 - x p.2| ≤ t * √(∑ i, x i ^ 2)}
      ≤ S.card * (t * √((n : ℝ) * s) / √π) + (√(s * rexp (1 - s))) ^ n := by
  set r := √((n : ℝ) * s) with hr
  have hsub : {x : Fin n → ℝ | ∃ p ∈ S, |x p.1 - x p.2| ≤ t * √(∑ i, x i ^ 2)} ⊆
      {x | ∃ p ∈ S, |x p.1 - x p.2| ≤ t * r} ∪
        {x | ((Fintype.card (Fin n) : ℕ) : ℝ) * s ≤ ∑ i, x i ^ 2} := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := hx
    by_cases h : ((Fintype.card (Fin n) : ℕ) : ℝ) * s ≤ ∑ i, x i ^ 2
    · exact Or.inr h
    · left
      push Not at h
      rw [Fintype.card_fin] at h
      have hle : √(∑ i, x i ^ 2) ≤ r := Real.sqrt_le_sqrt h.le
      exact ⟨p, hp, hpx.trans (mul_le_mul_of_nonneg_left hle ht)⟩
  have h2 := stdGaussianPi_real_sum_sq_ge_le (ι := Fin n) hs
  rw [Fintype.card_fin] at h2
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by
      rw [Fintype.card_fin]
      exact add_le_add (stdGaussianPi_real_exists_close_le S hS (by positivity)) h2

end MechLib
