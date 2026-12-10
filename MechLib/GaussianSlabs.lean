import MechLib.NormalDensity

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

end MechLib
