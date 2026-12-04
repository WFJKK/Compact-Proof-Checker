import MechLib.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Which arrangement makes a weighted average largest

Positions `k` in a finite set carry positive weights `p k` (for a softmax over positions these
are the exponentials of the position scores), and each position holds a value.

* Swapping the values of two positions: `sum_mul_swap_sub` gives the change of the weighted sum,
  `(p i - p j) * (v j - v i)`, and `sum_mul_le_sum_mul_swap` says the sum does not go down when
  the larger value moves to the larger weight. The total weight is unchanged, so the same holds
  for the weighted average. (The general statement for any reordering is Mathlib's rearrangement
  inequality, `MonovaryOn.sum_smul_comp_perm_le_sum_smul`.)
* Two kinds of items: if the positions in `A` hold items with multiplier `q₁` and value `v₁` and
  the others hold items with multiplier `q₂` and value `v₂`, the weighted average is
  `(a * v₁ + b * v₂) / (a + b)` with `a = q₁ * ∑ k ∈ A, p k` and `b = q₂ * ∑ k ∉ A, p k`. It
  equals `v₂ + (v₁ - v₂) * a / (a + b)` (`twoPointAverage_eq`) and goes up when `a` goes up and
  `b` goes down, if `v₂ ≤ v₁` (`twoPointAverage_le_of_shift`).
* Among sets of positions of one size, the total weight is largest on a set that holds every
  position above a threshold (`sum_le_sum_of_threshold`) and smallest on a set that holds every
  position below one (`sum_ge_sum_of_threshold`). So the average of two kinds of items is extreme
  when the items of the first kind sit on the heaviest or on the lightest positions
  (`twoKindAverage_le_of_threshold`).
-/

namespace MechLib

open Finset

variable {ι : Type*}

/-- The change of a weighted sum when the values of positions `i` and `j` are swapped. -/
theorem sum_mul_swap_sub [DecidableEq ι] {s : Finset ι} (p v : ι → ℝ) {i j : ι} (hi : i ∈ s)
    (hj : j ∈ s) :
    ∑ k ∈ s, p k * v (Equiv.swap i j k) - ∑ k ∈ s, p k * v k = (p i - p j) * (v j - v i) := by
  by_cases hij : i = j
  · subst hij
    simp
  · rw [← Finset.sum_sub_distrib]
    have hsub : ({i, j} : Finset ι) ⊆ s := by
      intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hi
      · rw [Finset.mem_singleton.1 hk]; exact hj
    have hzero : ∀ k ∈ s, k ∉ ({i, j} : Finset ι) →
        p k * v (Equiv.swap i j k) - p k * v k = 0 := by
      intro k _ hk
      have hki : k ≠ i := fun e => hk (by rw [e]; exact Finset.mem_insert_self _ _)
      have hkj : k ≠ j := fun e => hk (by rw [e]; simp)
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj, sub_self]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hij, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    ring

/-- A weighted sum does not go down when the larger of two values moves to the larger weight. -/
theorem sum_mul_le_sum_mul_swap [DecidableEq ι] {s : Finset ι} {p v : ι → ℝ} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hp : p j ≤ p i) (hv : v i ≤ v j) :
    ∑ k ∈ s, p k * v k ≤ ∑ k ∈ s, p k * v (Equiv.swap i j k) := by
  have h := sum_mul_swap_sub p v hi hj
  have := mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hv)
  linarith

/-- The average of two values with weights `a` and `b`, written from the second value. -/
theorem twoPointAverage_eq {a b v₁ v₂ : ℝ} (hpos : 0 < a + b) :
    (a * v₁ + b * v₂) / (a + b) = v₂ + (v₁ - v₂) * (a / (a + b)) := by
  field_simp
  ring

/-- The average of two values goes up when weight moves to the larger value: `a ≤ a'` on the
larger value `v₁`, `b' ≤ b` on the smaller value `v₂`. -/
theorem twoPointAverage_le_of_shift {a a' b b' v₁ v₂ : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b')
    (haa : a ≤ a') (hbb : b' ≤ b) (hpos : 0 < a + b) (hpos' : 0 < a' + b') (hv : v₂ ≤ v₁) :
    (a * v₁ + b * v₂) / (a + b) ≤ (a' * v₁ + b' * v₂) / (a' + b') := by
  rw [div_le_div_iff₀ hpos hpos']
  have h : a * b' ≤ a' * b := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 h)]

/-- Among sets of positions of the same size, the total weight is largest on a set `T` that holds
every position of weight above a threshold `c`: `c ≤ p i` on `T` and `p j ≤ c` off it. -/
theorem sum_le_sum_of_threshold {s A T : Finset ι} {p : ι → ℝ} {c : ℝ}
    (hA : A ⊆ s) (hcard : A.card = T.card) (hT : ∀ i ∈ T, c ≤ p i)
    (hout : ∀ j ∈ s, j ∉ T → p j ≤ c) : ∑ i ∈ A, p i ≤ ∑ i ∈ T, p i := by
  classical
  have h1 : ∑ i ∈ A \ T, p i ≤ (A \ T).card • c :=
    Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      hout j (hA (Finset.mem_sdiff.1 hj).1) (Finset.mem_sdiff.1 hj).2
  have h2 : (T \ A).card • c ≤ ∑ i ∈ T \ A, p i :=
    Finset.card_nsmul_le_sum _ _ _ fun i hi => hT i (Finset.mem_sdiff.1 hi).1
  have hc : (A \ T).card = (T \ A).card := by
    have e1 := Finset.card_sdiff_add_card_inter A T
    have e2 := Finset.card_sdiff_add_card_inter T A
    rw [Finset.inter_comm] at e2
    omega
  have eA : ∑ i ∈ A \ T, p i + ∑ i ∈ A ∩ T, p i = ∑ i ∈ A, p i := by
    have := Finset.sum_sdiff (f := p) (Finset.inter_subset_left : A ∩ T ⊆ A)
    rwa [Finset.sdiff_inter_self_left] at this
  have eT : ∑ i ∈ T \ A, p i + ∑ i ∈ A ∩ T, p i = ∑ i ∈ T, p i := by
    have := Finset.sum_sdiff (f := p) (Finset.inter_subset_right : A ∩ T ⊆ T)
    rwa [Finset.inter_comm, Finset.sdiff_inter_self_left, Finset.inter_comm] at this
  rw [nsmul_eq_mul] at h1 h2
  rw [hc] at h1
  linarith

/-- Among sets of positions of the same size, the total weight is smallest on a set `T` that holds
every position of weight below a threshold `c`. -/
theorem sum_ge_sum_of_threshold {s A T : Finset ι} {p : ι → ℝ} {c : ℝ}
    (hA : A ⊆ s) (hcard : A.card = T.card) (hT : ∀ i ∈ T, p i ≤ c)
    (hout : ∀ j ∈ s, j ∉ T → c ≤ p j) : ∑ i ∈ T, p i ≤ ∑ i ∈ A, p i := by
  have h := sum_le_sum_of_threshold (p := fun i => -p i) (c := -c) hA hcard
    (fun i hi => neg_le_neg (hT i hi)) (fun j hj hjT => neg_le_neg (hout j hj hjT))
  simp only [Finset.sum_neg_distrib] at h
  linarith

/-- Two kinds of items on weighted positions. The positions in `A` hold items with multiplier
`q₁` and value `v₁`, the other positions of `s` items with multiplier `q₂` and value `v₂ ≤ v₁`.
Among all `A` of one size, the weighted average is largest when `A` is a set `T` that holds every
position of weight above a threshold. -/
theorem twoKindAverage_le_of_threshold [DecidableEq ι] {s A T : Finset ι} {p : ι → ℝ}
    {c q₁ q₂ v₁ v₂ : ℝ} (hp : ∀ i ∈ s, 0 < p i) (hs : s.Nonempty) (hA : A ⊆ s) (hTs : T ⊆ s)
    (hcard : A.card = T.card) (hT : ∀ i ∈ T, c ≤ p i) (hout : ∀ j ∈ s, j ∉ T → p j ≤ c)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hv : v₂ ≤ v₁) :
    (q₁ * (∑ i ∈ A, p i) * v₁ + q₂ * (∑ i ∈ s \ A, p i) * v₂)
        / (q₁ * ∑ i ∈ A, p i + q₂ * ∑ i ∈ s \ A, p i)
      ≤ (q₁ * (∑ i ∈ T, p i) * v₁ + q₂ * (∑ i ∈ s \ T, p i) * v₂)
        / (q₁ * ∑ i ∈ T, p i + q₂ * ∑ i ∈ s \ T, p i) := by
  have hle := sum_le_sum_of_threshold hA hcard hT hout
  have eA := Finset.sum_sdiff (f := p) hA
  have eT := Finset.sum_sdiff (f := p) hTs
  have hpos : 0 < ∑ i ∈ s, p i := Finset.sum_pos hp hs
  have nA : 0 ≤ ∑ i ∈ A, p i := Finset.sum_nonneg fun i hi => (hp i (hA hi)).le
  have nT : 0 ≤ ∑ i ∈ T, p i := Finset.sum_nonneg fun i hi => (hp i (hTs hi)).le
  have nA' : 0 ≤ ∑ i ∈ s \ A, p i :=
    Finset.sum_nonneg fun i hi => (hp i (Finset.mem_sdiff.1 hi).1).le
  have nT' : 0 ≤ ∑ i ∈ s \ T, p i :=
    Finset.sum_nonneg fun i hi => (hp i (Finset.mem_sdiff.1 hi).1).le
  have dA : 0 < q₁ * ∑ i ∈ A, p i + q₂ * ∑ i ∈ s \ A, p i := by
    rcases lt_or_eq_of_le nA with h | h
    · have := mul_pos hq₁ h
      have := mul_nonneg hq₂.le nA'
      linarith
    · have h' : 0 < ∑ i ∈ s \ A, p i := by linarith
      have := mul_pos hq₂ h'
      have := mul_nonneg hq₁.le nA
      linarith
  have dT : 0 < q₁ * ∑ i ∈ T, p i + q₂ * ∑ i ∈ s \ T, p i := by
    rcases lt_or_eq_of_le nT with h | h
    · have := mul_pos hq₁ h
      have := mul_nonneg hq₂.le nT'
      linarith
    · have h' : 0 < ∑ i ∈ s \ T, p i := by linarith
      have := mul_pos hq₂ h'
      have := mul_nonneg hq₁.le nT
      linarith
  have key := twoPointAverage_le_of_shift (v₁ := v₁) (v₂ := v₂)
    (mul_nonneg hq₁.le nA) (mul_nonneg hq₂.le nT')
    (mul_le_mul_of_nonneg_left hle hq₁.le)
    (mul_le_mul_of_nonneg_left (by linarith : ∑ i ∈ s \ T, p i ≤ ∑ i ∈ s \ A, p i) hq₂.le)
    dA dT hv
  exact key

end MechLib
