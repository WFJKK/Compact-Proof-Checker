import MechLib.Basic

/-!
# Weighted sums and weighted averages

For weights `w i ≥ 0` on a finite set `s` and real values `v i`:

* a weighted sum lies between the total weight times the least value and times the greatest
  value (`mul_le_weightedSum`, `weightedSum_le_mul`);
* when the weights sum to 1, the weighted average lies between the least and the greatest value
  (`le_weightedAverage`, `weightedAverage_le`);
* two weightings of the same values differ by at most the spread of the values
  (`weightedAverage_sub_le`);
* when one index carries weight at least `p`, the average is at least `p * a + (1 - p) * b`,
  where `a` bounds that index's value from below and `b` every value
  (`weightedAverage_ge_of_weight`), and at most the mirrored bound
  (`weightedAverage_le_of_weight`);
* moving weight from a smaller value to a larger one does not lower the sum
  (`weightedSum_le_of_transfer`).

Nothing here is about a network: `w` is any nonnegative weighting.
-/

namespace MechLib

open Finset

variable {ι : Type*} {s : Finset ι} {w w' v : ι → ℝ} {m M : ℝ}

/-- A weighted sum is at most the total weight times a bound on the values. -/
theorem weightedSum_le_mul (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, v i ≤ M) :
    ∑ i ∈ s, w i * v i ≤ (∑ i ∈ s, w i) * M := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hv i hi) (hw i hi)

/-- A weighted sum is at least the total weight times a lower bound on the values. -/
theorem mul_le_weightedSum (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, m ≤ v i) :
    (∑ i ∈ s, w i) * m ≤ ∑ i ∈ s, w i * v i := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hv i hi) (hw i hi)

/-- A weighted average is at most the greatest value. -/
theorem weightedAverage_le (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hv : ∀ i ∈ s, v i ≤ M) : ∑ i ∈ s, w i * v i ≤ M := by
  have h := weightedSum_le_mul hw hv
  rwa [hsum, one_mul] at h

/-- A weighted average is at least the least value. -/
theorem le_weightedAverage (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hv : ∀ i ∈ s, m ≤ v i) : m ≤ ∑ i ∈ s, w i * v i := by
  have h := mul_le_weightedSum hw hv
  rwa [hsum, one_mul] at h

/-- Two weightings of the same values differ by at most the spread of the values. -/
theorem weightedAverage_sub_le (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hw' : ∀ i ∈ s, 0 ≤ w' i) (hsum' : ∑ i ∈ s, w' i = 1)
    (hlo : ∀ i ∈ s, m ≤ v i) (hhi : ∀ i ∈ s, v i ≤ M) :
    ∑ i ∈ s, w i * v i - ∑ i ∈ s, w' i * v i ≤ M - m := by
  have h1 := weightedAverage_le hw hsum hhi
  have h2 := le_weightedAverage hw' hsum' hlo
  linarith

/-- A weighted average, with a constant taken out of the values: `∑ w v = c + ∑ w (v - c)`. -/
theorem weightedAverage_eq_add (hsum : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * v i = c + ∑ i ∈ s, w i * (v i - c) := by
  have h : ∑ i ∈ s, w i * (v i - c) = ∑ i ∈ s, w i * v i - (∑ i ∈ s, w i) * c := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, hsum]
  ring

/-- If index `i₀` carries weight at least `p`, its value is at least `a`, and every value is at
least `b ≤ a`, then the weighted average is at least `p * a + (1 - p) * b`. -/
theorem weightedAverage_ge_of_weight (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) {i₀ : ι}
    (hi₀ : i₀ ∈ s) {p a b : ℝ} (hp : p ≤ w i₀) (hab : b ≤ a) (ha : a ≤ v i₀)
    (hb : ∀ i ∈ s, b ≤ v i) : p * a + (1 - p) * b ≤ ∑ i ∈ s, w i * v i := by
  classical
  have hsplit := Finset.add_sum_erase s (fun i => w i * v i) hi₀
  have hrest : (∑ i ∈ s.erase i₀, w i) * b ≤ ∑ i ∈ s.erase i₀, w i * v i :=
    mul_le_weightedSum (fun i hi => hw i (Finset.mem_of_mem_erase hi))
      (fun i hi => hb i (Finset.mem_of_mem_erase hi))
  have hw1 : ∑ i ∈ s.erase i₀, w i = 1 - w i₀ := by
    have := Finset.add_sum_erase s w hi₀
    linarith
  rw [hw1] at hrest
  have h0 := hw i₀ hi₀
  have h1 : w i₀ * a ≤ w i₀ * v i₀ := mul_le_mul_of_nonneg_left ha h0
  have h2 : 0 ≤ (w i₀ - p) * (a - b) := mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hab)
  nlinarith

/-- If index `i₀` carries weight at least `p`, its value is at most `a`, and every value is at most
`b ≥ a`, then the weighted average is at most `p * a + (1 - p) * b`. -/
theorem weightedAverage_le_of_weight (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) {i₀ : ι}
    (hi₀ : i₀ ∈ s) {p a b : ℝ} (hp : p ≤ w i₀) (hab : a ≤ b) (ha : v i₀ ≤ a)
    (hb : ∀ i ∈ s, v i ≤ b) : ∑ i ∈ s, w i * v i ≤ p * a + (1 - p) * b := by
  have h := weightedAverage_ge_of_weight (v := fun i => -v i) hw hsum hi₀ hp
    (neg_le_neg hab) (neg_le_neg ha) (fun i hi => neg_le_neg (hb i hi))
  have hneg : ∑ i ∈ s, w i * -v i = -∑ i ∈ s, w i * v i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hneg] at h
  linarith

/-- Moving weight `d ≥ 0` from index `i` to an index `j` whose value is at least as large does not
lower the weighted sum. The new weighting is `w` with `d` taken from `i` and added to `j`. -/
theorem weightedSum_le_of_transfer [DecidableEq ι] {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    {d : ℝ} (hd : 0 ≤ d) (hv : v i ≤ v j) :
    ∑ k ∈ s, w k * v k ≤
      ∑ k ∈ s, (if k = i then w k - d else if k = j then w k + d else w k) * v k := by
  have key : ∀ k ∈ s, (if k = i then w k - d else if k = j then w k + d else w k) * v k =
      w k * v k + ((if k = j then d * v j else 0) - (if k = i then d * v i else 0)) := by
    intro k _
    by_cases hki : k = i
    · subst hki
      simp [hij]
      ring
    · by_cases hkj : k = j
      · subst hkj
        simp [hki]
        ring
      · simp [hki, hkj]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' s j, Finset.sum_ite_eq' s i]
  simp only [hi, hj, ite_true]
  nlinarith [mul_le_mul_of_nonneg_left hv hd]

end MechLib
