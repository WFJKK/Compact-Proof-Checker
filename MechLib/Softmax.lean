import MechLib.WeightedAverage

/-!
# Softmax

`softmax s z i = exp (z i) / ∑ j ∈ s, exp (z j)`, for scores `z` on a finite set `s`.

* The weights are positive, at most 1, and sum to 1 (`softmax_pos`, `softmax_le_one`,
  `sum_softmax`), so a softmax-weighted sum is a weighted average (`softmaxAverage_le`,
  `le_softmaxAverage`).
* Adding a constant to every score changes nothing (`softmax_add_const`).
* The ratio of two weights is the exponential of the score difference (`softmax_div_softmax`),
  and weights are ordered as their scores (`softmax_le_softmax`).
* From a gap: if every other score is at least `g` below `z i`, then
  `softmax s z i ≥ 1 / (1 + (n - 1) * exp (-g))` with `n` the number of indices
  (`softmax_ge_of_gap`), and each other weight is at most `exp (-g)` (`softmax_le_exp_neg_gap`).
* From bounds on the exponentials, with no division: `softmax_ge_of_mul_le`,
  `softmax_le_of_le_mul`.
* The value a softmax attends to: `softmaxAverage_ge_of_gap`.
* Log-sum-exp lies between the greatest score and the greatest score plus `log n`
  (`le_logSumExp`, `logSumExp_le`).
* Scores that move by at most `δ` move each weight by a factor between `exp (-2δ)` and `exp (2δ)`
  (`softmax_le_exp_mul_softmax`, `exp_neg_mul_softmax_le`), and all weights by at most
  `exp (2δ) - 1` in total (`sum_abs_softmax_sub_le`). Attention then moves by at most
  `(exp (2δ) - 1) V + η`, with values within `η` of values at most `V` in size
  (`abs_softmaxAverage_sub_le`).
-/

namespace MechLib

open Finset

variable {ι : Type*} {s : Finset ι} {z v : ι → ℝ} {i j : ι}

/-- The softmax weight of index `i` among the scores `z` on `s`. -/
noncomputable def softmax (s : Finset ι) (z : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (z i) / ∑ j ∈ s, Real.exp (z j)

theorem softmax_def (s : Finset ι) (z : ι → ℝ) (i : ι) :
    softmax s z i = Real.exp (z i) / ∑ j ∈ s, Real.exp (z j) := rfl

/-- The sum of the exponentials over a nonempty set is positive. -/
theorem sum_exp_pos (hs : s.Nonempty) : 0 < ∑ j ∈ s, Real.exp (z j) :=
  Finset.sum_pos (fun j _ => Real.exp_pos (z j)) hs

theorem sum_exp_nonneg : 0 ≤ ∑ j ∈ s, Real.exp (z j) :=
  Finset.sum_nonneg fun j _ => (Real.exp_pos (z j)).le

/-- One exponential is at most the sum of all of them. -/
theorem exp_le_sum_exp (hi : i ∈ s) : Real.exp (z i) ≤ ∑ j ∈ s, Real.exp (z j) :=
  Finset.single_le_sum (f := fun j => Real.exp (z j)) (fun j _ => (Real.exp_pos (z j)).le) hi

theorem softmax_nonneg : 0 ≤ softmax s z i :=
  div_nonneg (Real.exp_pos (z i)).le sum_exp_nonneg

theorem softmax_pos (hs : s.Nonempty) : 0 < softmax s z i :=
  div_pos (Real.exp_pos (z i)) (sum_exp_pos hs)

theorem softmax_le_one (hi : i ∈ s) : softmax s z i ≤ 1 := by
  rw [softmax_def, div_le_one (sum_exp_pos ⟨i, hi⟩)]
  exact exp_le_sum_exp hi

/-- The softmax weights sum to 1. -/
theorem sum_softmax (hs : s.Nonempty) : ∑ i ∈ s, softmax s z i = 1 := by
  simp only [softmax_def]
  rw [← Finset.sum_div]
  exact div_self (sum_exp_pos hs).ne'

/-- Adding the same constant to every score does not change a softmax weight. -/
theorem softmax_add_const (c : ℝ) : softmax s (fun k => z k + c) i = softmax s z i := by
  simp only [softmax_def, Real.exp_add]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos c).ne']

/-- The ratio of two softmax weights is the exponential of the difference of their scores. -/
theorem softmax_div_softmax (hs : s.Nonempty) :
    softmax s z i / softmax s z j = Real.exp (z i - z j) := by
  have hS := (sum_exp_pos (z := z) hs).ne'
  have hj := (Real.exp_pos (z j)).ne'
  rw [softmax_def, softmax_def, Real.exp_sub]
  field_simp

/-- Softmax weights are ordered as their scores. -/
theorem softmax_le_softmax (h : z i ≤ z j) : softmax s z i ≤ softmax s z j := by
  rw [softmax_def, softmax_def]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 h) sum_exp_nonneg

/-- A lower bound on a softmax weight with no division: if `p * S ≤ exp (z i)`, where `S` is the
sum of the exponentials, then `p ≤ softmax s z i`. -/
theorem softmax_ge_of_mul_le (hs : s.Nonempty) {p : ℝ}
    (h : p * ∑ j ∈ s, Real.exp (z j) ≤ Real.exp (z i)) : p ≤ softmax s z i := by
  rw [softmax_def, le_div_iff₀ (sum_exp_pos hs)]
  exact h

/-- An upper bound on a softmax weight with no division. -/
theorem softmax_le_of_le_mul (hs : s.Nonempty) {p : ℝ}
    (h : Real.exp (z i) ≤ p * ∑ j ∈ s, Real.exp (z j)) : softmax s z i ≤ p := by
  rw [softmax_def, div_le_iff₀ (sum_exp_pos hs)]
  exact h

/-- If every other score is at least `g` below the score of `i`, the sum of the exponentials is at
most `exp (z i) * (1 + (n - 1) * exp (-g))`, with `n` the number of indices. -/
theorem sum_exp_le_of_gap (hi : i ∈ s) {g : ℝ} (hg : ∀ j ∈ s, j ≠ i → z j ≤ z i - g) :
    ∑ j ∈ s, Real.exp (z j) ≤ Real.exp (z i) * (1 + ((s.card : ℝ) - 1) * Real.exp (-g)) := by
  classical
  rw [← Finset.add_sum_erase s _ hi]
  have h1 : ∑ j ∈ s.erase i, Real.exp (z j) ≤ ∑ _j ∈ s.erase i, Real.exp (z i) * Real.exp (-g) := by
    apply Finset.sum_le_sum
    intro j hj
    have := hg j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  rw [Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul] at h1
  have hcard : 1 ≤ s.card := Finset.card_pos.2 ⟨i, hi⟩
  rw [Nat.cast_sub hcard, Nat.cast_one] at h1
  linarith [h1]

/-- If every other score is at least `g` below the score of `i`, then
`softmax s z i ≥ 1 / (1 + (n - 1) * exp (-g))`. -/
theorem softmax_ge_of_gap (hi : i ∈ s) {g : ℝ} (hg : ∀ j ∈ s, j ≠ i → z j ≤ z i - g) :
    1 / (1 + ((s.card : ℝ) - 1) * Real.exp (-g)) ≤ softmax s z i := by
  have hS := sum_exp_le_of_gap hi hg
  have hcard : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
  have hden : 0 < 1 + ((s.card : ℝ) - 1) * Real.exp (-g) := by
    have := mul_nonneg (sub_nonneg.2 hcard) (Real.exp_pos (-g)).le
    linarith
  rw [softmax_def, div_le_div_iff₀ hden (sum_exp_pos ⟨i, hi⟩)]
  linarith

/-- A weight whose score is at least `g` below another score in the set is at most `exp (-g)`. -/
theorem softmax_le_exp_neg_gap (hi : i ∈ s) {g : ℝ} (h : z j ≤ z i - g) :
    softmax s z j ≤ Real.exp (-g) := by
  have hpos := sum_exp_pos (z := z) ⟨i, hi⟩
  rw [softmax_def, div_le_iff₀ hpos]
  calc Real.exp (z j) ≤ Real.exp (-g + z i) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-g) * Real.exp (z i) := Real.exp_add _ _
    _ ≤ Real.exp (-g) * ∑ k ∈ s, Real.exp (z k) :=
        mul_le_mul_of_nonneg_left (exp_le_sum_exp hi) (Real.exp_pos _).le

/-- A softmax-weighted sum of values is at most the greatest value. -/
theorem softmaxAverage_le (hs : s.Nonempty) {M : ℝ} (hv : ∀ i ∈ s, v i ≤ M) :
    ∑ i ∈ s, softmax s z i * v i ≤ M :=
  weightedAverage_le (fun _ _ => softmax_nonneg) (sum_softmax hs) hv

/-- A softmax-weighted sum of values is at least the least value. -/
theorem le_softmaxAverage (hs : s.Nonempty) {m : ℝ} (hv : ∀ i ∈ s, m ≤ v i) :
    m ≤ ∑ i ∈ s, softmax s z i * v i :=
  le_weightedAverage (fun _ _ => softmax_nonneg) (sum_softmax hs) hv

/-- What a softmax attends to: if every other score is at least `g` below the score of `i`, the
value of `i` is at least `a`, and every value is at least `b ≤ a`, then the softmax-weighted sum
is at least `p * a + (1 - p) * b` with `p = 1 / (1 + (n - 1) * exp (-g))`. -/
theorem softmaxAverage_ge_of_gap (hi : i ∈ s) {g a b : ℝ}
    (hg : ∀ j ∈ s, j ≠ i → z j ≤ z i - g) (hab : b ≤ a) (ha : a ≤ v i) (hb : ∀ k ∈ s, b ≤ v k) :
    1 / (1 + ((s.card : ℝ) - 1) * Real.exp (-g)) * a
        + (1 - 1 / (1 + ((s.card : ℝ) - 1) * Real.exp (-g))) * b
      ≤ ∑ k ∈ s, softmax s z k * v k :=
  weightedAverage_ge_of_weight (fun _ _ => softmax_nonneg) (sum_softmax ⟨i, hi⟩) hi
    (softmax_ge_of_gap hi hg) hab ha hb

/-- Log-sum-exp of the scores on `s`. -/
noncomputable def logSumExp (s : Finset ι) (z : ι → ℝ) : ℝ := Real.log (∑ j ∈ s, Real.exp (z j))

/-- Every score is at most the log-sum-exp. -/
theorem le_logSumExp (hi : i ∈ s) : z i ≤ logSumExp s z := by
  have h := Real.log_le_log (Real.exp_pos (z i)) (exp_le_sum_exp (z := z) hi)
  rwa [Real.log_exp] at h

/-- The log-sum-exp is at most a bound on the scores plus the logarithm of their number. -/
theorem logSumExp_le (hs : s.Nonempty) {M : ℝ} (hz : ∀ j ∈ s, z j ≤ M) :
    logSumExp s z ≤ M + Real.log s.card := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 hs
  have hle : ∑ j ∈ s, Real.exp (z j) ≤ s.card * Real.exp M := by
    have := Finset.sum_le_card_nsmul s (fun j => Real.exp (z j)) (Real.exp M)
      (fun j hj => Real.exp_le_exp.2 (hz j hj))
    rwa [nsmul_eq_mul] at this
  have h := Real.log_le_log (sum_exp_pos (z := z) hs) hle
  rw [Real.log_mul hcard.ne' (Real.exp_pos M).ne', Real.log_exp] at h
  unfold logSumExp
  linarith

/-- A softmax weight written with the log-sum-exp: `softmax s z i = exp (z i - logSumExp s z)`. -/
theorem softmax_eq_exp_sub_logSumExp (hs : s.Nonempty) :
    softmax s z i = Real.exp (z i - logSumExp s z) := by
  rw [softmax_def, Real.exp_sub, logSumExp, Real.exp_log (sum_exp_pos hs)]

/-- Scores moved by at most `δ` everywhere move a softmax weight by a factor of at most
    `exp (2δ)`. -/
theorem softmax_le_exp_mul_softmax {z' : ι → ℝ} {δ : ℝ} (hs : s.Nonempty)
    (hz : ∀ j ∈ s, |z' j - z j| ≤ δ) (hi : i ∈ s) :
    softmax s z' i ≤ Real.exp (2 * δ) * softmax s z i := by
  have hpos := sum_exp_pos (z := z) hs
  have hpos' := sum_exp_pos (z := z') hs
  have hnum : Real.exp (z' i) ≤ Real.exp δ * Real.exp (z i) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hz i hi)).2])
  have hden : Real.exp (-δ) * ∑ j ∈ s, Real.exp (z j) ≤ ∑ j ∈ s, Real.exp (z' j) := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hz j hj)).1])
  rw [softmax_def, softmax_def, div_le_iff₀ hpos']
  have e2 : Real.exp (2 * δ) = Real.exp δ * Real.exp δ := by rw [← Real.exp_add]; ring_nf
  calc Real.exp (z' i) ≤ Real.exp δ * Real.exp (z i) := hnum
    _ = Real.exp (2 * δ) * (Real.exp (z i) / ∑ j ∈ s, Real.exp (z j)) *
          (Real.exp (-δ) * ∑ j ∈ s, Real.exp (z j)) := by
        rw [e2, Real.exp_neg]
        field_simp
    _ ≤ Real.exp (2 * δ) * (Real.exp (z i) / ∑ j ∈ s, Real.exp (z j)) *
          ∑ j ∈ s, Real.exp (z' j) := by
        gcongr

/-- And from below: `exp (-2δ)` times the old weight. -/
theorem exp_neg_mul_softmax_le {z' : ι → ℝ} {δ : ℝ} (hs : s.Nonempty)
    (hz : ∀ j ∈ s, |z' j - z j| ≤ δ) (hi : i ∈ s) :
    Real.exp (-(2 * δ)) * softmax s z i ≤ softmax s z' i := by
  have h := softmax_le_exp_mul_softmax (z := z') (z' := z) hs
    (fun j hj => by rw [abs_sub_comm]; exact hz j hj) hi
  have hpos : 0 < Real.exp (2 * δ) := Real.exp_pos _
  rw [Real.exp_neg, inv_mul_le_iff₀ hpos]
  exact h

/-- The weights move by at most `exp (2δ) - 1` in total:
    `∑ |softmax z' i - softmax z i| ≤ exp (2δ) - 1`. -/
theorem sum_abs_softmax_sub_le {z' : ι → ℝ} {δ : ℝ} (hs : s.Nonempty)
    (hz : ∀ j ∈ s, |z' j - z j| ≤ δ) :
    ∑ i ∈ s, |softmax s z' i - softmax s z i| ≤ Real.exp (2 * δ) - 1 := by
  have hδ : 0 ≤ δ := by
    obtain ⟨j, hj⟩ := hs
    exact le_trans (abs_nonneg _) (hz j hj)
  have each : ∀ i ∈ s,
      |softmax s z' i - softmax s z i| ≤ (Real.exp (2 * δ) - 1) * softmax s z i := by
    intro i hi
    have hup := softmax_le_exp_mul_softmax hs hz hi
    have hlo := exp_neg_mul_softmax_le hs hz hi
    have hp : 0 ≤ softmax s z i := softmax_nonneg
    -- 1 - exp (-2δ) ≤ exp (2δ) - 1
    have hx : 1 - Real.exp (-(2 * δ)) ≤ Real.exp (2 * δ) - 1 := by
      have h1 := Real.add_one_le_exp (-(2 * δ))
      have h2 := Real.add_one_le_exp (2 * δ)
      have hm : Real.exp (2 * δ) * Real.exp (-(2 * δ)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (2 * δ), Real.exp_pos (-(2 * δ))]
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  calc ∑ i ∈ s, |softmax s z' i - softmax s z i|
      ≤ ∑ i ∈ s, (Real.exp (2 * δ) - 1) * softmax s z i := sum_le_sum each
    _ = Real.exp (2 * δ) - 1 := by rw [← mul_sum, sum_softmax hs, mul_one]

/-- Attention moves little when its scores and values move little: with scores within `δ` and
    values within `η`, and every old value at most `V` in size, the output moves by at most
    `(exp (2δ) - 1) V + η`. -/
theorem abs_softmaxAverage_sub_le {z' v' : ι → ℝ} {δ η V : ℝ} (hs : s.Nonempty)
    (hz : ∀ j ∈ s, |z' j - z j| ≤ δ) (hv : ∀ j ∈ s, |v' j - v j| ≤ η) (hV : ∀ j ∈ s, |v j| ≤ V) :
    |∑ j ∈ s, softmax s z' j * v' j - ∑ j ∈ s, softmax s z j * v j|
      ≤ (Real.exp (2 * δ) - 1) * V + η := by
  have hsplit : ∑ j ∈ s, softmax s z' j * v' j - ∑ j ∈ s, softmax s z j * v j
      = ∑ j ∈ s, softmax s z' j * (v' j - v j)
        + ∑ j ∈ s, (softmax s z' j - softmax s z j) * v j := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit]
  have hV0 : 0 ≤ V := by
    obtain ⟨j, hj⟩ := hs
    exact le_trans (abs_nonneg _) (hV j hj)
  have h1 : |∑ j ∈ s, softmax s z' j * (v' j - v j)| ≤ η := by
    calc |∑ j ∈ s, softmax s z' j * (v' j - v j)|
        ≤ ∑ j ∈ s, |softmax s z' j * (v' j - v j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ s, softmax s z' j * η := sum_le_sum fun j hj => by
          rw [abs_mul, abs_of_nonneg softmax_nonneg]
          exact mul_le_mul_of_nonneg_left (hv j hj) softmax_nonneg
      _ = η := by rw [← sum_mul, sum_softmax hs, one_mul]
  have h2 : |∑ j ∈ s, (softmax s z' j - softmax s z j) * v j| ≤ (Real.exp (2 * δ) - 1) * V := by
    calc |∑ j ∈ s, (softmax s z' j - softmax s z j) * v j|
        ≤ ∑ j ∈ s, |(softmax s z' j - softmax s z j) * v j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ s, |softmax s z' j - softmax s z j| * V := sum_le_sum fun j hj => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hV j hj) (abs_nonneg _)
      _ = (∑ j ∈ s, |softmax s z' j - softmax s z j|) * V := by rw [sum_mul]
      _ ≤ (Real.exp (2 * δ) - 1) * V :=
          mul_le_mul_of_nonneg_right (sum_abs_softmax_sub_le hs hz) hV0
  calc _ ≤ |∑ j ∈ s, softmax s z' j * (v' j - v j)| +
        |∑ j ∈ s, (softmax s z' j - softmax s z j) * v j| := abs_add_le _ _
    _ ≤ η + (Real.exp (2 * δ) - 1) * V := add_le_add h1 h2
    _ = (Real.exp (2 * δ) - 1) * V + η := add_comm _ _

end MechLib
