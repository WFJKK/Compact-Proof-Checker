import MechLib.Basic

/-!
# ReLU

`relu x = max x 0`.

* Values: `relu_nonneg`, `le_relu`, `relu_of_nonneg`, `relu_of_nonpos`, `relu_eq_half`.
* Order: `relu_mono`, `relu_le_relu`, `relu_le_of_le` (an upper bound `u ≥ 0` of `x` bounds
  `relu x`), `relu_mem_Icc` (the image of a range is the range of the images).
* Changes: `abs_relu_sub_relu_le` (ReLU does not increase distances), `relu_add_le`,
  `relu_mul_of_nonneg`, `relu_sub_relu_neg`, `relu_add_relu_neg`.
* Linear bounds on a range `l ≤ x ≤ u` with `l < u`: from above the chord,
  `relu x ≤ relu l + (relu u - relu l) / (u - l) * (x - l)` (`relu_le_chord`), which for
  `l ≤ 0 ≤ u` is `u * (x - l) / (u - l)` (`relu_le_chord_of_nonpos_of_nonneg`); from below any line
  `t * x` with `0 ≤ t ≤ 1` (`mul_le_relu`).
* A known sign fixes the function: on `x ≥ 0` it is the identity and on `x ≤ 0` it is zero, so a
  ReLU whose input keeps one sign over a set of inputs is linear there (`relu_of_nonneg`,
  `relu_of_nonpos`).

In Mathlib the same function is the positive part `x⁺` (`posPart`); `relu_eq_posPart` connects
the two.
-/

namespace MechLib

/-- The rectified linear unit, `max x 0`. -/
def relu (x : ℝ) : ℝ := max x 0

theorem relu_def (x : ℝ) : relu x = max x 0 := rfl

theorem relu_eq_posPart (x : ℝ) : relu x = x⁺ := rfl

theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_right x 0

theorem le_relu (x : ℝ) : x ≤ relu x := le_max_left x 0

theorem relu_of_nonneg {x : ℝ} (h : 0 ≤ x) : relu x = x := max_eq_left h

theorem relu_of_nonpos {x : ℝ} (h : x ≤ 0) : relu x = 0 := max_eq_right h

@[simp] theorem relu_zero : relu 0 = 0 := max_self 0

/-- ReLU is monotone. -/
theorem relu_mono : Monotone relu := fun _ _ h => max_le_max h le_rfl

theorem relu_le_relu {x y : ℝ} (h : x ≤ y) : relu x ≤ relu y := relu_mono h

/-- An upper bound `u ≥ 0` of `x` is an upper bound of `relu x`. -/
theorem relu_le_of_le {x u : ℝ} (hx : x ≤ u) (hu : 0 ≤ u) : relu x ≤ u := max_le hx hu

/-- The image of a range under ReLU is within the range of the images of its ends. -/
theorem relu_mem_Icc {l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) : relu l ≤ relu x ∧ relu x ≤ relu u :=
  ⟨relu_le_relu hl, relu_le_relu hu⟩

/-- `relu x = (x + |x|) / 2`. -/
theorem relu_eq_half (x : ℝ) : relu x = (x + |x|) / 2 := by
  rcases le_total 0 x with h | h
  · rw [relu_of_nonneg h, abs_of_nonneg h]; ring
  · rw [relu_of_nonpos h, abs_of_nonpos h]; ring

/-- ReLU does not increase distances. -/
theorem abs_relu_sub_relu_le (x y : ℝ) : |relu x - relu y| ≤ |x - y| :=
  abs_max_sub_max_le_abs x y 0

/-- ReLU of a sum is at most the sum of the ReLUs. -/
theorem relu_add_le (x y : ℝ) : relu (x + y) ≤ relu x + relu y :=
  max_le (add_le_add (le_relu x) (le_relu y)) (add_nonneg (relu_nonneg x) (relu_nonneg y))

/-- A nonnegative factor comes out of ReLU. -/
theorem relu_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : relu (c * x) = c * relu x := by
  rcases le_total 0 x with h | h
  · rw [relu_of_nonneg h, relu_of_nonneg (mul_nonneg hc h)]
  · rw [relu_of_nonpos h, relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc h), mul_zero]

/-- `relu x - relu (-x) = x`. -/
theorem relu_sub_relu_neg (x : ℝ) : relu x - relu (-x) = x := by
  rcases le_total 0 x with h | h
  · rw [relu_of_nonneg h, relu_of_nonpos (neg_nonpos.2 h)]; ring
  · rw [relu_of_nonpos h, relu_of_nonneg (neg_nonneg.2 h)]; ring

/-- `relu x + relu (-x) = |x|`. -/
theorem relu_add_relu_neg (x : ℝ) : relu x + relu (-x) = |x| := by
  rcases le_total 0 x with h | h
  · rw [relu_of_nonneg h, relu_of_nonpos (neg_nonpos.2 h), abs_of_nonneg h]; ring
  · rw [relu_of_nonpos h, relu_of_nonneg (neg_nonneg.2 h), abs_of_nonpos h]; ring

/-- From below, ReLU is above every line `t * x` with `0 ≤ t ≤ 1`. -/
theorem mul_le_relu {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : ℝ) : t * x ≤ relu x := by
  rcases le_total 0 x with h | h
  · rw [relu_of_nonneg h]; nlinarith
  · rw [relu_of_nonpos h]; nlinarith

/-- From above, on a range that contains zero, ReLU is below the chord through `(l, 0)` and
`(u, u)`: `relu x ≤ u * (x - l) / (u - l)`. -/
theorem relu_le_chord_of_nonpos_of_nonneg {l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) (hl0 : l ≤ 0)
    (hu0 : 0 ≤ u) (hlu : l < u) : relu x ≤ u * (x - l) / (u - l) := by
  have hpos : 0 < u - l := sub_pos.2 hlu
  rw [le_div_iff₀ hpos]
  rcases le_total 0 x with h | h
  · rw [relu_of_nonneg h]; nlinarith
  · rw [relu_of_nonpos h]; nlinarith

/-- From above, on any range `l ≤ x ≤ u` with `l < u`, ReLU is below its chord. -/
theorem relu_le_chord {l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) (hlu : l < u) :
    relu x ≤ relu l + (relu u - relu l) / (u - l) * (x - l) := by
  have hpos : 0 < u - l := sub_pos.2 hlu
  have key : relu x * (u - l) ≤ relu l * (u - l) + (relu u - relu l) * (x - l) := by
    rcases le_total 0 l with h0l | hl0
    · rw [relu_of_nonneg h0l, relu_of_nonneg (h0l.trans hl),
        relu_of_nonneg (h0l.trans (hl.trans hu))]
      nlinarith
    · rcases le_total u 0 with hu0 | h0u
      · rw [relu_of_nonpos hl0, relu_of_nonpos (hu.trans hu0), relu_of_nonpos hu0]
        simp
      · rw [relu_of_nonpos hl0, relu_of_nonneg h0u]
        rcases le_total 0 x with h | h
        · rw [relu_of_nonneg h]; nlinarith
        · rw [relu_of_nonpos h]; nlinarith
  have e : relu l + (relu u - relu l) / (u - l) * (x - l) =
      (relu l * (u - l) + (relu u - relu l) * (x - l)) / (u - l) := by
    field_simp
  rw [e, le_div_iff₀ hpos]
  exact key

end MechLib
