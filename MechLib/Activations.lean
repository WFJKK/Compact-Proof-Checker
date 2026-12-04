import MechLib.ReLU
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Other activation functions

* `sigmoid x = 1 / (1 + exp (-x))`: between 0 and 1 (`sigmoid_pos`, `sigmoid_lt_one`), monotone
  (`sigmoid_le_sigmoid`), `sigmoid (-x) = 1 - sigmoid x` (`sigmoid_neg`), `sigmoid 0 = 1 / 2`,
  and with exponential tails: `sigmoid x ≤ exp x` and `1 - sigmoid x ≤ exp (-x)`.
* `tanh x = 2 * sigmoid (2 * x) - 1` (`tanh_eq_sigmoid`), so `tanh` inherits these bounds; it lies
  strictly between -1 and 1 (`abs_tanh_lt_one`).
* `silu x = x * sigmoid x` (also called swish) is within `1 / 3` of ReLU everywhere
  (`abs_silu_sub_relu_le`). The best constant is about 0.2785; `1 / 3` is what is proved here.
* The step behind it: `t / (1 + exp t) ≤ 1 / 3` for `t ≥ 0` (`div_one_add_exp_le`).
-/

namespace MechLib

/-- The logistic sigmoid. -/
noncomputable def sigmoid (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

theorem sigmoid_def (x : ℝ) : sigmoid x = 1 / (1 + Real.exp (-x)) := rfl

theorem sigmoid_pos (x : ℝ) : 0 < sigmoid x :=
  div_pos one_pos (by linarith [Real.exp_pos (-x)])

theorem sigmoid_lt_one (x : ℝ) : sigmoid x < 1 := by
  have h : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
  rw [sigmoid_def, div_lt_one h]
  linarith [Real.exp_pos (-x)]

@[simp] theorem sigmoid_zero : sigmoid 0 = 1 / 2 := by
  rw [sigmoid_def, neg_zero, Real.exp_zero]
  norm_num

/-- `sigmoid (-x) = 1 - sigmoid x`. -/
theorem sigmoid_neg (x : ℝ) : sigmoid (-x) = 1 - sigmoid x := by
  have hE : 0 < Real.exp x := Real.exp_pos x
  rw [sigmoid_def, sigmoid_def, neg_neg, Real.exp_neg]
  field_simp
  ring

/-- The sigmoid is monotone. -/
theorem sigmoid_le_sigmoid {x y : ℝ} (h : x ≤ y) : sigmoid x ≤ sigmoid y := by
  have hy : 0 < 1 + Real.exp (-y) := by linarith [Real.exp_pos (-y)]
  have hle : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (neg_le_neg h)
  rw [sigmoid_def, sigmoid_def]
  exact one_div_le_one_div_of_le hy (by linarith)

/-- `1 - sigmoid x ≤ exp (-x)`: the upper tail. -/
theorem one_sub_sigmoid_le (x : ℝ) : 1 - sigmoid x ≤ Real.exp (-x) := by
  have hE : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have h : 0 < 1 + Real.exp (-x) := by linarith
  have e : 1 - sigmoid x = Real.exp (-x) / (1 + Real.exp (-x)) := by
    rw [sigmoid_def]
    field_simp
    ring
  rw [e, div_le_iff₀ h]
  nlinarith

/-- `sigmoid x ≤ exp x`: the lower tail. -/
theorem sigmoid_le_exp (x : ℝ) : sigmoid x ≤ Real.exp x := by
  have h := one_sub_sigmoid_le (-x)
  rw [neg_neg] at h
  have h2 := sigmoid_neg x
  linarith

/-- `tanh x = 2 * sigmoid (2 * x) - 1`. -/
theorem tanh_eq_sigmoid (x : ℝ) : Real.tanh x = 2 * sigmoid (2 * x) - 1 := by
  have hE : 0 < Real.exp x := Real.exp_pos x
  have h2 : Real.exp (-(2 * x)) = (Real.exp x)⁻¹ * (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, sigmoid_def, h2, Real.exp_neg]
  field_simp
  ring

/-- `tanh` lies strictly between -1 and 1. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 :=
  abs_lt.2 ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩

/-- `t / (1 + exp t) ≤ 1 / 3` for `t ≥ 0`. -/
theorem div_one_add_exp_le {t : ℝ} (ht : 0 ≤ t) : t / (1 + Real.exp t) ≤ 1 / 3 := by
  have hq := Real.quadratic_le_exp_of_nonneg ht
  have hpos : 0 < 1 + Real.exp t := by linarith [Real.exp_pos t]
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg (t - 2)]

/-- The sigmoid-weighted linear unit, `x * sigmoid x` (swish). -/
noncomputable def silu (x : ℝ) : ℝ := x * sigmoid x

theorem silu_def (x : ℝ) : silu x = x * sigmoid x := rfl

/-- SiLU is within `1 / 3` of ReLU everywhere. -/
theorem abs_silu_sub_relu_le (x : ℝ) : |silu x - relu x| ≤ 1 / 3 := by
  rcases le_total 0 x with h | h
  · -- for `x ≥ 0`: `relu x - silu x = x * sigmoid (-x) = x / (1 + exp x)`
    have key := div_one_add_exp_le h
    have e : silu x - relu x = -(x / (1 + Real.exp x)) := by
      rw [relu_of_nonneg h, silu_def]
      have hs := sigmoid_neg x
      have hd : sigmoid (-x) = 1 / (1 + Real.exp x) := by rw [sigmoid_def, neg_neg]
      have : sigmoid x = 1 - 1 / (1 + Real.exp x) := by linarith
      rw [this]
      ring
    rw [e, abs_neg, abs_of_nonneg (div_nonneg h (by linarith [Real.exp_pos x]))]
    exact key
  · -- for `x ≤ 0`: `silu x = -(t / (1 + exp t))` with `t = -x`
    have ht : 0 ≤ -x := neg_nonneg.2 h
    have key := div_one_add_exp_le ht
    have e : silu x - relu x = -(-x / (1 + Real.exp (-x))) := by
      rw [relu_of_nonpos h, silu_def, sigmoid_def]
      ring
    rw [e, abs_neg, abs_of_nonneg (div_nonneg ht (by linarith [Real.exp_pos (-x)]))]
    exact key

end MechLib
