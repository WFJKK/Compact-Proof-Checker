import MechLib.Activations
import MechLib.ReLU
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# GPT-2's GELU

GPT-2 uses the tanh form of GELU (`gelu_new`): `x/2 · (1 + tanh(√(2/π) (x + 0.044715 x³)))`.
It is `x · σ(c (x + 0.044715 x³))` with `c = 2√(2/π)` (`geluTanh_eq_mul_sigmoid`), and:

* it is at most ReLU and at least ReLU minus `0.175` (`geluTanh_le_relu`,
  `relu_sub_geluTanh_le`, `abs_geluTanh_sub_relu_le`), so never below `-0.175`;
* `geluTanh x - geluTanh (-x) = x` (`geluTanh_sub_geluTanh_neg`);
* it increases on `[0, ∞)` (`geluTanh_le_geluTanh_of_nonneg`), and lies between `x` and `0` for
  `x ≤ 0` (`le_geluTanh_of_nonpos`, `geluTanh_nonpos_of_nonpos`);
* on an interval `[l, u]` it lies between `max (relu l - 0.175) (min l 0)` and `relu u`
  (`geluTanh_mem_of_mem_Icc`), the step of interval arithmetic through a GPT-2 MLP;
* its derivative lies in `[-0.8355, 1.8355]` (`hasDerivAt_geluTanh`, `abs_deriv_geluTanh_le`), so it
  is `1.84`-Lipschitz (`abs_geluTanh_sub_le`), the step of error bounds through a GPT-2 MLP.
-/

namespace MechLib

open Real

/-- GPT-2's GELU (`gelu_new`): `x/2 · (1 + tanh(√(2/π) (x + 0.044715 x³)))`. -/
noncomputable def geluTanh (x : ℝ) : ℝ :=
  x / 2 * (1 + Real.tanh (√(2 / π) * (x + 0.044715 * x ^ 3)))

theorem geluTanh_def (x : ℝ) :
    geluTanh x = x / 2 * (1 + Real.tanh (√(2 / π) * (x + 0.044715 * x ^ 3))) := rfl

/-- The sigmoid form: `geluTanh x = x · σ(2√(2/π) (x + 0.044715 x³))`. -/
theorem geluTanh_eq_mul_sigmoid (x : ℝ) :
    geluTanh x = x * sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3)) := by
  rw [geluTanh_def, tanh_eq_sigmoid, mul_assoc 2]
  ring

/-- `2√(2/π)` is at least `1.595`. -/
theorem two_mul_sqrt_two_div_pi_ge : (1.595 : ℝ) ≤ 2 * √(2 / π) := by
  have hπ : π < 3.1416 := pi_lt_d4
  have hpos : 0 < π := pi_pos
  have h : (0.7975 : ℝ) ≤ √(2 / π) := by
    rw [show (0.7975 : ℝ) = √(0.7975 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith

/-- The common bound: for `t ≥ 0`, `t · σ(-c (t + 0.044715 t³)) ≤ 0.175`. -/
theorem mul_sigmoid_neg_le (t : ℝ) (ht : 0 ≤ t) :
    t * sigmoid (-(2 * √(2 / π) * (t + 0.044715 * t ^ 3))) ≤ 0.175 := by
  set c := 2 * √(2 / π) with hc
  have hc0 : (1.595 : ℝ) ≤ c := two_mul_sqrt_two_div_pi_ge
  have hcpos : 0 < c := by linarith
  have h1 : sigmoid (-(c * (t + 0.044715 * t ^ 3))) ≤ sigmoid (-(c * t)) := by
    refine sigmoid_le_sigmoid (neg_le_neg ?_)
    have : 0 ≤ 0.044715 * t ^ 3 := by positivity
    nlinarith
  have h2 : t * sigmoid (-(c * t)) = (c * t / (1 + Real.exp (c * t))) / c := by
    rw [sigmoid_def, neg_neg]
    field_simp
  have h3 : c * t / (1 + Real.exp (c * t)) ≤ 0.2785 := div_one_add_exp_le_sharp (c * t)
  calc t * sigmoid (-(c * (t + 0.044715 * t ^ 3))) ≤ t * sigmoid (-(c * t)) :=
        mul_le_mul_of_nonneg_left h1 ht
    _ = (c * t / (1 + Real.exp (c * t))) / c := h2
    _ ≤ 0.2785 / c := div_le_div_of_nonneg_right h3 hcpos.le
    _ ≤ 0.175 := by
        rw [div_le_iff₀ hcpos]
        linarith

/-- GPT-2's GELU is at most ReLU. -/
theorem geluTanh_le_relu (x : ℝ) : geluTanh x ≤ relu x := by
  rw [geluTanh_eq_mul_sigmoid]
  rcases le_or_gt 0 x with hx | hx
  · rw [relu_of_nonneg hx]
    exact mul_le_of_le_one_right hx (sigmoid_lt_one _).le
  · rw [relu_of_nonpos hx.le]
    exact mul_nonpos_of_nonpos_of_nonneg hx.le (sigmoid_pos _).le

/-- GPT-2's GELU is at least ReLU minus `0.175`. -/
theorem relu_sub_geluTanh_le (x : ℝ) : relu x - geluTanh x ≤ 0.175 := by
  rw [geluTanh_eq_mul_sigmoid]
  rcases le_or_gt 0 x with hx | hx
  · rw [relu_of_nonneg hx]
    have h := mul_sigmoid_neg_le x hx
    rw [sigmoid_neg] at h
    linarith
  · rw [relu_of_nonpos hx.le]
    have h := mul_sigmoid_neg_le (-x) (by linarith)
    have e : -(2 * √(2 / π) * (-x + 0.044715 * (-x) ^ 3)) =
        2 * √(2 / π) * (x + 0.044715 * x ^ 3) := by
      ring
    rw [e] at h
    linarith

/-- GPT-2's GELU is within `0.175` of ReLU. -/
theorem abs_geluTanh_sub_relu_le (x : ℝ) : |geluTanh x - relu x| ≤ 0.175 := by
  rw [abs_le]
  constructor
  · linarith [relu_sub_geluTanh_le x]
  · linarith [geluTanh_le_relu x, (by norm_num : (0 : ℝ) ≤ 0.175)]

theorem neg_le_geluTanh (x : ℝ) : -0.175 ≤ geluTanh x := by
  have := relu_sub_geluTanh_le x
  have := relu_nonneg x
  linarith

/-- `geluTanh x - geluTanh (-x) = x`. -/
theorem geluTanh_sub_geluTanh_neg (x : ℝ) : geluTanh x - geluTanh (-x) = x := by
  rw [geluTanh_eq_mul_sigmoid, geluTanh_eq_mul_sigmoid]
  have e : 2 * √(2 / π) * (-x + 0.044715 * (-x) ^ 3) =
      -(2 * √(2 / π) * (x + 0.044715 * x ^ 3)) := by
    ring
  rw [e, sigmoid_neg]
  ring

theorem geluTanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ geluTanh x := by
  rw [geluTanh_eq_mul_sigmoid]
  exact mul_nonneg hx (sigmoid_pos _).le

theorem geluTanh_nonpos_of_nonpos {x : ℝ} (hx : x ≤ 0) : geluTanh x ≤ 0 := by
  rw [geluTanh_eq_mul_sigmoid]
  exact mul_nonpos_of_nonpos_of_nonneg hx (sigmoid_pos _).le

/-- For `x ≤ 0`, `x ≤ geluTanh x`. -/
theorem le_geluTanh_of_nonpos {x : ℝ} (hx : x ≤ 0) : x ≤ geluTanh x := by
  rw [geluTanh_eq_mul_sigmoid]
  have h := (sigmoid_lt_one (2 * √(2 / π) * (x + 0.044715 * x ^ 3))).le
  nlinarith

/-- GPT-2's GELU increases on `[0, ∞)`. -/
theorem geluTanh_le_geluTanh_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    geluTanh x ≤ geluTanh y := by
  rw [geluTanh_eq_mul_sigmoid, geluTanh_eq_mul_sigmoid]
  have hc : 0 ≤ 2 * √(2 / π) := by positivity
  have hs : sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3)) ≤
      sigmoid (2 * √(2 / π) * (y + 0.044715 * y ^ 3)) := by
    refine sigmoid_le_sigmoid (mul_le_mul_of_nonneg_left ?_ hc)
    have : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx hxy 3
    linarith
  calc x * sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3))
      ≤ x * sigmoid (2 * √(2 / π) * (y + 0.044715 * y ^ 3)) := mul_le_mul_of_nonneg_left hs hx
    _ ≤ y * sigmoid (2 * √(2 / π) * (y + 0.044715 * y ^ 3)) :=
        mul_le_mul_of_nonneg_right hxy (sigmoid_pos _).le

/-- **Interval arithmetic through GPT-2's GELU.** On `[l, u]` it lies between
`max (relu l - 0.175) (min l 0)` and `relu u`. -/
theorem geluTanh_mem_of_mem_Icc {l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    max (relu l - 0.175) (min l 0) ≤ geluTanh x ∧ geluTanh x ≤ relu u := by
  refine ⟨max_le ?_ ?_, (geluTanh_le_relu x).trans (relu_le_relu hu)⟩
  · have h1 := relu_sub_geluTanh_le x
    have h2 := relu_le_relu hl
    linarith
  · rcases le_or_gt x 0 with hx | hx
    · exact (min_le_left l 0).trans (hl.trans (le_geluTanh_of_nonpos hx))
    · exact (min_le_right l 0).trans (geluTanh_nonneg_of_nonneg hx.le)

/-- The derivative of the sigmoid: `σ' = σ (1 - σ)`. -/
theorem hasDerivAt_sigmoid (x : ℝ) : HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x := by
  have hE : 0 < Real.exp (-x) := Real.exp_pos _
  have h1 : HasDerivAt (fun y => 1 + Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    ((hasDerivAt_neg x).exp).const_add 1
  have h2 := h1.inv (by positivity : (1 + Real.exp (-x)) ≠ 0)
  have e : (fun y => 1 + Real.exp (-y))⁻¹ = sigmoid := by
    funext y
    rw [Pi.inv_apply, sigmoid_def, one_div]
  rw [e] at h2
  convert h2 using 1
  rw [sigmoid_def]
  field_simp
  ring

/-- The derivative of GPT-2's GELU. -/
theorem hasDerivAt_geluTanh (x : ℝ) :
    HasDerivAt geluTanh (sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3))
      + x * (sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3))
        * (1 - sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3)))
        * (2 * √(2 / π) * (1 + 0.044715 * (3 * x ^ 2))))) x := by
  have hg : HasDerivAt (fun y => 2 * √(2 / π) * (y + 0.044715 * y ^ 3))
      (2 * √(2 / π) * (1 + 0.044715 * (3 * x ^ 2))) x := by
    have := ((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).const_mul 0.044715)).const_mul
      (2 * √(2 / π))
    convert this using 1
    simp
  have hs := (hasDerivAt_sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3))).comp x hg
  have hp := (hasDerivAt_id x).mul hs
  have e : geluTanh =
      fun y => id y * (sigmoid ∘ fun y => 2 * √(2 / π) * (y + 0.044715 * y ^ 3)) y := by
    funext y
    simp [geluTanh_eq_mul_sigmoid]
  rw [e]
  convert hp using 1
  simp

/-- The derivative of GPT-2's GELU lies in `[-0.8355, 1.8355]`. -/
theorem abs_deriv_geluTanh_le (x : ℝ) :
    |sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3))
      + x * (sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3))
        * (1 - sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3)))
        * (2 * √(2 / π) * (1 + 0.044715 * (3 * x ^ 2))))| ≤ 1.84 := by
  set c := 2 * √(2 / π) with hc
  have hc0 : 0 ≤ c := by positivity
  set g := c * (x + 0.044715 * x ^ 3) with hg
  set sg := sigmoid g with hsg
  have hs0 : 0 < sg := sigmoid_pos g
  have hs1 : sg < 1 := sigmoid_lt_one g
  -- `G σ(-G) ≤ 0.2785` for `G = |g|`
  have key : ∀ G : ℝ, 0 ≤ G → G * sigmoid (-G) ≤ 0.2785 := fun G hG => by
    have := div_one_add_exp_le_sharp G
    rw [sigmoid_def, neg_neg]
    calc G * (1 / (1 + Real.exp G)) = G / (1 + Real.exp G) := by ring
      _ ≤ 0.2785 := this
  rw [abs_le]
  rcases le_or_gt 0 x with hx | hx
  · -- `x ≥ 0`: the second term is between `0` and `3 g σ(-g)`
    have hg0 : 0 ≤ g := by positivity
    have hlin : x * c * (1 + 0.044715 * (3 * x ^ 2)) ≤ 3 * g := by
      rw [hg]
      nlinarith [mul_nonneg hc0 hx]
    have h1s : 1 - sg = sigmoid (-g) := by rw [sigmoid_neg]
    have hk := key g hg0
    have hterm0 : 0 ≤ x * (sg * (1 - sg) * (c * (1 + 0.044715 * (3 * x ^ 2)))) := by
      have : 0 ≤ 1 + 0.044715 * (3 * x ^ 2) := by positivity
      have : 0 ≤ 1 - sg := by linarith
      positivity
    have hterm : x * (sg * (1 - sg) * (c * (1 + 0.044715 * (3 * x ^ 2)))) ≤ 3 * 0.2785 := by
      have hA : 0 ≤ x * c * (1 + 0.044715 * (3 * x ^ 2)) := by
        have : 0 ≤ 1 + 0.044715 * (3 * x ^ 2) := by positivity
        positivity
      calc x * (sg * (1 - sg) * (c * (1 + 0.044715 * (3 * x ^ 2))))
          = (x * c * (1 + 0.044715 * (3 * x ^ 2))) * sg * (1 - sg) := by ring
        _ ≤ (x * c * (1 + 0.044715 * (3 * x ^ 2))) * 1 * (1 - sg) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1.le hA) (by linarith)
        _ ≤ (3 * g) * 1 * sigmoid (-g) := by
            rw [h1s]
            exact mul_le_mul_of_nonneg_right (by linarith) (sigmoid_pos _).le
        _ = 3 * (g * sigmoid (-g)) := by ring
        _ ≤ 3 * 0.2785 := by linarith
    constructor <;> nlinarith
  · -- `x < 0`: the second term is between `-3 G σ(-G)` and `0`, `G = -g`
    set G := -g with hG
    have hG0 : 0 ≤ G := by
      rw [hG, hg]
      have : x + 0.044715 * x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
      nlinarith
    have hsgG : sg = sigmoid (-G) := by rw [hG, neg_neg]
    have hlin : -x * c * (1 + 0.044715 * (3 * x ^ 2)) ≤ 3 * G := by
      rw [hG, hg]
      nlinarith [mul_nonneg hc0 (by linarith : (0 : ℝ) ≤ -x), sq_nonneg x]
    have hk := key G hG0
    have hterm0 : x * (sg * (1 - sg) * (c * (1 + 0.044715 * (3 * x ^ 2)))) ≤ 0 := by
      have : 0 ≤ sg * (1 - sg) * (c * (1 + 0.044715 * (3 * x ^ 2))) := by
        have : 0 ≤ 1 + 0.044715 * (3 * x ^ 2) := by positivity
        have : 0 ≤ 1 - sg := by linarith
        positivity
      nlinarith
    have hterm : -(3 * 0.2785) ≤ x * (sg * (1 - sg) * (c * (1 + 0.044715 * (3 * x ^ 2)))) := by
      have hA : 0 ≤ -x * c * (1 + 0.044715 * (3 * x ^ 2)) := by
        have : 0 ≤ 1 + 0.044715 * (3 * x ^ 2) := by positivity
        have : 0 ≤ -x := by linarith
        positivity
      have : (-x * c * (1 + 0.044715 * (3 * x ^ 2))) * sg * (1 - sg) ≤ 3 * 0.2785 :=
        calc (-x * c * (1 + 0.044715 * (3 * x ^ 2))) * sg * (1 - sg)
            ≤ (-x * c * (1 + 0.044715 * (3 * x ^ 2))) * sg * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA hs0.le)
          _ ≤ (3 * G) * sg * 1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlin hs0.le) zero_le_one
          _ = 3 * (G * sigmoid (-G)) := by rw [hsgG]; ring
          _ ≤ 3 * 0.2785 := by linarith
      nlinarith
    constructor <;> nlinarith

/-- **GPT-2's GELU is `1.84`-Lipschitz**: `|geluTanh x - geluTanh y| ≤ 1.84 |x - y|`. -/
theorem abs_geluTanh_sub_le (x y : ℝ) : |geluTanh x - geluTanh y| ≤ 1.84 * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.univ)
    (fun z _ => (hasDerivAt_geluTanh z).hasDerivWithinAt)
    (fun z _ => by rw [Real.norm_eq_abs]; exact abs_deriv_geluTanh_le z) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

end MechLib
