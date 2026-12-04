import MechLib.ReLU

/-!
# A quantity kept as a linear form plus an error

Write "`q` is within `e` of `A`" for `|q - A| ≤ e`, where `A` is a linear form in the inputs
that one keeps symbolically. Such bounds are closed under the operations of a network:

* sums: `abs_add_sub_add_le` (the errors add);
* multiples: `abs_mul_sub_mul_le` (the error is scaled by `|k|`);
* ReLU on a range `l ≤ q ≤ u` that contains zero: `relu q` is within `μ` of `t * q + μ`, with
  slope `t = u / (u - l)` and `μ = -(u * l) / (u - l) / 2` (`abs_relu_sub_affine_le`); together
  with a form for `q`, `relu q` is within `μ + t * e` of `t * A + μ`
  (`abs_relu_sub_le_of_abs_sub_le`);
* back to a range: `le_of_abs_sub_le`, `ge_of_abs_sub_le`.

Unlike a range for every quantity, a linear form remembers which inputs a quantity depends on, so
differences of two quantities that share inputs come out tighter.
-/

namespace MechLib

/-- Errors add under sums. -/
theorem abs_add_sub_add_le {q₁ q₂ A₁ A₂ e₁ e₂ : ℝ} (h₁ : |q₁ - A₁| ≤ e₁) (h₂ : |q₂ - A₂| ≤ e₂) :
    |(q₁ + q₂) - (A₁ + A₂)| ≤ e₁ + e₂ := by
  have e : (q₁ + q₂) - (A₁ + A₂) = (q₁ - A₁) + (q₂ - A₂) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- Errors add under differences. -/
theorem abs_sub_sub_sub_le {q₁ q₂ A₁ A₂ e₁ e₂ : ℝ} (h₁ : |q₁ - A₁| ≤ e₁) (h₂ : |q₂ - A₂| ≤ e₂) :
    |(q₁ - q₂) - (A₁ - A₂)| ≤ e₁ + e₂ := by
  have e : (q₁ - q₂) - (A₁ - A₂) = (q₁ - A₁) + -(q₂ - A₂) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add h₁ ?_)
  rwa [abs_neg]

/-- A multiple scales the error. -/
theorem abs_mul_sub_mul_le {q A e : ℝ} (h : |q - A| ≤ e) (k : ℝ) : |k * q - k * A| ≤ |k| * e := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg k)

/-- From a form back to an upper bound. -/
theorem le_of_abs_sub_le {q A e : ℝ} (h : |q - A| ≤ e) : q ≤ A + e := by
  linarith [(abs_le.1 h).2]

/-- From a form back to a lower bound. -/
theorem ge_of_abs_sub_le {q A e : ℝ} (h : |q - A| ≤ e) : A - e ≤ q := by
  linarith [(abs_le.1 h).1]

/-- ReLU on a range that contains zero is within `μ` of the line `t * x + μ`, with slope
`t = u / (u - l)` and `μ = -(u * l) / (u - l) / 2`. -/
theorem abs_relu_sub_affine_le {l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) (hl0 : l ≤ 0) (hu0 : 0 ≤ u)
    (hlu : l < u) :
    |relu x - (u / (u - l) * x + -(u * l) / (u - l) / 2)| ≤ -(u * l) / (u - l) / 2 := by
  have hpos : 0 < u - l := sub_pos.2 hlu
  have ht0 : 0 ≤ u / (u - l) := div_nonneg hu0 hpos.le
  have ht1 : u / (u - l) ≤ 1 := by rw [div_le_one hpos]; linarith
  have hlow := mul_le_relu ht0 ht1 x
  have hup := relu_le_chord_of_nonpos_of_nonneg hl hu hl0 hu0 hlu
  have e : u * (x - l) / (u - l) = u / (u - l) * x + -(u * l) / (u - l) := by
    field_simp
    ring
  rw [e] at hup
  rw [abs_le]
  constructor <;> linarith

/-- ReLU of a quantity kept as a linear form: if `q` is within `e` of `A` and `l ≤ q ≤ u` with
`l ≤ 0 ≤ u`, then `relu q` is within `μ + t * e` of `t * A + μ`. -/
theorem abs_relu_sub_le_of_abs_sub_le {q A e l u : ℝ} (h : |q - A| ≤ e) (hl : l ≤ q) (hu : q ≤ u)
    (hl0 : l ≤ 0) (hu0 : 0 ≤ u) (hlu : l < u) :
    |relu q - (u / (u - l) * A + -(u * l) / (u - l) / 2)|
      ≤ -(u * l) / (u - l) / 2 + u / (u - l) * e := by
  have hpos : 0 < u - l := sub_pos.2 hlu
  have ht0 : 0 ≤ u / (u - l) := div_nonneg hu0 hpos.le
  have h1 := abs_relu_sub_affine_le hl hu hl0 hu0 hlu
  have h2 := abs_mul_sub_mul_le h (u / (u - l))
  rw [abs_of_nonneg ht0] at h2
  have e' : relu q - (u / (u - l) * A + -(u * l) / (u - l) / 2) =
      (relu q - (u / (u - l) * q + -(u * l) / (u - l) / 2))
        + (u / (u - l) * q - u / (u - l) * A) := by ring
  rw [e']
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end MechLib
