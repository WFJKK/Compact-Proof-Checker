import MechLib.Rounding
import MechLib.GeluTanh

/-!
# Floating-point errors of exp, tanh, square root, division, softmax and GELU

`MechLib.Rounding` bounds the rounding errors of sums and dot products. A model also calls `exp`
(softmax), `tanh` (GPT-2's GELU), `√` and `/` (LayerNorm, softmax). An implementation `g` of `f` has
relative error `u` and absolute error `η` when `|g x - f x| ≤ u |f x| + η` (`IsApprox`): a correctly
rounded operation has the unit roundoff (`isApprox_comp`), a library `exp` or `tanh` a few units in
the last place.

* `exp` of a moved argument: `|exp a' - exp a| ≤ exp a (e^|a' - a| - 1)`
  (`abs_exp_sub_exp_le`); with an implementation of `exp` (`abs_approx_exp_sub_le`) and a rounded
  argument (`abs_approx_exp_round_sub_le`).
* `tanh` is 1-Lipschitz (`abs_tanh_sub_tanh_le`); an implementation at a moved argument
  (`abs_approx_tanh_sub_le`).
* A quotient with moved numerator and denominator (`abs_div_sub_div_le`), a square root with a
  moved argument (`abs_sqrt_sub_sqrt_le`): the steps of LayerNorm.
* **Softmax in floating point**: numerators within `ε` of `e^(zᵢ - m)`, the sum within `ε_S < 1` of
  the exact one (which is at least 1 when `m` is the largest score), and a rounded division give
  every weight within `(1 + u)(ε + ε_S)/(1 - ε_S) + u + η` (`abs_round_div_sub_le`).
* **GELU in floating point**: with `tanh` of the inner argument computed within `δ`, GPT-2's GELU is
  computed within `|x| δ / 2` (`abs_half_mul_one_add_sub_geluTanh_le`).
-/

namespace MechLib

open Real

/-- An implementation `g` of `f` with relative error `u` and absolute error `η`. -/
def IsApprox (u η : ℝ) (g f : ℝ → ℝ) : Prop := ∀ x, |g x - f x| ≤ u * |f x| + η

/-- A rounded operation approximates the exact one with the rounding's errors. -/
theorem isApprox_comp {u η : ℝ} {r : ℝ → ℝ} (hr : IsRounding u η r) (f : ℝ → ℝ) :
    IsApprox u η (r ∘ f) f := fun x => hr (f x)

/-- `|e^d - 1| ≤ e^|d| - 1`. -/
theorem abs_exp_sub_one_le (d : ℝ) : |exp d - 1| ≤ exp |d| - 1 := by
  rcases le_or_gt 0 d with hd | hd
  · rw [abs_of_nonneg hd, abs_of_nonneg (by linarith [add_one_le_exp d])]
  · have hlt : exp d < 1 := by simpa using Real.exp_lt_exp.2 hd
    rw [abs_of_neg hd, abs_of_nonpos (by linarith)]
    have h1 : exp d * exp (-d) = 1 := by rw [← exp_add]; simp
    have h2 : 0 < exp d := exp_pos d
    nlinarith [sq_nonneg (exp d - 1), exp_pos (-d)]

/-- `exp` of a moved argument: `|e^a' - e^a| ≤ e^a (e^|a' - a| - 1)`. -/
theorem abs_exp_sub_exp_le (a a' : ℝ) : |exp a' - exp a| ≤ exp a * (exp |a' - a| - 1) := by
  have e : exp a' - exp a = exp a * (exp (a' - a) - 1) := by
    rw [mul_sub, ← exp_add]
    ring_nf
  rw [e, abs_mul, abs_of_pos (exp_pos a)]
  exact mul_le_mul_of_nonneg_left (abs_exp_sub_one_le _) (exp_pos a).le

/-- An implementation `E` of `exp` at a moved argument:
`|E a' - e^a| ≤ e^a ((1 + uₑ) e^|a' - a| - 1) + ηₑ`. -/
theorem abs_approx_exp_sub_le {uₑ ηₑ : ℝ} {E : ℝ → ℝ} (hE : IsApprox uₑ ηₑ E exp) (hu : 0 ≤ uₑ)
    (a a' : ℝ) : |E a' - exp a| ≤ exp a * ((1 + uₑ) * exp |a' - a| - 1) + ηₑ := by
  have h1 := hE a'
  rw [abs_of_pos (exp_pos a')] at h1
  have h2 := abs_exp_sub_exp_le a a'
  have h3 : exp a' ≤ exp a * exp |a' - a| := by
    rw [← exp_add]
    exact exp_le_exp.2 (by linarith [le_abs_self (a' - a)])
  calc |E a' - exp a| = |(E a' - exp a') + (exp a' - exp a)| := by ring_nf
    _ ≤ |E a' - exp a'| + |exp a' - exp a| := abs_add_le _ _
    _ ≤ (uₑ * exp a' + ηₑ) + exp a * (exp |a' - a| - 1) := add_le_add h1 h2
    _ ≤ (uₑ * (exp a * exp |a' - a|) + ηₑ) + exp a * (exp |a' - a| - 1) := by gcongr
    _ = exp a * ((1 + uₑ) * exp |a' - a| - 1) + ηₑ := by ring

/-- `exp` computed at a rounded argument: with `r` a rounding (`u`, `η`) and `E` an implementation
(`uₑ`, `ηₑ`), `|E (r a) - e^a| ≤ e^a ((1 + uₑ) e^(u|a| + η) - 1) + ηₑ`. -/
theorem abs_approx_exp_round_sub_le {u η uₑ ηₑ : ℝ} {r E : ℝ → ℝ} (hr : IsRounding u η r)
    (hE : IsApprox uₑ ηₑ E exp) (hu : 0 ≤ uₑ) (a : ℝ) :
    |E (r a) - exp a| ≤ exp a * ((1 + uₑ) * exp (u * |a| + η) - 1) + ηₑ := by
  refine (abs_approx_exp_sub_le hE hu a (r a)).trans ?_
  gcongr
  exact hr a

/-- `tanh` is 1-Lipschitz. -/
theorem abs_tanh_sub_tanh_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  -- the sigmoid is 1/4-Lipschitz
  have hσ : ∀ x y : ℝ, |sigmoid x - sigmoid y| ≤ 1 / 4 * |x - y| := by
    intro x y
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.univ)
      (C := 1 / 4) (fun z _ => (hasDerivAt_sigmoid z).hasDerivWithinAt)
      (fun z _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sigmoid_pos z).le
          (by linarith [sigmoid_lt_one z]))]
        nlinarith [sq_nonneg (sigmoid z - 1 / 2)])
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using h
  rw [tanh_eq_sigmoid, tanh_eq_sigmoid]
  have := hσ (2 * a) (2 * b)
  calc |2 * sigmoid (2 * a) - 1 - (2 * sigmoid (2 * b) - 1)|
      = 2 * |sigmoid (2 * a) - sigmoid (2 * b)| := by
        rw [show 2 * sigmoid (2 * a) - 1 - (2 * sigmoid (2 * b) - 1) =
          2 * (sigmoid (2 * a) - sigmoid (2 * b)) by ring, abs_mul, abs_two]
    _ ≤ 2 * (1 / 4 * |2 * a - 2 * b|) := by gcongr
    _ = |a - b| := by
        rw [show 2 * a - 2 * b = 2 * (a - b) by ring, abs_mul, abs_two]
        ring

/-- An implementation `T` of `tanh` at a moved argument: `|T a' - tanh a| ≤ uₜ + ηₜ + |a' - a|`. -/
theorem abs_approx_tanh_sub_le {uₜ ηₜ : ℝ} {T : ℝ → ℝ} (hT : IsApprox uₜ ηₜ T Real.tanh)
    (hu : 0 ≤ uₜ) (a a' : ℝ) : |T a' - Real.tanh a| ≤ uₜ + ηₜ + |a' - a| := by
  have h1 := hT a'
  have h2 : |Real.tanh a'| ≤ 1 := (abs_tanh_lt_one a').le
  calc |T a' - Real.tanh a| = |(T a' - Real.tanh a') + (Real.tanh a' - Real.tanh a)| := by ring_nf
    _ ≤ |T a' - Real.tanh a'| + |Real.tanh a' - Real.tanh a| := abs_add_le _ _
    _ ≤ (uₜ * |Real.tanh a'| + ηₜ) + |a' - a| := add_le_add h1 (abs_tanh_sub_tanh_le a' a)
    _ ≤ uₜ + ηₜ + |a' - a| := by nlinarith

/-- A quotient with moved numerator and denominator:
`|x'/y' - x/y| ≤ (|x' - x| + |x/y| |y' - y|) / y'` for `y, y' > 0`. -/
theorem abs_div_sub_div_le {x x' y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    |x' / y' - x / y| ≤ (|x' - x| + |x / y| * |y' - y|) / y' := by
  have e : x' / y' - x / y = ((x' - x) - x / y * (y' - y)) / y' := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hy']
  gcongr
  calc |x' - x - x / y * (y' - y)| ≤ |x' - x| + |x / y * (y' - y)| := abs_sub _ _
    _ = |x' - x| + |x / y| * |y' - y| := by rw [abs_mul]

/-- A square root with a moved argument: `|√a' - √a| ≤ |a' - a| / √a` for `a > 0`, `a' ≥ 0`. -/
theorem abs_sqrt_sub_sqrt_le {a a' : ℝ} (ha : 0 < a) (ha' : 0 ≤ a') :
    |√a' - √a| ≤ |a' - a| / √a := by
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hsa' : 0 ≤ √a' := Real.sqrt_nonneg a'
  have e : √a' - √a = (a' - a) / (√a' + √a) := by
    field_simp
    have h1 := Real.sq_sqrt ha'
    have h2 := Real.sq_sqrt ha.le
    nlinarith
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < √a' + √a by linarith)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hsa (by linarith)

/-- **Softmax in floating point.** Numerators `e'` within `ε` of `e ≥ 0`, a sum `S'` within
`ε_S < 1` of `S ≥ max(1, e)` (the exact sum of the `e^(zⱼ - m)`, at least 1 when `m` is the largest
score), and the division rounded (`u`, `η`): the computed weight is within
`(1 + u)(ε + ε_S)/(1 - ε_S) + u + η` of `e/S`. -/
theorem abs_round_div_sub_le {u η : ℝ} {r : ℝ → ℝ} (hr : IsRounding u η r) (hu : 0 ≤ u)
    {e e' S S' ε εS : ℝ} (he0 : 0 ≤ e) (heS : e ≤ S) (hS : 1 ≤ S) (hεS : εS < 1)
    (he : |e' - e| ≤ ε) (hSS : |S' - S| ≤ εS) :
    |r (e' / S') - e / S| ≤ (1 + u) * ((ε + εS) / (1 - εS)) + u + η := by
  have hS0 : 0 < S := by linarith
  have hS'1 : 1 - εS ≤ S' := by linarith [(abs_le.1 hSS).1]
  have hεS0 : 0 < 1 - εS := by linarith
  have hS'0 : 0 < S' := by linarith
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans he
  have hεS0' : 0 ≤ εS := (abs_nonneg _).trans hSS
  have hp : |e / S| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg he0 hS0.le), div_le_one hS0]
    exact heS
  -- the quotient before rounding
  have hq : |e' / S' - e / S| ≤ (ε + εS) / (1 - εS) := by
    refine (abs_div_sub_div_le hS0 hS'0).trans ?_
    calc (|e' - e| + |e / S| * |S' - S|) / S' ≤ (ε + 1 * εS) / S' := by
          gcongr
      _ ≤ (ε + 1 * εS) / (1 - εS) := by gcongr
      _ = (ε + εS) / (1 - εS) := by ring
  have hqabs : |e' / S'| ≤ 1 + (ε + εS) / (1 - εS) := by
    have := abs_sub_abs_le_abs_sub (e' / S') (e / S)
    linarith
  have hround := hr (e' / S')
  calc |r (e' / S') - e / S| = |(r (e' / S') - e' / S') + (e' / S' - e / S)| := by ring_nf
    _ ≤ |r (e' / S') - e' / S'| + |e' / S' - e / S| := abs_add_le _ _
    _ ≤ (u * |e' / S'| + η) + (ε + εS) / (1 - εS) := add_le_add hround hq
    _ ≤ (u * (1 + (ε + εS) / (1 - εS)) + η) + (ε + εS) / (1 - εS) := by gcongr
    _ = (1 + u) * ((ε + εS) / (1 - εS)) + u + η := by ring

/-- **GPT-2's GELU in floating point.** If `t'` is within `δ` of `tanh` of the inner argument, then
`x/2 · (1 + t')` is within `|x| δ / 2` of `geluTanh x`. -/
theorem abs_half_mul_one_add_sub_geluTanh_le {x t' δ : ℝ}
    (ht : |t' - Real.tanh (√(2 / π) * (x + 0.044715 * x ^ 3))| ≤ δ) :
    |x / 2 * (1 + t') - geluTanh x| ≤ |x| * δ / 2 := by
  rw [geluTanh_def]
  have e : x / 2 * (1 + t') - x / 2 * (1 + Real.tanh (√(2 / π) * (x + 0.044715 * x ^ 3))) =
      x / 2 * (t' - Real.tanh (√(2 / π) * (x + 0.044715 * x ^ 3))) := by ring
  rw [e, abs_mul, abs_div, abs_two]
  calc |x| / 2 * |t' - Real.tanh (√(2 / π) * (x + 0.044715 * x ^ 3))| ≤ |x| / 2 * δ := by gcongr
    _ = |x| * δ / 2 := by ring

end MechLib
