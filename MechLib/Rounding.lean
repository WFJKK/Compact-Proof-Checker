import MechLib.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Floating-point arithmetic: the standard error model

A deployed model runs in floating point (float32, bfloat16, float16), not in real numbers. The
standard model of a rounding `r` with unit roundoff `u` and underflow error `η` is
`|r x - x| ≤ u |x| + η` (`IsRounding`). For round-to-nearest, `u = 2⁻²⁴` in float32, `2⁻¹¹` in
float16 and `2⁻⁸` in bfloat16, and `η` is half the smallest subnormal; overflow is not modelled.

* A sum accumulated left to right, rounding after each addition (`flSum`), is within
  `((1 + u)ⁿ - 1) ∑|xᵢ| + n (1 + u)ⁿ η` of the exact sum (`abs_flSum_sub_le`; from any start,
  `abs_flSumFrom_sub_le`).
* A sum of rounded terms (the rounded products of a dot product, say) is within
  `((1 + u)ⁿ⁺¹ - 1) ∑|pᵢ| + 2n (1 + u)ⁿ η` of the exact sum (`abs_flSum_map_sub_le`).
* `(1 + u)ⁿ - 1 ≤ n u / (1 - n u)` when `n u < 1` (`one_add_pow_sub_one_le`): Higham's `γₙ`.

With a margin larger than twice the error, the floating-point model answers as the real one
(`MechLib.Margins`), so a proof about the real-number model carries over to the deployed one.
-/

namespace MechLib

/-- A rounding with unit roundoff `u` and underflow error `η`: `|r x - x| ≤ u |x| + η`. -/
def IsRounding (u η : ℝ) (r : ℝ → ℝ) : Prop := ∀ x, |r x - x| ≤ u * |x| + η

/-- A sum accumulated left to right from `a`, rounding after each addition. -/
def flSumFrom (r : ℝ → ℝ) : ℝ → List ℝ → ℝ
  | a, [] => a
  | a, x :: xs => flSumFrom r (r (a + x)) xs

/-- A sum accumulated left to right from `0`, rounding after each addition. -/
def flSum (r : ℝ → ℝ) (xs : List ℝ) : ℝ := flSumFrom r 0 xs

theorem flSumFrom_nil (r : ℝ → ℝ) (a : ℝ) : flSumFrom r a [] = a := rfl

theorem flSumFrom_cons (r : ℝ → ℝ) (a x : ℝ) (xs : List ℝ) :
    flSumFrom r a (x :: xs) = flSumFrom r (r (a + x)) xs := rfl

/-- **Rounding errors in a sum, from any start.** If the floating start `T` is within `e` of the
exact start `S` and `|S| ≤ A`, then after the terms `xs` the floating sum is within
`(1 + u)ⁿ e + ((1 + u)ⁿ - 1)(A + ∑|xᵢ|) + n (1 + u)ⁿ η` of `S + ∑ xᵢ`. -/
theorem abs_flSumFrom_sub_le {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {r : ℝ → ℝ}
    (hr : IsRounding u η r) (xs : List ℝ) :
    ∀ T S e A : ℝ, |T - S| ≤ e → |S| ≤ A →
      |flSumFrom r T xs - (S + xs.sum)| ≤
        (1 + u) ^ xs.length * e + ((1 + u) ^ xs.length - 1) * (A + (xs.map abs).sum)
          + xs.length * (1 + u) ^ xs.length * η := by
  induction xs with
  | nil =>
    intro T S e A hTS _
    simpa [flSumFrom_nil] using hTS
  | cons x xs ih =>
    intro T S e A hTS hSA
    have he : 0 ≤ e := (abs_nonneg _).trans hTS
    have hA : 0 ≤ A := (abs_nonneg _).trans hSA
    -- one step: the new accumulators
    have hstep : |r (T + x) - (S + x)| ≤ (1 + u) * e + u * (A + |x|) + η := by
      have h1 := hr (T + x)
      have h2 : |T + x| ≤ |S + x| + e := by
        calc |T + x| = |(S + x) + (T - S)| := by ring_nf
          _ ≤ |S + x| + |T - S| := abs_add_le _ _
          _ ≤ |S + x| + e := by linarith
      have h3 : |S + x| ≤ A + |x| := (abs_add_le _ _).trans (by linarith)
      calc |r (T + x) - (S + x)| = |(r (T + x) - (T + x)) + (T - S)| := by ring_nf
        _ ≤ |r (T + x) - (T + x)| + |T - S| := abs_add_le _ _
        _ ≤ (u * |T + x| + η) + e := by linarith
        _ ≤ (u * (A + |x| + e) + η) + e := by nlinarith
        _ = (1 + u) * e + u * (A + |x|) + η := by ring
    have hS' : |S + x| ≤ A + |x| := (abs_add_le _ _).trans (by linarith)
    have hrec := ih (r (T + x)) (S + x) ((1 + u) * e + u * (A + |x|) + η) (A + |x|) hstep hS'
    rw [flSumFrom_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]
    set n := xs.length
    set P := (1 + u) ^ n with hP
    set B := (xs.map abs).sum with hB
    have hP1 : 1 ≤ P := one_le_pow₀ (by linarith)
    have hB0 : 0 ≤ B := List.sum_nonneg (by simp)
    have hx0 : 0 ≤ |x| := abs_nonneg x
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e1 : S + (x + xs.sum) = S + x + xs.sum := by ring
    rw [e1]
    refine hrec.trans ?_
    rw [pow_succ, ← hP]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 hP1) hB0, mul_nonneg hu hB0, mul_nonneg hu hx0,
      mul_nonneg (mul_nonneg hn0 (by linarith : (0 : ℝ) ≤ P)) (mul_nonneg hu hη),
      mul_nonneg (by linarith : (0 : ℝ) ≤ P) hη,
      mul_nonneg (mul_nonneg hu hη) (by linarith : (0 : ℝ) ≤ P),
      mul_nonneg hu hA, mul_nonneg (sub_nonneg.2 hP1) hx0, mul_nonneg (sub_nonneg.2 hP1) hA,
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ P) hu) hA,
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ P) hu) hx0,
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ P) hu) hB0]

/-- **Rounding errors in a sum.** A sum accumulated left to right, rounding after each addition, is
within `((1 + u)ⁿ - 1) ∑|xᵢ| + n (1 + u)ⁿ η` of the exact sum. -/
theorem abs_flSum_sub_le {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {r : ℝ → ℝ}
    (hr : IsRounding u η r) (xs : List ℝ) :
    |flSum r xs - xs.sum| ≤
      ((1 + u) ^ xs.length - 1) * (xs.map abs).sum + xs.length * (1 + u) ^ xs.length * η := by
  have h := abs_flSumFrom_sub_le hu hη hr xs 0 0 0 0 (by simp) (by simp)
  simpa [flSum] using h

/-- **Rounding errors in a sum of rounded terms** (a dot product with rounded products): within
`((1 + u)ⁿ⁺¹ - 1) ∑|pᵢ| + 2n (1 + u)ⁿ η` of the exact sum. -/
theorem abs_flSum_map_sub_le {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {r : ℝ → ℝ}
    (hr : IsRounding u η r) (ps : List ℝ) :
    |flSum r (ps.map r) - ps.sum| ≤
      ((1 + u) ^ (ps.length + 1) - 1) * (ps.map abs).sum
        + 2 * ps.length * (1 + u) ^ ps.length * η := by
  set n := ps.length
  have hsum := abs_flSum_sub_le hu hη hr (ps.map r)
  rw [List.length_map] at hsum
  -- the rounded terms against the exact ones
  have hterms : |(ps.map r).sum - ps.sum| ≤ u * (ps.map abs).sum + n * η := by
    have key : ∀ qs : List ℝ, |(qs.map r).sum - qs.sum| ≤ u * (qs.map abs).sum + qs.length * η := by
      intro qs
      induction qs with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hq := hr q
        calc |r q + (qs.map r).sum - (q + qs.sum)|
            = |(r q - q) + ((qs.map r).sum - qs.sum)| := by ring_nf
          _ ≤ |r q - q| + |(qs.map r).sum - qs.sum| := abs_add_le _ _
          _ ≤ (u * |q| + η) + (u * (qs.map abs).sum + qs.length * η) := add_le_add hq ih
          _ = u * (|q| + (qs.map abs).sum) + ((qs.length : ℕ) + 1 : ℕ) * η := by push_cast; ring
    exact key ps
  have habs : ((ps.map r).map abs).sum ≤ (1 + u) * (ps.map abs).sum + n * η := by
    have key : ∀ qs : List ℝ,
        ((qs.map r).map abs).sum ≤ (1 + u) * (qs.map abs).sum + qs.length * η := by
      intro qs
      induction qs with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hq := hr q
        have : |r q| ≤ (1 + u) * |q| + η := by
          have := abs_sub_abs_le_abs_sub (r q) q
          linarith
        push_cast
        linarith
    exact key ps
  set P := (1 + u) ^ n with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by linarith)
  have hB0 : 0 ≤ (ps.map abs).sum := List.sum_nonneg (by simp)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc |flSum r (ps.map r) - ps.sum|
      = |(flSum r (ps.map r) - (ps.map r).sum) + ((ps.map r).sum - ps.sum)| := by ring_nf
    _ ≤ |flSum r (ps.map r) - (ps.map r).sum| + |(ps.map r).sum - ps.sum| := abs_add_le _ _
    _ ≤ ((P - 1) * ((ps.map r).map abs).sum + n * P * η) + (u * (ps.map abs).sum + n * η) :=
        add_le_add hsum hterms
    _ ≤ ((P - 1) * ((1 + u) * (ps.map abs).sum + n * η) + n * P * η)
          + (u * (ps.map abs).sum + n * η) := by
        gcongr
    _ = ((1 + u) ^ (n + 1) - 1) * (ps.map abs).sum + 2 * n * P * η := by
        rw [pow_succ, ← hP]
        ring

/-- Higham's `γₙ`: `(1 + u)ⁿ - 1 ≤ n u / (1 - n u)` when `0 ≤ u` and `n u < 1`. -/
theorem one_add_pow_sub_one_le {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hnu : n * u < 1) :
    (1 + u) ^ n - 1 ≤ n * u / (1 - n * u) := by
  have hpos : 0 < 1 - n * u := by linarith
  have h1 : (1 + u) ^ n ≤ Real.exp (n * u) := by
    calc (1 + u) ^ n ≤ Real.exp u ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp u]) n
      _ = Real.exp (n * u) := by rw [← Real.exp_nat_mul]
  have h2 : Real.exp (n * u) * (1 - n * u) ≤ 1 := by
    have := Real.add_one_le_exp (-(n * u))
    calc Real.exp (n * u) * (1 - n * u) ≤ Real.exp (n * u) * Real.exp (-(n * u)) := by
          gcongr
          linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp (n * u) ≤ 1 / (1 - n * u) := by
    rw [le_div_iff₀ hpos]
    linarith
  calc (1 + u) ^ n - 1 ≤ 1 / (1 - n * u) - 1 := by linarith
    _ = n * u / (1 - n * u) := by
        field_simp
        ring

end MechLib
