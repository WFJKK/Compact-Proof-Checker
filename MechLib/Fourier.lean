import MechLib.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Waves over a whole period

For frequency `m` on `n` points (as in arithmetic modulo `n`):

* `sum_cos_period_eq_zero`: `∑ k < n, cos (2 * π * m / n * k + b) = 0` when `n` does not divide
  `m`: a cosine wave sums to zero over a whole number of periods, whatever its phase `b`;
* `sum_cos_sq_period`: the squares sum to `n / 2` when `n` does not divide `2 * m`;
* products to sums: `cos_mul_cos`, `sin_mul_sin`, `sin_mul_cos`.

Mathlib has the closed form of the sum for any step (`Real.sum_cos`, `Real.sin_mul_sum_cos`), the
addition formulas (`Real.cos_add`, `Real.sin_add`) and the discrete Fourier transform on `ZMod N`
(`ZMod.dft`, in `Mathlib/Analysis/Fourier/ZMod.lean`).
-/

namespace MechLib

open Finset

/-- A cosine wave sums to zero over a whole number of periods: for frequency `m` on `n` points,
with `n` not dividing `m`. -/
theorem sum_cos_period_eq_zero {n : ℕ} {m : ℤ} (hn : 0 < n) (hm : ¬(n : ℤ) ∣ m) (b : ℝ) :
    ∑ k ∈ range n, Real.cos (2 * Real.pi * m / n * k + b) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := Real.sin_mul_sum_cos n (2 * Real.pi * m / n) b
  have e : (n : ℝ) * (2 * Real.pi * m / n) / 2 = m * Real.pi := by
    field_simp
  rw [e, Real.sin_int_mul_pi, zero_mul] at h
  have hne : Real.sin (2 * Real.pi * m / n / 2) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
    apply hm
    have h1 : (k : ℝ) * Real.pi * n = Real.pi * m := by
      rw [hk]
      field_simp
    have h2 : Real.pi * ((k : ℝ) * n) = Real.pi * m := by
      rw [← h1]
      ring
    have h3 : (k : ℝ) * n = m := mul_left_cancel₀ Real.pi_pos.ne' h2
    refine ⟨k, ?_⟩
    have h4 : (m : ℝ) = (n : ℝ) * k := by rw [← h3]; ring
    exact_mod_cast h4
  exact (mul_eq_zero.1 h).resolve_left hne

/-- `cos x * cos y = (cos (x - y) + cos (x + y)) / 2`. -/
theorem cos_mul_cos (x y : ℝ) :
    Real.cos x * Real.cos y = (Real.cos (x - y) + Real.cos (x + y)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- `sin x * sin y = (cos (x - y) - cos (x + y)) / 2`. -/
theorem sin_mul_sin (x y : ℝ) :
    Real.sin x * Real.sin y = (Real.cos (x - y) - Real.cos (x + y)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- `sin x * cos y = (sin (x + y) + sin (x - y)) / 2`. -/
theorem sin_mul_cos (x y : ℝ) :
    Real.sin x * Real.cos y = (Real.sin (x + y) + Real.sin (x - y)) / 2 := by
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- The squares of a cosine wave over a whole number of periods sum to `n / 2`, when `n` does not
divide `2 * m`. -/
theorem sum_cos_sq_period {n : ℕ} {m : ℤ} (hn : 0 < n) (hm : ¬(n : ℤ) ∣ 2 * m) (b : ℝ) :
    ∑ k ∈ range n, Real.cos (2 * Real.pi * m / n * k + b) ^ 2 = n / 2 := by
  have h := sum_cos_period_eq_zero hn hm (2 * b)
  have e : ∀ k ∈ range n, Real.cos (2 * Real.pi * m / n * k + b) ^ 2 =
      1 / 2 + Real.cos (2 * Real.pi * (2 * m : ℤ) / n * k + 2 * b) / 2 := by
    intro k _
    rw [Real.cos_sq]
    congr 2
    push_cast
    ring
  have hc : ∑ k ∈ range n, Real.cos (2 * Real.pi * (2 * m : ℤ) / n * k + 2 * b) / 2 = 0 := by
    rw [← Finset.sum_div, h, zero_div]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, hc, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

end MechLib
