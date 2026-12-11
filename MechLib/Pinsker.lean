import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Pinsker's inequality for distributions on a finite set

Distributions `p` and `q` on a finite set `s` (nonnegative, each summing to 1), with `q i = 0`
only where `p i = 0`. `kl s p q = ∑ i ∈ s, p i * log (p i / q i)` is the Kullback–Leibler
divergence of `p` from `q`, and `tvDist s p q` is half the sum of `|p i - q i|`, the total
variation distance.

* Pinsker: `(∑ i ∈ s, |p i - q i|) ^ 2 ≤ 2 * kl s p q` (`sq_sum_abs_sub_le_two_mul_kl`), that is
  `2 * tvDist s p q ^ 2 ≤ kl s p q` (`two_mul_tvDist_sq_le_kl`).
* Events: for `A ⊆ s`, `|∑ i ∈ A, p i - ∑ i ∈ A, q i|` is at most `tvDist s p q`
  (`abs_sum_sub_le_tvDist`, needing only equal totals), so at most `√(kl s p q / 2)`
  (`abs_sum_sub_le_sqrt_kl`).
* Gibbs: `0 ≤ kl s p q` (`kl_nonneg`).

The proof: `x log x + 1 - x` (Mathlib's `InformationTheory.klFun`, not imported here) is at least
`3 (x - 1)² / (2 (x + 2))` for `x ≥ 0` (`three_mul_sq_div_le_mul_log_add_one_sub`). The difference
is 0 at `x = 1`, falls before it and rises after it: its derivative
`log x - 3 (x - 1) (x + 5) / (2 (x + 2)²)` is 0 at `x = 1` and increasing, with derivative
`(x - 1)² (x + 8) / (x (x + 2)³)`. Weighted by `q i` this gives
`(3 / 2) (p i - q i)² / (p i + 2 q i) ≤ p i log (p i / q i) - p i + q i`
(`three_mul_sq_div_le_mul_log`), and the Cauchy–Schwarz inequality with `∑ (p i + 2 q i) = 3`
finishes.
-/

namespace MechLib

open Real Finset

section Pointwise

/-- The derivative of the gap `x log x + 1 - x - 3 (x - 1)² / (2 (x + 2))`. -/
private noncomputable def pinskerG (x : ℝ) : ℝ :=
  log x - 3 * ((x - 1) * (x + 5)) / (2 * (x + 2) ^ 2)

/-- The gap in the pointwise bound. -/
private noncomputable def pinskerK (x : ℝ) : ℝ :=
  x * log x + 1 - x - 3 * (x - 1) ^ 2 / (2 * (x + 2))

private theorem pinskerG_one : pinskerG 1 = 0 := by simp [pinskerG]

private theorem pinskerK_one : pinskerK 1 = 0 := by simp [pinskerK]

private theorem hasDerivAt_pinskerG {x : ℝ} (hx : 0 < x) :
    HasDerivAt pinskerG (x⁻¹ - 27 / (x + 2) ^ 3) x := by
  have hx2 : x + 2 ≠ 0 := by linarith
  have hd : 2 * (x + 2) ^ 2 ≠ 0 := by positivity
  have hN : HasDerivAt (fun y : ℝ => 3 * ((y - 1) * (y + 5))) (3 * (2 * x + 4)) x := by
    have := (((hasDerivAt_id' x).sub_const 1).mul ((hasDerivAt_id' x).add_const 5)).const_mul 3
    convert this using 1
    ring
  have hD : HasDerivAt (fun y : ℝ => 2 * (y + 2) ^ 2) (4 * (x + 2)) x := by
    have := (((hasDerivAt_id' x).add_const 2).pow 2).const_mul 2
    convert this using 1
    push_cast
    ring
  have h := (Real.hasDerivAt_log hx.ne').sub (hN.div hD hd)
  change HasDerivAt (fun y => log y - 3 * ((y - 1) * (y + 5)) / (2 * (y + 2) ^ 2)) _ x
  convert h using 1
  field_simp
  ring

private theorem pinskerG_monotoneOn : MonotoneOn pinskerG (Set.Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x⁻¹ - 27 / (x + 2) ^ 3)
    (convex_Ioi 0) (fun x hx => (hasDerivAt_pinskerG hx).continuousAt.continuousWithinAt)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ioi] at hx
    exact (hasDerivAt_pinskerG hx).hasDerivWithinAt
  · rw [interior_Ioi] at hx
    have hx : (0 : ℝ) < x := hx
    have key : 27 * x ≤ (x + 2) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (x - 1)) (by linarith : (0 : ℝ) ≤ x + 8)]
    have h3 : (0 : ℝ) < (x + 2) ^ 3 := by positivity
    change 0 ≤ x⁻¹ - 27 / (x + 2) ^ 3
    rw [sub_nonneg, div_le_iff₀ h3, inv_mul_eq_div, le_div_iff₀ hx]
    linarith

private theorem hasDerivAt_pinskerK {x : ℝ} (hx : 0 < x) : HasDerivAt pinskerK (pinskerG x) x := by
  have hx2 : x + 2 ≠ 0 := by linarith
  have hd : 2 * (x + 2) ≠ 0 := by positivity
  have hN : HasDerivAt (fun y : ℝ => 3 * (y - 1) ^ 2) (6 * (x - 1)) x := by
    have := (((hasDerivAt_id' x).sub_const 1).pow 2).const_mul 3
    convert this using 1
    push_cast
    ring
  have hD : HasDerivAt (fun y : ℝ => 2 * (y + 2)) 2 x := by
    have := ((hasDerivAt_id' x).add_const 2).const_mul 2
    convert this using 1
    ring
  have h := ((((hasDerivAt_mul_log hx.ne').add_const 1).sub (hasDerivAt_id' x))).sub
    (hN.div hD hd)
  change HasDerivAt (fun y => y * log y + 1 - y - 3 * (y - 1) ^ 2 / (2 * (y + 2))) (pinskerG x) x
  convert h using 1
  simp only [pinskerG]
  field_simp
  ring

private theorem pinskerK_monotoneOn : MonotoneOn pinskerK (Set.Ici 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := pinskerG) (convex_Ici 1)
    (fun x hx =>
      (hasDerivAt_pinskerK (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ici] at hx
    exact (hasDerivAt_pinskerK (by linarith [Set.mem_Ioi.mp hx])).hasDerivWithinAt
  · rw [interior_Ici] at hx
    have hx : (1 : ℝ) < x := hx
    have h := pinskerG_monotoneOn (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (by linarith)) hx.le
    rwa [pinskerG_one] at h

private theorem pinskerK_antitoneOn : AntitoneOn pinskerK (Set.Icc 0 1) := by
  have hc : ContinuousOn pinskerK (Set.Icc 0 1) := by
    change ContinuousOn (fun y => y * log y + 1 - y - 3 * (y - 1) ^ 2 / (2 * (y + 2))) _
    have hm : Continuous fun y : ℝ => y * log y + 1 - y :=
      ((continuous_mul_log.add continuous_const).sub continuous_id)
    refine hm.continuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro y hy
    have : (0 : ℝ) ≤ y := hy.1
    positivity
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := pinskerG) (convex_Icc 0 1) hc
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Icc] at hx
    exact (hasDerivAt_pinskerK hx.1).hasDerivWithinAt
  · rw [interior_Icc] at hx
    have h := pinskerG_monotoneOn (Set.mem_Ioi.mpr hx.1) (Set.mem_Ioi.mpr one_pos) hx.2.le
    rwa [pinskerG_one] at h

/-- `x log x + 1 - x` is at least `3 (x - 1)² / (2 (x + 2))` for `x ≥ 0`. -/
theorem three_mul_sq_div_le_mul_log_add_one_sub {x : ℝ} (hx : 0 ≤ x) :
    3 * (x - 1) ^ 2 / (2 * (x + 2)) ≤ x * log x + 1 - x := by
  have h : 0 ≤ pinskerK x := by
    rcases le_total x 1 with h | h
    · have := pinskerK_antitoneOn ⟨hx, h⟩ ⟨zero_le_one, le_rfl⟩ h
      rw [pinskerK_one] at this
      exact this
    · have := pinskerK_monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
      rw [pinskerK_one] at this
      exact this
  simp only [pinskerK] at h
  linarith

/-- One term of Pinsker's inequality: `(3 / 2) (p - q)² / (p + 2 q) ≤ p log (p / q) - p + q` for
    `p, q ≥ 0` with `p = 0` where `q = 0`. -/
theorem three_mul_sq_div_le_mul_log {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : q = 0 → p = 0) :
    3 / 2 * ((p - q) ^ 2 / (p + 2 * q)) ≤ p * log (p / q) - p + q := by
  rcases hq.lt_or_eq with hq | hq
  · have h := three_mul_sq_div_le_mul_log_add_one_sub (div_nonneg hp hq.le)
    have hq0 : q ≠ 0 := hq.ne'
    have hqt : q * (p / q) = p := by field_simp
    have e1 : p * log (p / q) - p + q = q * (p / q * log (p / q) + 1 - p / q) := by
      linear_combination (1 - log (p / q)) * hqt
    have h1 : p + 2 * q ≠ 0 := by positivity
    have h2 : p / q + 2 ≠ 0 := by positivity
    have e2 : 3 / 2 * ((p - q) ^ 2 / (p + 2 * q))
        = q * (3 * (p / q - 1) ^ 2 / (2 * (p / q + 2))) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h hq.le
  · have hp0 : p = 0 := hpq hq.symm
    subst hp0
    rw [← hq]
    simp

end Pointwise

section Finite

variable {ι : Type*} {s : Finset ι} {p q : ι → ℝ}

/-- The Kullback–Leibler divergence of `p` from `q` on the finite set `s`. -/
noncomputable def kl (s : Finset ι) (p q : ι → ℝ) : ℝ := ∑ i ∈ s, p i * log (p i / q i)

/-- The total variation distance of `p` and `q` on `s`: half the sum of `|p i - q i|`. -/
noncomputable def tvDist (s : Finset ι) (p q : ι → ℝ) : ℝ := (∑ i ∈ s, |p i - q i|) / 2

/-- **Pinsker's inequality**: `(∑ i ∈ s, |p i - q i|) ^ 2 ≤ 2 * kl s p q` for weights summing to 1,
    with `p i = 0` wherever `q i = 0`. -/
theorem sq_sum_abs_sub_le_two_mul_kl (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hpq : ∀ i ∈ s, q i = 0 → p i = 0) (hp1 : ∑ i ∈ s, p i = 1) (hq1 : ∑ i ∈ s, q i = 1) :
    (∑ i ∈ s, |p i - q i|) ^ 2 ≤ 2 * kl s p q := by
  set f : ι → ℝ := fun i => (p i - q i) ^ 2 / (p i + 2 * q i) with hf
  have hCS : (∑ i ∈ s, |p i - q i|) ^ 2 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, (p i + 2 * q i) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i hi => ?_) (fun i hi => ?_)
      (fun i hi => ?_)
    · exact div_nonneg (sq_nonneg _) (by linarith [hp i hi, hq i hi])
    · linarith [hp i hi, hq i hi]
    · rcases (show 0 ≤ p i + 2 * q i by linarith [hp i hi, hq i hi]).lt_or_eq with h | h
      · rw [sq_abs, hf, div_mul_cancel₀ _ h.ne']
      · have hp0 : p i = 0 := by linarith [hp i hi, hq i hi]
        have hq0 : q i = 0 := by linarith [hp i hi, hq i hi]
        simp [hf, hp0, hq0]
  have hsum3 : ∑ i ∈ s, (p i + 2 * q i) = 3 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hq1]
    norm_num
  have hterm : ∑ i ∈ s, 3 / 2 * f i ≤ kl s p q := by
    have h : ∑ i ∈ s, 3 / 2 * f i ≤ ∑ i ∈ s, (p i * log (p i / q i) - p i + q i) :=
      Finset.sum_le_sum fun i hi => three_mul_sq_div_le_mul_log (hp i hi) (hq i hi) (hpq i hi)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1] at h
    simpa [kl] using h
  rw [← Finset.mul_sum] at hterm
  rw [hsum3] at hCS
  linarith

/-- **Pinsker's inequality** with the total variation distance:
    `2 * tvDist s p q ^ 2 ≤ kl s p q`. -/
theorem two_mul_tvDist_sq_le_kl (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hpq : ∀ i ∈ s, q i = 0 → p i = 0) (hp1 : ∑ i ∈ s, p i = 1) (hq1 : ∑ i ∈ s, q i = 1) :
    2 * tvDist s p q ^ 2 ≤ kl s p q := by
  have h := sq_sum_abs_sub_le_two_mul_kl hp hq hpq hp1 hq1
  have e : 2 * tvDist s p q ^ 2 = (∑ i ∈ s, |p i - q i|) ^ 2 / 2 := by
    rw [tvDist]
    ring
  rw [e]
  linarith

/-- **Gibbs' inequality**: `0 ≤ kl s p q`. -/
theorem kl_nonneg (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hpq : ∀ i ∈ s, q i = 0 → p i = 0) (hp1 : ∑ i ∈ s, p i = 1) (hq1 : ∑ i ∈ s, q i = 1) :
    0 ≤ kl s p q := by
  have h := sq_sum_abs_sub_le_two_mul_kl hp hq hpq hp1 hq1
  nlinarith [sq_nonneg (∑ i ∈ s, |p i - q i|)]

/-- An event `A ⊆ s` has probabilities under `p` and `q` that differ by at most `tvDist s p q`, when
    `p` and `q` have the same total on `s`. -/
theorem abs_sum_sub_le_tvDist {A : Finset ι} (hA : A ⊆ s) (h : ∑ i ∈ s, p i = ∑ i ∈ s, q i) :
    |∑ i ∈ A, p i - ∑ i ∈ A, q i| ≤ tvDist s p q := by
  classical
  have h1 := Finset.sum_sdiff hA (f := fun i => p i - q i)
  have h0 : ∑ i ∈ s, (p i - q i) = 0 := by rw [Finset.sum_sub_distrib, h, sub_self]
  have b1 : |∑ i ∈ A, (p i - q i)| ≤ ∑ i ∈ A, |p i - q i| := Finset.abs_sum_le_sum_abs _ _
  have b2 : |∑ i ∈ s \ A, (p i - q i)| ≤ ∑ i ∈ s \ A, |p i - q i| := Finset.abs_sum_le_sum_abs _ _
  have h2 := Finset.sum_sdiff hA (f := fun i => |p i - q i|)
  have e : ∑ i ∈ s \ A, (p i - q i) = -∑ i ∈ A, (p i - q i) := by linarith
  rw [e, abs_neg] at b2
  rw [← Finset.sum_sub_distrib, tvDist]
  linarith

/-- With Pinsker: an event `A ⊆ s` has probabilities under `p` and `q` that differ by at most
    `√(kl s p q / 2)`. -/
theorem abs_sum_sub_le_sqrt_kl {A : Finset ι} (hA : A ⊆ s) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hpq : ∀ i ∈ s, q i = 0 → p i = 0) (hp1 : ∑ i ∈ s, p i = 1)
    (hq1 : ∑ i ∈ s, q i = 1) :
    |∑ i ∈ A, p i - ∑ i ∈ A, q i| ≤ √(kl s p q / 2) := by
  apply Real.abs_le_sqrt
  have h1 := abs_sum_sub_le_tvDist hA (hp1.trans hq1.symm)
  have h2 := two_mul_tvDist_sq_le_kl hp hq hpq hp1 hq1
  have h3 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  linarith

end Finite

end MechLib
