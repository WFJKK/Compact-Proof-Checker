import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Chebyshev

/-!
# Rational brackets for arcsin, sine, cosine and √(2π)

A checker computes with rational numbers. These bound arcsines, sines, cosines and `√(2π)` by
rationals.

* `cos x ≤ 1 - x²/2 + x⁴/24` for every `x` (`cos_le_one_sub_sq_div_two_add`) and
  `sin x ≤ x - x³/6 + x⁵/120` for `x ≥ 0` (`sin_le_sub_cube_add`); Mathlib has the other sides,
  `1 - x²/2 ≤ cos x` (`Real.one_sub_sq_div_two_le_cos`) and `x - x³/6 ≤ sin x` for `x ≥ 0`
  (`Real.sin_ge_sub_cube`).
* Arcsin from below and above: for `0 ≤ r ≤ 3/2`, `r - r³/6 + r⁵/120 ≤ x ≤ 1` gives `r ≤ arcsin x`
  (`le_arcsin_of_poly_le`), and `-1 ≤ x ≤ r - r³/6` gives `arcsin x ≤ r` (`arcsin_le_of_le_poly`).
  For `x < 0` use `Real.arcsin_neg`.
* `2.5066 < √(2π) < 2.5067` (`sqrt_two_pi_bounds`). Mathlib brackets `π` itself:
  `3.141592 < π < 3.141593` (`Real.pi_gt_d6`, `Real.pi_lt_d6`; more digits up to `Real.pi_gt_d20`).
* Where the cosine is at least `c`, for `0 < c ≤ 1`: on `(-π, π)`, `c ≤ cos θ` exactly when
  `-arccos c ≤ θ ≤ arccos c` (`le_cos_iff_mem_Icc_arccos`).
* An arcsine of a correlation from below, with no square root: `ArcsinCert d p q s` is a test in
  additions, products and comparisons (by the sign of `s`, `d ≥ 0` and `g(s)² p q ≤ d²`, or a
  bound on `d²`), and it gives `s ≤ arcsin (d / (√p √q))` (`le_arcsin_of_cert`); for vectors,
  `s ≤ arcsin (⟨u, v⟩ / (‖u‖ ‖v‖))` (`le_arcsin_corr_of_cert`). For an upper end, certify `-s`
  for `-d`.
* `π` out of a quotient: `S / (4 * 3.141593)` or `S / (4 * 3.141592)`, by the sign of `S`, is at
  most `S / (4π)` (`div_four_pi_ge`).
-/

namespace MechLib

open Real Set

variable {ι : Type*} [Fintype ι]

/-- `cos x ≤ 1 - x²/2 + x⁴/24` for every real `x`. -/
theorem cos_le_one_sub_sq_div_two_add (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  -- first for `x ≥ 0`: `g = 1 - x²/2 + x⁴/24 - cos x` starts at 0 and does not decrease
  have hpos : ∀ y : ℝ, 0 ≤ y → cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    intro y hy
    set g : ℝ → ℝ := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x with hg
    have hderiv : ∀ x, HasDerivAt g (-x + x ^ 3 / 6 + sin x) x := by
      intro x
      have := (((hasDerivAt_pow 2 x).div_const 2).neg.const_add 1).add
        ((hasDerivAt_pow 4 x).div_const 24)
      have h2 := this.sub (hasDerivAt_cos x)
      convert h2 using 1
      push_cast
      ring
    have hmono : MonotoneOn g (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hderiv x).deriv]
      rw [interior_Ici] at hx
      have := sin_ge_sub_cube (le_of_lt hx)
      linarith
    have h0 : g 0 = 0 := by simp [hg]
    have := hmono ((Set.mem_Ici.2 le_rfl)) (mem_Ici.2 hy) hy
    rw [h0] at this
    simp only [hg] at this
    linarith
  rcases le_total 0 x with hx | hx
  · exact hpos x hx
  · have := hpos (-x) (by linarith)
    rw [cos_neg] at this
    simpa [neg_sq, show (-x) ^ 4 = x ^ 4 by ring] using this

/-- `sin x ≤ x - x³/6 + x⁵/120` for `x ≥ 0`. -/
theorem sin_le_sub_cube_add (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  set h : ℝ → ℝ := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - sin x with hh
  have hderiv : ∀ x, HasDerivAt h (1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x) x := by
    intro x
    have := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 120)).sub (hasDerivAt_sin x)
    convert this using 1
    · funext z
      simp only [hh, Pi.sub_apply, Pi.add_apply, id]
    · push_cast
      ring
  have hmono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x _ => ?_
    rw [(hderiv x).deriv]
    linarith [cos_le_one_sub_sq_div_two_add x]
  have h0 : h 0 = 0 := by simp [hh]
  have := hmono ((Set.mem_Ici.2 le_rfl)) (mem_Ici.2 hx) hx
  rw [h0] at this
  simp only [hh] at this
  linarith

/-- `3/2 < π/2`. -/
private theorem three_halves_lt_pi_div_two : (3 : ℝ) / 2 < π / 2 := by
  have := pi_gt_three
  linarith

/-- A rational lower bound for an arcsine: if `0 ≤ r ≤ 3/2` and `r - r³/6 + r⁵/120 ≤ x ≤ 1`, then
`r ≤ arcsin x`. -/
theorem le_arcsin_of_poly_le {r x : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 / 2) (hx1 : x ≤ 1)
    (h : r - r ^ 3 / 6 + r ^ 5 / 120 ≤ x) : r ≤ arcsin x := by
  have hpos : 0 ≤ r - r ^ 3 / 6 + r ^ 5 / 120 := by
    have : r ^ 2 ≤ 9 / 4 := by nlinarith
    nlinarith [pow_two_nonneg r, pow_nonneg hr0 5]
  rw [le_arcsin_iff_sin_le ⟨by linarith [pi_pos], by linarith [three_halves_lt_pi_div_two]⟩
    ⟨by linarith, hx1⟩]
  exact (sin_le_sub_cube_add hr0).trans h

/-- A rational upper bound for an arcsine: if `0 ≤ r ≤ 3/2` and `-1 ≤ x ≤ r - r³/6`, then
`arcsin x ≤ r`. -/
theorem arcsin_le_of_le_poly {r x : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 / 2) (hx1 : -1 ≤ x)
    (h : x ≤ r - r ^ 3 / 6) : arcsin x ≤ r := by
  have hsin := sin_ge_sub_cube hr0
  have hx : x ≤ 1 := (h.trans hsin).trans (sin_le_one r)
  rw [arcsin_le_iff_le_sin ⟨hx1, hx⟩
    ⟨by linarith [pi_pos], by linarith [three_halves_lt_pi_div_two]⟩]
  exact h.trans hsin

/-- `2.5066 < √(2π) < 2.5067`. -/
theorem sqrt_two_pi_bounds : (2.5066 : ℝ) < √(2 * π) ∧ √(2 * π) < 2.5067 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]
    nlinarith


/-- For `0 < c ≤ 1` and an angle `θ` in `(-π, π)`: `c ≤ cos θ` exactly when `|θ| ≤ arccos c`. -/
theorem le_cos_iff_mem_Icc_arccos {c θ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hθ : θ ∈ Ioo (-π) π) :
    c ≤ cos θ ↔ θ ∈ Icc (-arccos c) (arccos c) := by
  have ht0 : 0 ≤ |θ| := abs_nonneg θ
  have htπ : |θ| ≤ π := abs_le.2 ⟨hθ.1.le, hθ.2.le⟩
  have hca : cos (arccos c) = c := Real.cos_arccos (by linarith) hc1
  rw [← Real.cos_abs θ, Set.mem_Icc, ← abs_le]
  constructor
  · intro h
    by_contra hlt
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg c) htπ (not_le.1 hlt)
    linarith
  · intro h
    have := Real.cos_le_cos_of_nonneg_of_le_pi ht0 (Real.arccos_le_pi c) h
    linarith

/-- A certificate, in additions, products and comparisons only, that
    `s ≤ arcsin (d / (√p * √q))`. -/
def ArcsinCert (d p q s : ℝ) : Prop :=
  (0 ≤ s ∧ s ≤ 3 / 2 ∧ 0 ≤ d ∧ (s - s ^ 3 / 6 + s ^ 5 / 120) ^ 2 * (p * q) ≤ d ^ 2) ∨
    (s < 0 ∧ -(3 / 2) ≤ s ∧ (0 ≤ d ∨ d ^ 2 ≤ (-s - (-s) ^ 3 / 6) ^ 2 * (p * q)))

theorem le_arcsin_of_cert {d p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (hcs : d ^ 2 ≤ p * q)
    (h : ArcsinCert d p q s) : s ≤ arcsin (d / (√p * √q)) := by
  have hpq : 0 < p * q := mul_pos hp hq
  have hsq : √p * √q = √(p * q) := (Real.sqrt_mul hp.le q).symm
  have hspos : 0 < √(p * q) := Real.sqrt_pos.mpr hpq
  set ρ := d / (√p * √q) with hρ
  have hρ2 : ρ ^ 2 = d ^ 2 / (p * q) := by
    rw [hρ, hsq, div_pow, Real.sq_sqrt hpq.le]
  have hρsq_le : ρ ^ 2 ≤ 1 := by
    rw [hρ2, div_le_one hpq]
    exact hcs
  have hρ1 : ρ ≤ 1 := by nlinarith [sq_nonneg (ρ - 1)]
  have hρm1 : -1 ≤ ρ := by nlinarith [sq_nonneg (ρ + 1)]
  -- a bound on ρ ^ 2 from a bound on d ^ 2
  have key : ∀ g : ℝ, g ^ 2 * (p * q) ≤ d ^ 2 → g ^ 2 ≤ ρ ^ 2 := by
    intro g hg
    rw [hρ2, le_div_iff₀ hpq]
    exact hg
  have key' : ∀ g : ℝ, d ^ 2 ≤ g ^ 2 * (p * q) → ρ ^ 2 ≤ g ^ 2 := by
    intro g hg
    rw [hρ2, div_le_iff₀ hpq]
    exact hg
  have hρ_nonneg : 0 ≤ d → 0 ≤ ρ := fun hd => by
    rw [hρ, hsq]
    exact div_nonneg hd hspos.le
  rcases h with ⟨hs0, hs, hd, hg⟩ | ⟨hs0, hs, hd⟩
  · set g := s - s ^ 3 / 6 + s ^ 5 / 120 with hgdef
    apply le_arcsin_of_poly_le hs0 hs hρ1
    rw [← hgdef]
    have hρ0 := hρ_nonneg hd
    rcases le_or_gt g 0 with hg0 | hg0
    · linarith
    · have := key g hg
      nlinarith [sq_nonneg (g - ρ), sq_nonneg (g + ρ)]
  · set r := -s with hr
    have hr0 : 0 ≤ r := by linarith
    have hr32 : r ≤ 3 / 2 := by linarith
    set h := r - r ^ 3 / 6 with hh
    have hpos : 0 ≤ h := by
      have hr2 : r ^ 2 ≤ 9 / 4 := by nlinarith
      have : 0 ≤ r * (6 - r ^ 2) := mul_nonneg hr0 (by linarith)
      rw [hh]
      nlinarith
    have hneg : -ρ ≤ h := by
      rcases hd with hd | hd
      · have := hρ_nonneg hd
        linarith
      · have := key' h hd
        nlinarith [sq_nonneg (h + ρ), sq_nonneg (h - ρ)]
    have := arcsin_le_of_le_poly hr0 hr32 (by linarith) hneg
    rw [Real.arcsin_neg] at this
    linarith

theorem le_arcsin_corr_of_cert {u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) {s : ℝ}
    (h : ArcsinCert (∑ i, u i * v i) (∑ i, u i ^ 2) (∑ i, v i ^ 2) s) :
    s ≤ arcsin ((∑ i, u i * v i) / (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2))) := by
  have pos : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i ^ 2 := by
    intro w hw
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    have hle : w j ^ 2 ≤ ∑ i, w i ^ 2 :=
      Finset.single_le_sum (f := fun i => w i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have : 0 < w j ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))
    linarith
  exact le_arcsin_of_cert (pos u hu) (pos v hv) (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) h

/-- `π` out of a bound: a sum of angles `S` over `4π`, bounded below by a rational, with `π` between
    `3.141592` and `3.141593`. -/
theorem div_four_pi_ge (S : ℝ) :
    S / (4 * (if 0 ≤ S then (3.141593 : ℝ) else 3.141592)) ≤ S / (4 * π) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  split_ifs with hS
  · exact div_le_div_of_nonneg_left hS (by positivity) (by linarith)
  · push Not at hS
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith

end MechLib
