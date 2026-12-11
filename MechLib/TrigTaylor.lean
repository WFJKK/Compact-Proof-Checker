import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Taylor brackets for sine and cosine, and arcsine bounds on all of `[-1, 1]`

On `0 ≤ x ≤ 1` the terms of the power series of `sin` and `cos` decrease, so the partial sums
alternate around the value. `sinTaylor n x` and `cosTaylor n x` are the sums of the first `n` terms:

* `sinTaylor (2 * k) x ≤ sin x ≤ sinTaylor (2 * k + 1) x` (`sinTaylor_two_mul_le_sin`,
  `sin_le_sinTaylor_two_mul_add_one`);
* `cosTaylor (2 * k) x ≤ cos x ≤ cosTaylor (2 * k + 1) x` (`cosTaylor_two_mul_le_cos`,
  `cos_le_cosTaylor_two_mul_add_one`);
* the four used below in closed form (`sinTaylor_five`, `sinTaylor_six`, `cosTaylor_five`,
  `cosTaylor_six`): degree 9 and 11 for the sine, 8 and 10 for the cosine.

`ArcsinBound d p q m r` is a certificate, in additions, products and comparisons of `d p q r` only,
that `m * (π / 2) + r ≤ arcsin (d / (√p * √q))` (`le_arcsin_of_arcsinBound`). Write
`ρ = d / (√p * √q)`, a cosine between two vectors when `d` is their dot product and `p, q` their
squared lengths. Four kinds, so that the bound stays tight where `arcsin` is steep:

* `m = 0`, `0 ≤ r ≤ 1`: `sin r ≤ ρ`, from `sinTaylor 5 r ≤ ρ`;
* `m = 0`, `-1 ≤ r ≤ 0`: `sin r ≤ ρ`, from `-ρ ≤ sinTaylor 6 (-r)`;
* `m = 1`, `-1 ≤ r ≤ 0` (`ρ` near 1): `cos (-r) ≤ ρ`, from `cosTaylor 5 (-r) ≤ ρ`, so the angle is
  at least `π / 2 + r`;
* `m = -1`, `0 ≤ r ≤ 1` (`ρ` near -1): `-ρ ≤ cos r`, from `-ρ ≤ cosTaylor 6 r`, so the angle is at
  least `-π / 2 + r`.

A comparison with `ρ` is made on squares, `g ^ 2 * (p * q)` against `d ^ 2`, so no square root is
taken. With the best `r` of each kind, the bound is below `arcsin ρ` by at most about `10⁻⁸` on all
of `[-1, 1]` (measured; the largest gap is near `ρ = 0.77`). `le_arcsin_corr_of_arcsinBound` takes
`d`, `p`, `q` from two vectors.
-/

namespace MechLib

open Real Finset Filter

/-- The first `n` terms of the power series of `sin`. -/
noncomputable def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range n, (-1) ^ i * (x ^ (2 * i + 1) / (2 * i + 1).factorial)

/-- The first `n` terms of the power series of `cos`. -/
noncomputable def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range n, (-1) ^ i * (x ^ (2 * i) / (2 * i).factorial)

section Brackets

variable {x : ℝ}

private theorem hasSum_sin' (x : ℝ) :
    HasSum (fun i : ℕ => (-1) ^ i * (x ^ (2 * i + 1) / (2 * i + 1).factorial)) (sin x) := by
  simpa only [mul_div_assoc] using Real.hasSum_sin x

private theorem hasSum_cos' (x : ℝ) :
    HasSum (fun i : ℕ => (-1) ^ i * (x ^ (2 * i) / (2 * i).factorial)) (cos x) := by
  simpa only [mul_div_assoc] using Real.hasSum_cos x

private theorem sin_terms_antitone (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Antitone fun i : ℕ => x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hf : ((2 * n + 1).factorial : ℝ) ≤ (2 * (n + 1) + 1).factorial := by
    exact_mod_cast Nat.factorial_le (by lia)
  have hpos : (0 : ℝ) < (2 * n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hx : x ^ (2 * (n + 1) + 1) ≤ x ^ (2 * n + 1) := pow_le_pow_of_le_one h0 h1 (by lia)
  calc x ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ)
      ≤ x ^ (2 * n + 1) / ((2 * (n + 1) + 1).factorial : ℝ) := by gcongr
    _ ≤ x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg h0 _) hpos hf

private theorem cos_terms_antitone (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Antitone fun i : ℕ => x ^ (2 * i) / ((2 * i).factorial : ℝ) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hf : ((2 * n).factorial : ℝ) ≤ (2 * (n + 1)).factorial := by
    exact_mod_cast Nat.factorial_le (by lia)
  have hpos : (0 : ℝ) < (2 * n).factorial := by exact_mod_cast Nat.factorial_pos _
  have hx : x ^ (2 * (n + 1)) ≤ x ^ (2 * n) := pow_le_pow_of_le_one h0 h1 (by lia)
  calc x ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)
      ≤ x ^ (2 * n) / ((2 * (n + 1)).factorial : ℝ) := by gcongr
    _ ≤ x ^ (2 * n) / ((2 * n).factorial : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg h0 _) hpos hf

/-- An even number of terms of the sine series is below `sin x`, for `0 ≤ x ≤ 1`. -/
theorem sinTaylor_two_mul_le_sin (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    sinTaylor (2 * k) x ≤ sin x :=
  Antitone.alternating_series_le_tendsto (hasSum_sin' x).tendsto_sum_nat
    (sin_terms_antitone h0 h1) k

/-- An odd number of terms of the sine series is above `sin x`, for `0 ≤ x ≤ 1`. -/
theorem sin_le_sinTaylor_two_mul_add_one (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    sin x ≤ sinTaylor (2 * k + 1) x :=
  Antitone.tendsto_le_alternating_series (hasSum_sin' x).tendsto_sum_nat
    (sin_terms_antitone h0 h1) k

/-- An even number of terms of the cosine series is below `cos x`, for `0 ≤ x ≤ 1`. -/
theorem cosTaylor_two_mul_le_cos (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    cosTaylor (2 * k) x ≤ cos x :=
  Antitone.alternating_series_le_tendsto (hasSum_cos' x).tendsto_sum_nat
    (cos_terms_antitone h0 h1) k

/-- An odd number of terms of the cosine series is above `cos x`, for `0 ≤ x ≤ 1`. -/
theorem cos_le_cosTaylor_two_mul_add_one (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    cos x ≤ cosTaylor (2 * k + 1) x :=
  Antitone.tendsto_le_alternating_series (hasSum_cos' x).tendsto_sum_nat
    (cos_terms_antitone h0 h1) k

theorem sinTaylor_five (x : ℝ) :
    sinTaylor 5 x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  simp [sinTaylor, Finset.sum_range_succ, Nat.factorial]
  ring

theorem sinTaylor_six (x : ℝ) :
    sinTaylor 6 x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880
      - x ^ 11 / 39916800 := by
  simp [sinTaylor, Finset.sum_range_succ, Nat.factorial]
  ring

theorem cosTaylor_five (x : ℝ) :
    cosTaylor 5 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  simp [cosTaylor, Finset.sum_range_succ, Nat.factorial]
  ring

theorem cosTaylor_six (x : ℝ) :
    cosTaylor 6 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320
      - x ^ 10 / 3628800 := by
  simp [cosTaylor, Finset.sum_range_succ, Nat.factorial]
  ring

end Brackets

section Arcsin

/-- A certificate, in additions, products and comparisons only, that
    `m * (π / 2) + r ≤ arcsin (d / (√p * √q))`. Four kinds: `m = 0` with `r` in `[0, 1]` or in
    `[-1, 0]`, `m = 1` with `r` in `[-1, 0]` (the cosine near 1), `m = -1` with `r` in `[0, 1]` (the
    cosine near -1). -/
def ArcsinBound (d p q : ℝ) (m : ℤ) (r : ℝ) : Prop :=
  (m = 0 ∧ 0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ d ∧ sinTaylor 5 r ^ 2 * (p * q) ≤ d ^ 2) ∨
  (m = 0 ∧ -1 ≤ r ∧ r ≤ 0 ∧ 0 ≤ sinTaylor 6 (-r) ∧
    (0 ≤ d ∨ d ^ 2 ≤ sinTaylor 6 (-r) ^ 2 * (p * q))) ∨
  (m = 1 ∧ -1 ≤ r ∧ r ≤ 0 ∧ 0 ≤ cosTaylor 5 (-r) ∧ 0 ≤ d ∧
    cosTaylor 5 (-r) ^ 2 * (p * q) ≤ d ^ 2) ∨
  (m = -1 ∧ 0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ cosTaylor 6 r ∧ (0 ≤ d ∨ d ^ 2 ≤ cosTaylor 6 r ^ 2 * (p * q)))

/-- What `ArcsinBound` certifies: `m * (π / 2) + r ≤ arcsin (d / (√p * √q))`, for `p, q > 0` and
    `d ^ 2 ≤ p * q` (so that the quotient is a cosine). -/
theorem le_arcsin_of_arcsinBound {d p q : ℝ} {m : ℤ} {r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hcs : d ^ 2 ≤ p * q) (h : ArcsinBound d p q m r) :
    m * (π / 2) + r ≤ arcsin (d / (√p * √q)) := by
  have hpq : 0 < p * q := mul_pos hp hq
  have hsq : √p * √q = √(p * q) := (Real.sqrt_mul hp.le q).symm
  have hspos : 0 < √(p * q) := Real.sqrt_pos.mpr hpq
  set ρ := d / (√p * √q) with hρ
  have hρ2 : ρ ^ 2 = d ^ 2 / (p * q) := by
    rw [hρ, hsq, div_pow, Real.sq_sqrt hpq.le]
  have hρsq : ρ ^ 2 ≤ 1 := by
    rw [hρ2, div_le_one hpq]
    exact hcs
  have hρ1 : ρ ≤ 1 := by nlinarith [sq_nonneg (ρ - 1)]
  have hρm1 : -1 ≤ ρ := by nlinarith [sq_nonneg (ρ + 1)]
  have hρ0 : 0 ≤ d → 0 ≤ ρ := fun hd => by
    rw [hρ, hsq]
    exact div_nonneg hd hspos.le
  -- `g ≤ ρ` from `g ^ 2 * (p * q) ≤ d ^ 2` with `g, d ≥ 0`
  have up : ∀ g : ℝ, 0 ≤ g → 0 ≤ d → g ^ 2 * (p * q) ≤ d ^ 2 → g ≤ ρ := by
    intro g hg hd h
    have h2 : g ^ 2 ≤ ρ ^ 2 := by
      rw [hρ2, le_div_iff₀ hpq]
      exact h
    nlinarith [hρ0 hd, sq_nonneg (g - ρ), sq_nonneg (g + ρ)]
  -- `-ρ ≤ g` from `0 ≤ d` or `d ^ 2 ≤ g ^ 2 * (p * q)`, with `g ≥ 0`
  have down : ∀ g : ℝ, 0 ≤ g → (0 ≤ d ∨ d ^ 2 ≤ g ^ 2 * (p * q)) → -ρ ≤ g := by
    intro g hg h
    rcases h with hd | hd
    · linarith [hρ0 hd]
    · have h2 : ρ ^ 2 ≤ g ^ 2 := by
        rw [hρ2, div_le_iff₀ hpq]
        exact hd
      nlinarith [sq_nonneg (g + ρ), sq_nonneg (g - ρ)]
  have hπ := Real.two_le_pi
  have hmem : ∀ s : ℝ, -1 ≤ s → s ≤ 1 → s ∈ Set.Icc (-(π / 2)) (π / 2) := fun s h1 h2 =>
    ⟨by linarith, by linarith⟩
  rcases h with ⟨hm, hr0, hr1, hd, hg⟩ | ⟨hm, hr0, hr1, hg0, hg⟩ | ⟨hm, hr0, hr1, hg0, hd, hg⟩ |
      ⟨hm, hr0, hr1, hg0, hg⟩
  · -- `sin r ≤ sinTaylor 5 r ≤ ρ`
    subst hm
    have hs := sin_le_sinTaylor_two_mul_add_one hr0 hr1 2
    have hsin0 : 0 ≤ sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr0 (by linarith)
    have hle := up _ (by linarith) hd hg
    have := (Real.le_arcsin_iff_sin_le (hmem r (by linarith) hr1) ⟨hρm1, hρ1⟩).mpr (by linarith)
    simpa using this
  · -- `sin r = -sin (-r) ≤ -sinTaylor 6 (-r) ≤ ρ`
    subst hm
    have hs := sinTaylor_two_mul_le_sin (x := -r) (by linarith) (by linarith) 3
    have hle := down _ hg0 hg
    have hsr : sin r = -sin (-r) := by rw [Real.sin_neg, neg_neg]
    have := (Real.le_arcsin_iff_sin_le (hmem r hr0 (by linarith)) ⟨hρm1, hρ1⟩).mpr
      (by rw [hsr]; linarith)
    simpa using this
  · -- `cos (-r) ≤ cosTaylor 5 (-r) ≤ ρ`, so `arccos ρ ≤ -r`
    subst hm
    have hc := cos_le_cosTaylor_two_mul_add_one (x := -r) (by linarith) (by linarith) 2
    have hle := up _ hg0 hd hg
    have hac : arccos ρ ≤ -r := by
      have h1 := Real.arccos_le_arccos (show cos (-r) ≤ ρ by linarith)
      rwa [Real.arccos_cos (by linarith) (by linarith)] at h1
    rw [Real.arccos_eq_pi_div_two_sub_arcsin] at hac
    push_cast
    linarith
  · -- `-ρ ≤ cosTaylor 6 r ≤ cos r`, so `r ≤ arccos (-ρ)`
    subst hm
    have hc := cosTaylor_two_mul_le_cos hr0 hr1 3
    have hle := down _ hg0 hg
    have hac : r ≤ arccos (-ρ) := by
      have h1 := Real.arccos_le_arccos (show -ρ ≤ cos r by linarith)
      rwa [Real.arccos_cos hr0 (by linarith)] at h1
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_neg] at hac
    push_cast
    linarith

/-- `le_arcsin_of_arcsinBound` for the cosine between two nonzero vectors `u` and `v`. -/
theorem le_arcsin_corr_of_arcsinBound {ι : Type*} [Fintype ι] {u v : ι → ℝ} (hu : u ≠ 0)
    (hv : v ≠ 0) {m : ℤ} {r : ℝ}
    (h : ArcsinBound (∑ i, u i * v i) (∑ i, u i ^ 2) (∑ i, v i ^ 2) m r) :
    m * (π / 2) + r ≤ arcsin ((∑ i, u i * v i) / (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2))) := by
  have pos : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i ^ 2 := by
    intro w hw
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    have hle : w j ^ 2 ≤ ∑ i, w i ^ 2 :=
      Finset.single_le_sum (f := fun i => w i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have : 0 < w j ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))
    linarith
  exact le_arcsin_of_arcsinBound (pos u hu) (pos v hv) (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) h

end Arcsin

end MechLib
