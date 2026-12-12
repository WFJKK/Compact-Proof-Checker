import MechLib.Normalization
import MechLib.Norms

/-!
# LayerNorm and RMSNorm with a floor on the variance

`MechLib.Normalization` bounds how far LayerNorm moves through `ε` alone: by `1/√ε`, which for
GPT-2's `ε = 10⁻⁵` is about 316. In a trained model the residual stream's variance is far from
zero, and then the bound is `2/√(μ + ε)` with `μ` a floor on the mean square (RMSNorm) or on the
variance (LayerNorm) of one of the two inputs:

* `∑ (RMSNorm(x) - RMSNorm(y))² ≤ 4 ∑ (x - y)² / (μ + ε)` when the mean square of `x` is at
  least `μ` (`sum_sq_rmsNorm_sub_le_of_floor`);
* the same for LayerNorm when the variance of `x` is at least `μ`
  (`sum_sq_layerNorm_sub_le_of_floor`).

Behind them: `√(Y²/n + ε) - √(X²/n + ε)` is at most `|Y - X| / √n` in size
(`mul_sq_sqrt_sub_le`), and the lengths of `x` and `y` differ by at most the length of `x - y`
(`sq_sqrt_sum_sq_sub_le`).
-/

namespace MechLib

open Finset

variable {ι : Type*}

/-- `n (√(Y²/n + ε) - √(X²/n + ε))² ≤ (Y - X)²` for `n > 0`, `ε > 0`. -/
theorem mul_sq_sqrt_sub_le {n ε X Y : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    n * (√(Y ^ 2 / n + ε) - √(X ^ 2 / n + ε)) ^ 2 ≤ (Y - X) ^ 2 := by
  set p := √(Y ^ 2 / n + ε) with hp
  set q := √(X ^ 2 / n + ε) with hq
  have hp2 : p ^ 2 = Y ^ 2 / n + ε := Real.sq_sqrt (by positivity)
  have hq2 : q ^ 2 = X ^ 2 / n + ε := Real.sq_sqrt (by positivity)
  have hp0 : 0 < p := Real.sqrt_pos.2 (by positivity)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hYp : Y ^ 2 ≤ n * p ^ 2 := by
    rw [hp2, mul_add, mul_div_cancel₀ _ hn.ne']
    nlinarith
  have hXq : X ^ 2 ≤ n * q ^ 2 := by
    rw [hq2, mul_add, mul_div_cancel₀ _ hn.ne']
    nlinarith
  -- `n p q ≥ X Y`
  have hpq : X * Y ≤ n * (p * q) := by
    have h1 : (X * Y) ^ 2 ≤ (n * (p * q)) ^ 2 := by nlinarith
    have h2 : 0 ≤ n * (p * q) := by positivity
    nlinarith [sq_nonneg (X * Y - n * (p * q)), sq_nonneg (X * Y + n * (p * q))]
  have hsum : (Y + X) ^ 2 ≤ n * (p + q) ^ 2 := by nlinarith
  have hdiff : n * (p ^ 2 - q ^ 2) = Y ^ 2 - X ^ 2 := by
    rw [hp2, hq2]
    field_simp
    ring
  have hkey : n * (p - q) ^ 2 * (n * (p + q) ^ 2) = (Y - X) ^ 2 * (Y + X) ^ 2 := by
    have : n * (p - q) ^ 2 * (n * (p + q) ^ 2) = (n * (p ^ 2 - q ^ 2)) ^ 2 := by ring
    rw [this, hdiff]
    ring
  have hpos : 0 < n * (p + q) ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  rw [hkey]
  exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

/-- The lengths of `x` and `y` differ by at most the length of `x - y`. -/
theorem sq_sqrt_sum_sq_sub_le (s : Finset ι) (x y : ι → ℝ) :
    (√(∑ i ∈ s, y i ^ 2) - √(∑ i ∈ s, x i ^ 2)) ^ 2 ≤ ∑ i ∈ s, (x i - y i) ^ 2 := by
  have hN : 0 ≤ ∑ i ∈ s, (x i - y i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hy : √(∑ i ∈ s, y i ^ 2) ≤ √(∑ i ∈ s, x i ^ 2) + √(∑ i ∈ s, (x i - y i) ^ 2) := by
    have h := sum_sq_add_le s x (fun i => y i - x i)
    have e : ∑ i ∈ s, (x i + (y i - x i)) ^ 2 = ∑ i ∈ s, y i ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      ring
    have e2 : ∑ i ∈ s, (y i - x i) ^ 2 = ∑ i ∈ s, (x i - y i) ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [e, e2] at h
    calc √(∑ i ∈ s, y i ^ 2) ≤ √((√(∑ i ∈ s, x i ^ 2) + √(∑ i ∈ s, (x i - y i) ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt h
      _ = √(∑ i ∈ s, x i ^ 2) + √(∑ i ∈ s, (x i - y i) ^ 2) := Real.sqrt_sq (by positivity)
  have hx : √(∑ i ∈ s, x i ^ 2) ≤ √(∑ i ∈ s, y i ^ 2) + √(∑ i ∈ s, (x i - y i) ^ 2) := by
    have h := sum_sq_add_le s y (fun i => x i - y i)
    have e : ∑ i ∈ s, (y i + (x i - y i)) ^ 2 = ∑ i ∈ s, x i ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [e] at h
    calc √(∑ i ∈ s, x i ^ 2) ≤ √((√(∑ i ∈ s, y i ^ 2) + √(∑ i ∈ s, (x i - y i) ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt h
      _ = √(∑ i ∈ s, y i ^ 2) + √(∑ i ∈ s, (x i - y i) ^ 2) := Real.sqrt_sq (by positivity)
  have hD := Real.sq_sqrt hN
  have habs : |√(∑ i ∈ s, y i ^ 2) - √(∑ i ∈ s, x i ^ 2)| ≤ √(∑ i ∈ s, (x i - y i) ^ 2) := by
    rw [abs_le]
    constructor <;> linarith
  calc (√(∑ i ∈ s, y i ^ 2) - √(∑ i ∈ s, x i ^ 2)) ^ 2
      = |√(∑ i ∈ s, y i ^ 2) - √(∑ i ∈ s, x i ^ 2)| ^ 2 := (sq_abs _).symm
    _ ≤ √(∑ i ∈ s, (x i - y i) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = ∑ i ∈ s, (x i - y i) ^ 2 := hD

/-- **RMSNorm with a floor on the mean square.** If the mean square of `x` is at least `μ ≥ 0`,
then `∑ (RMSNorm(x) - RMSNorm(y))² ≤ 4 ∑ (x - y)² / (μ + ε)`. -/
theorem sum_sq_rmsNorm_sub_le_of_floor {s : Finset ι} (hs : s.Nonempty) {ε μ : ℝ} (hε : 0 < ε)
    (hμ : 0 ≤ μ) {x y : ι → ℝ} (hx : μ ≤ (∑ j ∈ s, x j ^ 2) / s.card) :
    ∑ i ∈ s, (rmsNorm s ε x i - rmsNorm s ε y i) ^ 2 ≤
      4 * (∑ i ∈ s, (x i - y i) ^ 2) / (μ + ε) := by
  set n : ℝ := (s.card : ℝ) with hn_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast hs.card_pos
  set Sx := ∑ j ∈ s, x j ^ 2 with hSx
  set Sy := ∑ j ∈ s, y j ^ 2 with hSy
  set N := ∑ i ∈ s, (x i - y i) ^ 2 with hN
  have hSx0 : 0 ≤ Sx := sum_nonneg fun j _ => sq_nonneg _
  have hSy0 : 0 ≤ Sy := sum_nonneg fun j _ => sq_nonneg _
  have hN0 : 0 ≤ N := sum_nonneg fun j _ => sq_nonneg _
  set q := √(Sx / n + ε) with hq
  set p := √(Sy / n + ε) with hp
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hp0 : 0 < p := Real.sqrt_pos.2 (by positivity)
  have hq2 : q ^ 2 = Sx / n + ε := Real.sq_sqrt (by positivity)
  have hp2 : p ^ 2 = Sy / n + ε := Real.sq_sqrt (by positivity)
  -- the two square roots, through the lengths `X = √Sx`, `Y = √Sy`
  have hsc : n * (p - q) ^ 2 ≤ N := by
    have h := mul_sq_sqrt_sub_le (X := √Sx) (Y := √Sy) hn hε
    rw [Real.sq_sqrt hSx0, Real.sq_sqrt hSy0] at h
    exact h.trans (sq_sqrt_sum_sq_sub_le s x y)
  -- coordinates: `x/q - y/p = (x - y)/q + y (1/q - 1/p)`
  have hcoord : ∀ i, rmsNorm s ε x i - rmsNorm s ε y i =
      (x i - y i) / q + y i * (1 / q - 1 / p) := by
    intro i
    have e : rmsNorm s ε x i - rmsNorm s ε y i = x i / q - y i / p := rfl
    rw [e]
    field_simp
    ring
  have hb : ∑ i ∈ s, ((x i - y i) / q) ^ 2 ≤ (1 / q) ^ 2 * N := by
    rw [hN, mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => by ring)
  have he : ∑ i ∈ s, (y i * (1 / q - 1 / p)) ^ 2 ≤ (1 / q) ^ 2 * N := by
    have e1 : ∑ i ∈ s, (y i * (1 / q - 1 / p)) ^ 2 = (1 / q - 1 / p) ^ 2 * Sy := by
      rw [hSy, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [e1]
    have hSyp : Sy ≤ n * p ^ 2 := by
      rw [hp2, mul_add, mul_div_cancel₀ _ hn.ne']
      nlinarith
    have e2 : (1 / q - 1 / p) ^ 2 = (p - q) ^ 2 / (p ^ 2 * q ^ 2) := by
      field_simp
    rw [e2]
    calc (p - q) ^ 2 / (p ^ 2 * q ^ 2) * Sy ≤ (p - q) ^ 2 / (p ^ 2 * q ^ 2) * (n * p ^ 2) := by
          gcongr
      _ = n * (p - q) ^ 2 / q ^ 2 := by field_simp
      _ ≤ N / q ^ 2 := by gcongr
      _ = (1 / q) ^ 2 * N := by ring
  have hsum := sum_sq_add_le_of_le s (fun i => (x i - y i) / q) (fun i => y i * (1 / q - 1 / p))
    (by positivity) (by positivity) hN0 hb he
  have hq2μ : μ + ε ≤ q ^ 2 := by rw [hq2]; linarith
  calc ∑ i ∈ s, (rmsNorm s ε x i - rmsNorm s ε y i) ^ 2
      = ∑ i ∈ s, ((x i - y i) / q + y i * (1 / q - 1 / p)) ^ 2 :=
        sum_congr rfl fun i _ => by rw [hcoord i]
    _ ≤ (1 / q + 1 / q) ^ 2 * N := hsum
    _ = 4 * N / q ^ 2 := by field_simp; ring
    _ ≤ 4 * N / (μ + ε) := by
        gcongr

/-- **LayerNorm with a floor on the variance.** If the variance of `x` is at least `μ ≥ 0`, then
`∑ (LayerNorm(x) - LayerNorm(y))² ≤ 4 ∑ (x - y)² / (μ + ε)`. -/
theorem sum_sq_layerNorm_sub_le_of_floor {s : Finset ι} (hs : s.Nonempty) {ε μ : ℝ} (hε : 0 < ε)
    (hμ : 0 ≤ μ) {x y : ι → ℝ}
    (hx : μ ≤ (∑ j ∈ s, (x j - (∑ k ∈ s, x k) / s.card) ^ 2) / s.card) :
    ∑ i ∈ s, (layerNorm s ε x i - layerNorm s ε y i) ^ 2 ≤
      4 * (∑ i ∈ s, (x i - y i) ^ 2) / (μ + ε) := by
  have h := sum_sq_rmsNorm_sub_le_of_floor hs hε hμ
    (x := fun j => x j - (∑ k ∈ s, x k) / s.card) (y := fun j => y j - (∑ k ∈ s, y k) / s.card) hx
  simp only [← layerNorm_eq_rmsNorm] at h
  refine h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left sum_sq_center_sub_le (by norm_num)) (by positivity))

end MechLib
