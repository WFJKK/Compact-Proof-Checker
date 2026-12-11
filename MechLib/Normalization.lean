import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field

/-!
# LayerNorm and RMSNorm

`rmsNorm s ε x i = x i / √(m + ε)`, with `m` the mean of the squares of `x` over `s` (no gain), and
`layerNorm s ε x i = (x i - c) / √(v + ε)`, with `c` the mean of `x` and `v` the mean of the squares
of `x - c` (no gain or bias). LayerNorm is RMSNorm of the centred vector (`layerNorm_eq_rmsNorm`).

* What they keep and what they forget: LayerNorm's outputs sum to zero (`sum_layerNorm`); adding
  the same number to every input does not change it (`layerNorm_add_const`); with `ε = 0`, scaling
  the input by `a > 0` changes neither (`rmsNorm_mul_left`, `layerNorm_mul_left`).
* Sizes, for `ε ≥ 0` and `n` inputs: the squares of RMSNorm's outputs sum to at most `n`
  (`sum_sq_rmsNorm_le`), so each output is at most `√n` (`abs_rmsNorm_le`); each output of LayerNorm
  is at most `√(n - 1)` (`abs_layerNorm_le`). The step: a number of a list that sums to zero has
  square at most `(n - 1) / n` of the sum of the squares (`card_mul_sq_le_of_sum_eq_zero`).
* Lipschitz, for `ε > 0`: both move by at most `1 / √ε` times their input, in Euclidean distance
  (`sum_sq_rmsNorm_sub_le`, `sum_sq_layerNorm_sub_le`). The steps: the size of the output moves by
  at most `1 / √ε` times the size of the input (`abs_div_sqrt_sub_le`), and centring does not
  increase distances (`sum_sq_center_sub_le`).
* The scale `1 / √(m + ε)` between rationals, tested without a square root: `0 ≤ q` and `q² a ≤ 1`
  give `q ≤ 1 / √a` (`le_inv_sqrt_of_sq_mul_le`); `1 ≤ q² a` gives `1 / √a ≤ q`
  (`inv_sqrt_le_of_le_sq_mul`).
-/

namespace MechLib

open Finset

variable {ι : Type*} {s : Finset ι} {x y : ι → ℝ} {ε : ℝ} {i : ι}

/-- RMSNorm without a gain: `x i / √(m + ε)`, `m` the mean of the squares of `x` over `s`. -/
noncomputable def rmsNorm (s : Finset ι) (ε : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  x i / √((∑ j ∈ s, x j ^ 2) / s.card + ε)

/-- LayerNorm without a gain or a bias: `(x i - c) / √(v + ε)`, `c` the mean of `x` over `s` and `v`
    the mean of the squares of `x - c`. -/
noncomputable def layerNorm (s : Finset ι) (ε : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (x i - (∑ k ∈ s, x k) / s.card) /
    √((∑ j ∈ s, (x j - (∑ k ∈ s, x k) / s.card) ^ 2) / s.card + ε)

theorem rmsNorm_def (s : Finset ι) (ε : ℝ) (x : ι → ℝ) (i : ι) :
    rmsNorm s ε x i = x i / √((∑ j ∈ s, x j ^ 2) / s.card + ε) := rfl

/-- LayerNorm is RMSNorm of the centred vector. -/
theorem layerNorm_eq_rmsNorm (s : Finset ι) (ε : ℝ) (x : ι → ℝ) (i : ι) :
    layerNorm s ε x i = rmsNorm s ε (fun j => x j - (∑ k ∈ s, x k) / s.card) i := rfl

/-- The centred vector sums to zero. -/
theorem sum_center_eq_zero : ∑ j ∈ s, (x j - (∑ k ∈ s, x k) / s.card) = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp
    ring

/-- LayerNorm's outputs sum to zero. -/
theorem sum_layerNorm (s : Finset ι) (ε : ℝ) (x : ι → ℝ) : ∑ i ∈ s, layerNorm s ε x i = 0 := by
  simp only [layerNorm, ← sum_div, sum_center_eq_zero, zero_div]

/-- Shifting every input by the same number does not change LayerNorm. -/
theorem layerNorm_add_const (hs : s.Nonempty) (ε : ℝ) (x : ι → ℝ) (c : ℝ) (i : ι) :
    layerNorm s ε (fun j => x j + c) i = layerNorm s ε x i := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
  have h : ∀ j, x j + c - (∑ k ∈ s, (x k + c)) / s.card = x j - (∑ k ∈ s, x k) / s.card := by
    intro j
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    field_simp
    ring
  simp only [layerNorm, h]

/-- With `ε = 0`, scaling the input by `a > 0` does not change RMSNorm. -/
theorem rmsNorm_mul_left (s : Finset ι) (x : ι → ℝ) {a : ℝ} (ha : 0 < a) (i : ι) :
    rmsNorm s 0 (fun j => a * x j) i = rmsNorm s 0 x i := by
  simp only [rmsNorm, add_zero, mul_pow, ← mul_sum, mul_div_assoc]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  rcases eq_or_ne (√((∑ j ∈ s, x j ^ 2) / s.card)) 0 with h | h
  · simp [h]
  · field_simp

/-- With `ε = 0`, scaling the input by `a > 0` does not change LayerNorm. -/
theorem layerNorm_mul_left (s : Finset ι) (x : ι → ℝ) {a : ℝ} (ha : 0 < a) (i : ι) :
    layerNorm s 0 (fun j => a * x j) i = layerNorm s 0 x i := by
  have h : ∀ j, a * x j - (∑ k ∈ s, a * x k) / s.card = a * (x j - (∑ k ∈ s, x k) / s.card) := by
    intro j
    rw [← mul_sum]
    ring
  rw [layerNorm_eq_rmsNorm, layerNorm_eq_rmsNorm]
  simp only [h]
  exact rmsNorm_mul_left s _ ha i

/-- The squares of RMSNorm's outputs sum to at most the number of inputs (`ε ≥ 0`). -/
theorem sum_sq_rmsNorm_le (hε : 0 ≤ ε) : ∑ i ∈ s, rmsNorm s ε x i ^ 2 ≤ s.card := by
  set S := ∑ j ∈ s, x j ^ 2
  have hS : 0 ≤ S := sum_nonneg fun j _ => sq_nonneg _
  have hn : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  simp only [rmsNorm, div_pow]
  rw [← sum_div, Real.sq_sqrt (by positivity)]
  rcases eq_or_lt_of_le hn with hn0 | hnpos
  · rw [← hn0]
    simp only [div_zero, zero_add]
    rcases eq_or_lt_of_le hε with h0 | hpos
    · rw [← h0]
      simp
    · have : (∑ i ∈ s, x i ^ 2) = 0 := by
        have : s.card = 0 := by exact_mod_cast hn0.symm
        rw [card_eq_zero.mp this, sum_empty]
      rw [this, zero_div]
  · rcases eq_or_lt_of_le (add_nonneg (div_nonneg hS hn) hε) with h0 | hpos
    · rw [← h0, div_zero]
      exact hn
    · rw [div_le_iff₀ hpos]
      have : S ≤ s.card * (S / s.card) := by rw [mul_div_cancel₀ _ hnpos.ne']
      nlinarith

/-- Each output of RMSNorm is at most `√n` in size, `n` the number of inputs (`ε ≥ 0`). -/
theorem abs_rmsNorm_le (hε : 0 ≤ ε) (hi : i ∈ s) : |rmsNorm s ε x i| ≤ √(s.card) := by
  have h1 : rmsNorm s ε x i ^ 2 ≤ ∑ j ∈ s, rmsNorm s ε x j ^ 2 :=
    single_le_sum (f := fun j => rmsNorm s ε x j ^ 2) (fun j _ => sq_nonneg _) hi
  have h2 := sum_sq_rmsNorm_le (s := s) (x := x) hε
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h1.trans h2)

/-- A number of a list that sums to zero: its square is at most `(n - 1) / n` of the sum of
    the squares. -/
theorem card_mul_sq_le_of_sum_eq_zero {y : ι → ℝ} (hy : ∑ j ∈ s, y j = 0) (hi : i ∈ s) :
    s.card * y i ^ 2 ≤ (s.card - 1) * ∑ j ∈ s, y j ^ 2 := by
  classical
  have hrest : y i = -∑ j ∈ s.erase i, y j := by
    rw [← add_sum_erase s y hi] at hy
    linarith
  have hcs : (∑ j ∈ s.erase i, y j) ^ 2 ≤ (s.erase i).card * ∑ j ∈ s.erase i, y j ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((s.erase i).card : ℝ) = s.card - 1 := by
    rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i, hi⟩)]
    simp
  have hsplit : ∑ j ∈ s, y j ^ 2 = y i ^ 2 + ∑ j ∈ s.erase i, y j ^ 2 :=
    (add_sum_erase s (fun j => y j ^ 2) hi).symm
  rw [hcard] at hcs
  have hyi2 : y i ^ 2 = (∑ j ∈ s.erase i, y j) ^ 2 := by rw [hrest]; ring
  rw [hsplit]
  nlinarith [hyi2, hcs]

/-- Each output of LayerNorm is at most `√(n - 1)` in size (`ε ≥ 0`). -/
theorem abs_layerNorm_le (hε : 0 ≤ ε) (hi : i ∈ s) : |layerNorm s ε x i| ≤ √(s.card - 1) := by
  set y := fun j => x j - (∑ k ∈ s, x k) / s.card with hydef
  have hy : ∑ j ∈ s, y j = 0 := sum_center_eq_zero
  set S := ∑ j ∈ s, y j ^ 2 with hSdef
  have hS : 0 ≤ S := sum_nonneg fun j _ => sq_nonneg _
  have hnpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr ⟨i, hi⟩)
  have key := card_mul_sq_le_of_sum_eq_zero hy hi
  have h1 : (1 : ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr ⟨i, hi⟩
  rw [layerNorm_eq_rmsNorm, rmsNorm_def, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  change (y i / √(S / s.card + ε)) ^ 2 ≤ s.card - 1
  rw [div_pow, Real.sq_sqrt (by positivity)]
  rcases eq_or_lt_of_le (add_nonneg (div_nonneg hS hnpos.le) hε) with h0 | hpos
  · rw [← h0, div_zero]
    linarith
  · rw [div_le_iff₀ hpos]
    have h2 : y i ^ 2 ≤ (s.card - 1) * (S / s.card) := by
      rw [mul_div_assoc', le_div_iff₀ hnpos]
      linarith
    nlinarith

/-- A number below `1 / √a`, tested without a square root: `0 ≤ q` and `q² a ≤ 1`. -/
theorem le_inv_sqrt_of_sq_mul_le {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (h : q ^ 2 * a ≤ 1) :
    q ≤ (√a)⁻¹ := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hq1 : q * √a ≤ 1 := by
    have h0 : 0 ≤ q * √a := mul_nonneg hq hsa.le
    have h2 : (q * √a) ^ 2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt ha.le]; exact h
    nlinarith
  rw [← one_div, le_div_iff₀ hsa]
  exact hq1

/-- A number above `1 / √a`, tested without a square root: `0 ≤ q` and `1 ≤ q² a`. -/
theorem inv_sqrt_le_of_le_sq_mul {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (h : 1 ≤ q ^ 2 * a) :
    (√a)⁻¹ ≤ q := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hq1 : 1 ≤ q * √a := by
    have h0 : 0 ≤ q * √a := mul_nonneg hq hsa.le
    have h2 : 1 ≤ (q * √a) ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]; exact h
    nlinarith
  rw [inv_le_iff_one_le_mul₀' hsa]
  linarith [mul_comm q √a]

/-- The size of RMSNorm's output as a function of the input's size `t ≥ 0`: `t / √(t² / n + ε)`
    moves by at most `1 / √ε` times the change in `t`. -/
theorem abs_div_sqrt_sub_le {n ε X Y : ℝ} (hn : 0 < n) (hε : 0 < ε) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    |X / √(X ^ 2 / n + ε) - Y / √(Y ^ 2 / n + ε)| ≤ |X - Y| / √ε := by
  -- the larger one first
  wlog hYX : Y ≤ X generalizing X Y
  · rw [abs_sub_comm, abs_sub_comm X Y]
    exact this hY hX (le_of_not_ge hYX)
  have hA : 0 < X ^ 2 / n + ε := by positivity
  have hB : 0 < Y ^ 2 / n + ε := by positivity
  set A := √(X ^ 2 / n + ε) with hAdef
  set B := √(Y ^ 2 / n + ε) with hBdef
  have hA0 : 0 < A := Real.sqrt_pos.mpr hA
  have hB0 : 0 < B := Real.sqrt_pos.mpr hB
  have hse : 0 < √ε := Real.sqrt_pos.mpr hε
  have hBA : B ≤ A := Real.sqrt_le_sqrt (by gcongr)
  have heB : √ε ≤ B :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Y, hn.le, div_nonneg (sq_nonneg Y) hn.le])
  -- the map is nondecreasing: Y / B ≤ X / A
  have hmono : Y / B ≤ X / A := by
    rw [div_le_div_iff₀ hB0 hA0]
    have h1 : (Y * A) ^ 2 ≤ (X * B) ^ 2 := by
      rw [mul_pow, mul_pow, hAdef, hBdef, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
      have : Y ^ 2 ≤ X ^ 2 := by nlinarith
      have e : X ^ 2 * (Y ^ 2 / n + ε) - Y ^ 2 * (X ^ 2 / n + ε) = ε * (X ^ 2 - Y ^ 2) := by ring
      nlinarith [mul_le_mul_of_nonneg_left this hε.le]
    nlinarith [mul_nonneg hY hA0.le, mul_nonneg hX hB0.le]
  -- `t / √ε - t / √(t² / n + ε)` is nondecreasing: a product of two nondecreasing nonnegatives
  have hk : (√ε)⁻¹ - A⁻¹ ≥ (√ε)⁻¹ - B⁻¹ := by
    have : A⁻¹ ≤ B⁻¹ := inv_anti₀ hB0 hBA
    linarith
  have hkY : 0 ≤ (√ε)⁻¹ - B⁻¹ := by
    have : B⁻¹ ≤ (√ε)⁻¹ := inv_anti₀ hse heB
    linarith
  have hgrow : Y * ((√ε)⁻¹ - B⁻¹) ≤ X * ((√ε)⁻¹ - A⁻¹) :=
    calc Y * ((√ε)⁻¹ - B⁻¹) ≤ X * ((√ε)⁻¹ - B⁻¹) := mul_le_mul_of_nonneg_right hYX hkY
      _ ≤ X * ((√ε)⁻¹ - A⁻¹) := mul_le_mul_of_nonneg_left hk hX
  rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hYX)]
  rw [div_eq_mul_inv X A, div_eq_mul_inv Y B, div_eq_mul_inv (X - Y)]
  nlinarith

/-- RMSNorm moves by at most `1 / √ε` times its input, in Euclidean distance (`ε > 0`):
    `∑ (rmsNorm x i - rmsNorm y i)² ≤ ∑ (x i - y i)² / ε`. -/
theorem sum_sq_rmsNorm_sub_le (hε : 0 < ε) :
    ∑ i ∈ s, (rmsNorm s ε x i - rmsNorm s ε y i) ^ 2 ≤ (∑ i ∈ s, (x i - y i) ^ 2) / ε := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  set SX := ∑ j ∈ s, x j ^ 2 with hSX
  set SY := ∑ j ∈ s, y j ^ 2 with hSY
  set C := ∑ j ∈ s, x j * y j with hC
  have hSX0 : 0 ≤ SX := sum_nonneg fun j _ => sq_nonneg _
  have hSY0 : 0 ≤ SY := sum_nonneg fun j _ => sq_nonneg _
  set X := √SX with hX
  set Y := √SY with hY
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hXX : X ^ 2 = SX := Real.sq_sqrt hSX0
  have hYY : Y ^ 2 = SY := Real.sq_sqrt hSY0
  set a := (√(SX / s.card + ε))⁻¹ with ha
  set b := (√(SY / s.card + ε))⁻¹ with hb
  have hse : 0 < √ε := Real.sqrt_pos.mpr hε
  have ha0 : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hb0 : 0 ≤ b := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have haε : a ≤ (√ε)⁻¹ := inv_anti₀ hse (Real.sqrt_le_sqrt (by
    have := div_nonneg hSX0 hn.le
    linarith))
  have hbε : b ≤ (√ε)⁻¹ := inv_anti₀ hse (Real.sqrt_le_sqrt (by
    have := div_nonneg hSY0 hn.le
    linarith))
  have hab : a * b ≤ 1 / ε := by
    have : (√ε)⁻¹ * (√ε)⁻¹ = 1 / ε := by
      rw [← mul_inv, Real.mul_self_sqrt hε.le, one_div]
    calc a * b ≤ (√ε)⁻¹ * (√ε)⁻¹ := mul_le_mul haε hbε hb0 (inv_nonneg.mpr hse.le)
      _ = 1 / ε := this
  -- Cauchy–Schwarz: C ≤ X Y
  have hCS : C ≤ X * Y := by
    have h1 : C ^ 2 ≤ SX * SY := sum_mul_sq_le_sq_mul_sq s x y
    have h2 : |C| ≤ X * Y := by
      rw [← Real.sqrt_mul hSX0, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h1
    exact le_trans (le_abs_self C) h2
  -- the one-dimensional bound, for the sizes
  have h1d := abs_div_sqrt_sub_le hn hε hX0 hY0
  rw [hXX, hYY] at h1d
  have h1d' : (a * X - b * Y) ^ 2 ≤ (X - Y) ^ 2 / ε := by
    have e1 : X / √(SX / s.card + ε) = a * X := by rw [ha, div_eq_inv_mul]
    have e2 : Y / √(SY / s.card + ε) = b * Y := by rw [hb, div_eq_inv_mul]
    rw [e1, e2] at h1d
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1d 2
    rw [sq_abs, div_pow, sq_abs, Real.sq_sqrt hε.le] at hsq
    exact hsq
  -- expand both sums
  have hl : ∑ i ∈ s, (rmsNorm s ε x i - rmsNorm s ε y i) ^ 2
      = a ^ 2 * SX + b ^ 2 * SY - 2 * a * b * C := by
    have : ∀ i, (rmsNorm s ε x i - rmsNorm s ε y i) ^ 2
        = a ^ 2 * x i ^ 2 + b ^ 2 * y i ^ 2 - 2 * a * b * (x i * y i) := by
      intro i
      simp only [rmsNorm, ha, hb, hSX, hSY, div_eq_inv_mul]
      ring
    simp_rw [this, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rfl
  have hr : ∑ i ∈ s, (x i - y i) ^ 2 = SX + SY - 2 * C := by
    have : ∀ i, (x i - y i) ^ 2 = x i ^ 2 + y i ^ 2 - 2 * (x i * y i) := fun i => by ring
    simp_rw [this, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rfl
  rw [hl, hr, ← hXX, ← hYY]
  have hcoef : 0 ≤ 1 / ε - a * b := by linarith
  have key : 2 * C * (1 / ε - a * b) ≤ 2 * (X * Y) * (1 / ε - a * b) := by
    have := mul_le_mul_of_nonneg_right hCS hcoef
    linarith
  have hdiv : (X ^ 2 + Y ^ 2 - 2 * C) / ε = (X ^ 2 + Y ^ 2 - 2 * C) * (1 / ε) := by ring
  have hdiv2 : (X - Y) ^ 2 / ε = (X - Y) ^ 2 * (1 / ε) := by ring
  rw [hdiv]
  rw [hdiv2] at h1d'
  nlinarith

/-- Centring does not increase distances: `∑ ((x i - x̄) - (y i - ȳ))² ≤ ∑ (x i - y i)²`. -/
theorem sum_sq_center_sub_le :
    ∑ i ∈ s, ((x i - (∑ k ∈ s, x k) / s.card) - (y i - (∑ k ∈ s, y k) / s.card)) ^ 2
      ≤ ∑ i ∈ s, (x i - y i) ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
  set m := (∑ k ∈ s, x k) / s.card - (∑ k ∈ s, y k) / s.card with hm
  have e : ∀ i, (x i - (∑ k ∈ s, x k) / s.card) - (y i - (∑ k ∈ s, y k) / s.card)
      = (x i - y i) - m := fun i => by rw [hm]; ring
  simp_rw [e]
  have hsum : ∑ i ∈ s, (x i - y i) = s.card * m := by
    rw [hm, sum_sub_distrib]
    field_simp
  have : ∑ i ∈ s, ((x i - y i) - m) ^ 2 = ∑ i ∈ s, (x i - y i) ^ 2 - s.card * m ^ 2 := by
    have h2 : ∀ i, ((x i - y i) - m) ^ 2 = (x i - y i) ^ 2 - 2 * m * (x i - y i) + m ^ 2 :=
      fun i => by ring
    simp_rw [h2, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, sum_const, nsmul_eq_mul]
    ring
  rw [this]
  nlinarith [sq_nonneg m, (Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]

/-- LayerNorm moves by at most `1 / √ε` times its input, in Euclidean distance (`ε > 0`). -/
theorem sum_sq_layerNorm_sub_le (hε : 0 < ε) :
    ∑ i ∈ s, (layerNorm s ε x i - layerNorm s ε y i) ^ 2 ≤ (∑ i ∈ s, (x i - y i) ^ 2) / ε := by
  simp only [layerNorm_eq_rmsNorm]
  refine le_trans (sum_sq_rmsNorm_sub_le hε) ?_
  exact div_le_div_of_nonneg_right sum_sq_center_sub_le hε.le

end MechLib
