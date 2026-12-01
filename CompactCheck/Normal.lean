import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import CompactCheck.NormalTable
import CompactCheck.Bins

/-!
# Real inputs from the standard normal: cells of equal probability

For a network whose inputs are `n` real numbers, each from the standard normal distribution and independent,
"how often is the network right" is the probability of a set `A` of real vectors. This file gives the one
way a checker needs to bound such a probability from below, with no measure theory left to do:

* cut the real line into `K` bins of probability exactly `1 / K` (the cut points are the quantiles);
* a cell is a choice of one bin per coordinate, so there are `K ^ n` cells, each of probability `1 / K ^ n`,
  and different cells do not overlap;
* so if `A` holds every point of `m` different cells, its probability is at least `m / K ^ n`
  (`cells_le_measure`).

The cut points are not rational. A checker knows them through a table of rational bounds, and the theorem
asks for the cells of *every* choice of cut points within the table's bounds, in increasing order. The table
is tested in exact arithmetic (`NormalTable.lean`), and a table that passes the test does bound the cut points
(`tableOk_sound`): that is where the normal distribution's numbers are proved, from a series for
`∫ exp (-s^2 / 2)` with a proved error on either side and Mathlib's 20 decimals of π.

The measure is Mathlib's: `gaussianReal 0 1` for one coordinate and `Measure.pi` for the vector.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace CompactCheck.Normal

noncomputable section

/-! ## Polynomial bounds of `exp (-y)` for `0 ≤ y`

The partial sums of the series of `exp (-y)` lie alternately below and above it. -/

/-- The first `n` terms of the series of `exp (-y)`. -/
def expSum (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-y) ^ k / (k.factorial : ℝ)

theorem continuous_expSum (n : ℕ) : Continuous (expSum n) := by
  unfold expSum
  exact continuous_finsetSum _ fun k _ => by fun_prop

theorem integral_neg_pow (k : ℕ) (y : ℝ) :
    ∫ s in (0 : ℝ)..y, (-s) ^ k = -((-y) ^ (k + 1)) / ((k : ℝ) + 1) := by
  have h : ∫ s in (0 : ℝ)..y, (-s) ^ k = ∫ s in (-y)..(-0), s ^ k :=
    intervalIntegral.integral_comp_neg fun x : ℝ => x ^ k
  rw [h, integral_pow, neg_zero, zero_pow (Nat.succ_ne_zero k), zero_sub]

theorem expSum_succ (n : ℕ) (y : ℝ) :
    expSum (n + 1) y = 1 - ∫ s in (0 : ℝ)..y, expSum n s := by
  have hint : ∫ s in (0 : ℝ)..y, expSum n s =
      ∑ k ∈ Finset.range n, -((-y) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    unfold expSum
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_div, integral_neg_pow, Nat.factorial_succ]
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [hint, Finset.sum_neg_distrib]
  unfold expSum
  rw [Finset.sum_range_succ']
  simp
  ring

/-- `exp (-y)` minus its first `n` terms has the sign of `(-1) ^ n`. -/
theorem expSum_alt (n : ℕ) : ∀ y : ℝ, 0 ≤ y → 0 ≤ (-1) ^ n * (Real.exp (-y) - expSum n y) := by
  induction n with
  | zero =>
    intro y _
    simp [expSum, (Real.exp_pos _).le]
  | succ n ih =>
    intro y hy
    have hexp : Real.exp (-y) = 1 - ∫ s in (0 : ℝ)..y, Real.exp (-s) := by
      have h : ∫ s in (0 : ℝ)..y, Real.exp (-s) = ∫ s in (-y)..(-0), Real.exp s :=
        intervalIntegral.integral_comp_neg fun x : ℝ => Real.exp x
      rw [h, integral_exp, neg_zero, Real.exp_zero]
      ring
    have hi1 : IntervalIntegrable (fun s : ℝ => Real.exp (-s)) volume 0 y :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable (expSum n) volume 0 y :=
      (continuous_expSum n).intervalIntegrable _ _
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..y, (-1) ^ n * (Real.exp (-s) - expSum n s) :=
      intervalIntegral.integral_nonneg hy fun s hs => ih s hs.1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2] at hnonneg
    rw [expSum_succ, hexp, pow_succ]
    linarith

/-! ## The integral `G t = ∫ s in 0..t, exp (-s^2 / 2)` and its series -/

/-- `∫ s in 0..t, exp (-s^2 / 2)`: the standard normal's distribution function is
    `1/2 + G t / sqrt (2 π)` (`cdf_eq`). -/
def G (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-(s ^ 2) / 2)

theorem intervalIntegrable_gauss (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) volume a b :=
  Continuous.intervalIntegrable (by fun_prop) _ _

/-- The series of `NormalTable.lean`, over the real numbers. -/
def realSeries (t : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (-1) ^ k * t ^ (2 * k + 1) / ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ)

theorem integral_expSum_sq (n : ℕ) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, expSum n (s ^ 2 / 2) = realSeries t n := by
  unfold expSum realSeries
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h : ∀ s : ℝ, (-(s ^ 2 / 2)) ^ k / (k.factorial : ℝ) =
      ((-1) ^ k / (2 ^ k * (k.factorial : ℝ))) * s ^ (2 * k) := by
    intro s
    rw [neg_pow, div_pow, ← pow_mul]
    field_simp
  simp only [h]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero (2 * k)), sub_zero]
  push_cast
  field_simp

/-- `G t` minus the first `n` terms of its series has the sign of `(-1) ^ n`, for `0 ≤ t`. -/
theorem G_series (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (-1) ^ n * (G t - realSeries t n) := by
  have hi2 : IntervalIntegrable (fun s : ℝ => expSum n (s ^ 2 / 2)) volume 0 t :=
    Continuous.intervalIntegrable ((continuous_expSum n).comp (by fun_prop)) _ _
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t,
      (-1) ^ n * (Real.exp (-(s ^ 2) / 2) - expSum n (s ^ 2 / 2)) :=
    intervalIntegral.integral_nonneg ht fun s _ => by
      have h := expSum_alt n (s ^ 2 / 2) (by positivity)
      rwa [← neg_div] at h
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intervalIntegrable_gauss 0 t) hi2, integral_expSum_sq] at hnonneg
  exact hnonneg

theorem G_zero : G 0 = 0 := by
  unfold G
  exact intervalIntegral.integral_same

theorem G_sub (a b : ℝ) : G b - G a = ∫ s in a..b, Real.exp (-(s ^ 2) / 2) := by
  unfold G
  exact intervalIntegral.integral_interval_sub_left (intervalIntegrable_gauss 0 b)
    (intervalIntegrable_gauss 0 a)

theorem G_mono {a b : ℝ} (hab : a ≤ b) : G a ≤ G b := by
  have h : 0 ≤ G b - G a := by
    rw [G_sub]
    exact intervalIntegral.integral_nonneg hab fun _ _ => (Real.exp_pos _).le
  linarith

theorem G_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ G t := by
  have h := G_mono ht
  rwa [G_zero] at h

theorem G_neg (t : ℝ) : G (-t) = -G t := by
  have h : ∫ s in (0 : ℝ)..t, Real.exp (-((-s) ^ 2) / 2) = ∫ s in (-t)..(-0), Real.exp (-(s ^ 2) / 2) :=
    intervalIntegral.integral_comp_neg fun x : ℝ => Real.exp (-(x ^ 2) / 2)
  simp only [neg_sq, neg_zero] at h
  unfold G
  rw [intervalIntegral.integral_symm (-t) 0, h]

theorem G_nonpos {t : ℝ} (ht : t ≤ 0) : G t ≤ 0 := by
  have h := G_nonneg (neg_nonneg.mpr ht)
  rw [G_neg] at h
  linarith

theorem continuous_G : Continuous G := by
  unfold G
  exact intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_gauss a b) 0

/-! ## The standard normal distribution and its distribution function -/

/-- The standard normal distribution: Mathlib's Gaussian measure with mean 0 and variance 1. -/
abbrev stdNormal : Measure ℝ := gaussianReal 0 1

/-- The distribution function of the standard normal: the probability of a number at most `t`. -/
def cdf (t : ℝ) : ℝ := (stdNormal (Iic t)).toReal

theorem cdf_nonneg (t : ℝ) : 0 ≤ cdf t := ENNReal.toReal_nonneg

theorem cdf_mono : Monotone cdf := fun _ _ hab =>
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.mpr hab))

theorem stdNormal_Iic_eq (t : ℝ) : stdNormal (Iic t) = ENNReal.ofReal (cdf t) :=
  (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

theorem stdNormal_Ioc {a b : ℝ} (hab : a ≤ b) :
    stdNormal (Ioc a b) = ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (G b - G a)) := by
  have hf : ∀ x : ℝ, gaussianPDFReal 0 1 x = (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
    intro x
    simp [gaussianPDFReal]
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ← intervalIntegral.integral_of_le hab, G_sub]
  simp only [hf]
  rw [intervalIntegral.integral_const_mul]

theorem stdNormal_Iic_zero : stdNormal (Iic 0) = 1 / 2 := by
  have hsymm : stdNormal (Iic 0) = stdNormal (Ici 0) := by
    have h : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      have h' := gaussianReal_map_neg (μ := 0) (v := 1)
      rwa [neg_zero] at h'
    have h2 : (gaussianReal 0 1).map (fun x : ℝ => -x) (Iic 0) = gaussianReal 0 1 (Ici 0) := by
      rw [Measure.map_apply measurable_neg measurableSet_Iic]
      congr 1
      ext x
      simp
    rw [h] at h2
    exact h2
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h2 : stdNormal (Ioi 0) = stdNormal (Ici 0) := measure_congr Ioi_ae_eq_Ici
  have h3 : stdNormal (Iic 0) + stdNormal (Ioi 0) = 1 := by
    rw [← compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
  rw [h2, ← hsymm] at h3
  rw [ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, two_mul]
  exact h3

theorem cdf_zero : cdf 0 = 1 / 2 := by
  unfold cdf
  rw [stdNormal_Iic_zero]
  simp

theorem cdf_eq (t : ℝ) : cdf t = 1 / 2 + (√(2 * Real.pi))⁻¹ * G t := by
  have key : ∀ a b : ℝ, a ≤ b → cdf b = cdf a + (√(2 * Real.pi))⁻¹ * (G b - G a) := by
    intro a b hab
    have hd : Disjoint (Iic a) (Ioc a b) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact absurd hx (not_le.mpr hx'.1)
    unfold cdf
    rw [← Iic_union_Ioc_eq_Iic hab, measure_union hd measurableSet_Ioc,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), stdNormal_Ioc hab,
      ENNReal.toReal_ofReal]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sub_nonneg.mpr (G_mono hab))
  rcases le_total 0 t with ht | ht
  · rw [key 0 t ht, cdf_zero, G_zero, sub_zero]
  · have h := key t 0 ht
    rw [cdf_zero, G_zero] at h
    linarith

theorem continuous_cdf : Continuous cdf := by
  have h : cdf = fun t => 1 / 2 + (√(2 * Real.pi))⁻¹ * G t := funext cdf_eq
  rw [h]
  exact continuous_const.add (continuous_const.mul continuous_G)

theorem stdNormal_Ioc_eq {a b : ℝ} (hab : a ≤ b) :
    stdNormal (Ioc a b) = ENNReal.ofReal (cdf b - cdf a) := by
  rw [stdNormal_Ioc hab, cdf_eq, cdf_eq]
  congr 1
  ring

theorem stdNormal_Ioi_eq (t : ℝ) : stdNormal (Ioi t) = ENNReal.ofReal (1 - cdf t) := by
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, stdNormal_Iic_eq,
    ENNReal.ofReal_sub _ (cdf_nonneg t), ENNReal.ofReal_one]

/-! ## Bins of equal probability -/

variable {K : ℕ} {q : ℕ → ℝ}

/-- Cut points for `K` bins of equal probability: the distribution function is `j / K` at `q j`, for
    `0 < j < K`. -/
def IsQuantiles (K : ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ j, 0 < j → j < K → cdf (q j) = (j : ℝ) / K

theorem IsQuantiles.lt (h : IsQuantiles K q) {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < K) :
    q i < q j := by
  by_contra hcon
  have hle := cdf_mono (not_lt.mp hcon)
  rw [h i hi (hij.trans hj), h j (hi.trans hij) hj] at hle
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.zero_lt_of_lt hj
  rw [div_le_div_iff_of_pos_right hK] at hle
  have hle' : j ≤ i := by exact_mod_cast hle
  omega

theorem IsQuantiles.increasing (h : IsQuantiles K q) : Increasing K q :=
  fun _ _ hi hij hj => h.lt hi hij hj

theorem measurableSet_bin (K : ℕ) (q : ℕ → ℝ) (j : ℕ) : MeasurableSet (bin K q j) := by
  unfold bin
  split_ifs
  · exact measurableSet_Iic
  · exact measurableSet_Ioi
  · exact measurableSet_Ioc

/-- Every bin has probability `1 / K`. -/
theorem stdNormal_bin (hK : 2 ≤ K) (h : IsQuantiles K q) {j : ℕ} (hj : j < K) :
    stdNormal (bin K q j) = (K : ℝ≥0∞)⁻¹ := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hinv : ENNReal.ofReal ((K : ℝ)⁻¹) = (K : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hKr, ENNReal.ofReal_natCast]
  unfold bin
  split_ifs with h0 h1
  · rw [stdNormal_Iic_eq, h 1 one_pos (by omega), ← hinv]
    congr 1
    simp
  · rw [stdNormal_Ioi_eq, h j (by omega) hj, ← hinv]
    congr 1
    have hjK : (j : ℝ) = (K : ℝ) - 1 := by
      have : ((j + 1 : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast h1
      push_cast at this
      linarith
    rw [hjK]
    field_simp
    ring
  · rw [stdNormal_Ioc_eq (h.lt (by omega) (by omega) (by omega)).le, h j (by omega) hj,
      h (j + 1) (by omega) (by omega), ← hinv]
    congr 1
    push_cast
    field_simp
    ring

/-! ## Cells -/

/-- The standard normal distribution of `n` independent numbers. -/
abbrev stdNormalVec (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => stdNormal

/-- The cell of the bins `c`: the vectors whose coordinate `i` lies in bin `c i`. -/
def cell (K : ℕ) (q : ℕ → ℝ) {n : ℕ} (c : Fin n → Fin K) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i => bin K q (c i)

theorem mem_cell {n : ℕ} {c : Fin n → Fin K} {x : Fin n → ℝ} :
    x ∈ cell K q c ↔ ∀ i, x i ∈ bin K q (c i) := by
  simp [cell, Set.mem_pi]

theorem measurableSet_cell {n : ℕ} (c : Fin n → Fin K) : MeasurableSet (cell K q c) :=
  MeasurableSet.univ_pi fun i => measurableSet_bin K q (c i)

/-- Every cell has probability `1 / K ^ n`. -/
theorem stdNormalVec_cell (hK : 2 ≤ K) (h : IsQuantiles K q) {n : ℕ} (c : Fin n → Fin K) :
    stdNormalVec n (cell K q c) = ((K : ℝ≥0∞)⁻¹) ^ n := by
  unfold cell stdNormalVec
  rw [Measure.pi_pi]
  simp [stdNormal_bin hK h (c _).isLt]

/-- Different cells do not overlap. -/
theorem cell_disjoint (h : IsQuantiles K q) {n : ℕ} {c c' : Fin n → Fin K} (hne : c ≠ c') :
    Disjoint (cell K q c) (cell K q c') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 := mem_cell.mp hx i
  have h2 := mem_cell.mp hx' i
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
  · exact lt_irrefl _ (bin_lt h.increasing hlt (c' i).isLt h1 h2)
  · exact lt_irrefl _ (bin_lt h.increasing hgt (c i).isLt h2 h1)

/-- A set that holds `m` different cells has probability at least `m / K ^ n`. -/
theorem card_le_of_cells (hK : 2 ≤ K) (h : IsQuantiles K q) {n : ℕ} (S : Finset (Fin n → Fin K))
    (A : Set (Fin n → ℝ)) (hA : ∀ c ∈ S, cell K q c ⊆ A) :
    (S.card : ℝ≥0∞) ≤ (K : ℝ≥0∞) ^ n * stdNormalVec n A := by
  have hsub : (⋃ c ∈ S, cell K q c) ⊆ A := Set.iUnion₂_subset hA
  have hμ : stdNormalVec n (⋃ c ∈ S, cell K q c) = S.card * ((K : ℝ≥0∞)⁻¹) ^ n := by
    rw [measure_biUnion_finset (fun c _ c' _ hne => cell_disjoint h hne)
      (fun c _ => measurableSet_cell c)]
    simp [stdNormalVec_cell hK h]
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by
    have : K ≠ 0 := by omega
    exact_mod_cast this
  have hKt : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  calc (S.card : ℝ≥0∞) = (K : ℝ≥0∞) ^ n * (S.card * ((K : ℝ≥0∞)⁻¹) ^ n) := by
        rw [mul_left_comm, ← mul_pow, ENNReal.mul_inv_cancel hK0 hKt, one_pow, mul_one]
    _ = (K : ℝ≥0∞) ^ n * stdNormalVec n (⋃ c ∈ S, cell K q c) := by rw [hμ]
    _ ≤ (K : ℝ≥0∞) ^ n * stdNormalVec n A := by gcongr

/-! ## Tables of bounds of the cut points -/

/-- A table of bounds of the cut points of `K` bins: for `0 < j < K`, the distribution function is at most
    `j / K` at `lo j` and at least `j / K` at `hi j`. -/
def TableBounds (K : ℕ) (lo hi : ℕ → ℝ) : Prop :=
  ∀ j, 0 < j → j < K → lo j ≤ hi j ∧ cdf (lo j) ≤ (j : ℝ) / K ∧ (j : ℝ) / K ≤ cdf (hi j)

/-- Within a table's bounds there are cut points. -/
theorem exists_quantiles {lo hi : ℕ → ℝ} (ht : TableBounds K lo hi) :
    ∃ q : ℕ → ℝ, IsQuantiles K q ∧ ∀ j, 0 < j → j < K → lo j ≤ q j ∧ q j ≤ hi j := by
  have hex : ∀ j, ∃ x : ℝ, 0 < j → j < K → cdf x = (j : ℝ) / K ∧ lo j ≤ x ∧ x ≤ hi j := by
    intro j
    by_cases hj : 0 < j ∧ j < K
    · obtain ⟨hle, h1, h2⟩ := ht j hj.1 hj.2
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hle continuous_cdf.continuousOn ⟨h1, h2⟩
      exact ⟨x, fun _ _ => ⟨hfx, hx.1, hx.2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose q hq using hex
  exact ⟨q, fun j h1 h2 => (hq j h1 h2).1, fun j h1 h2 => (hq j h1 h2).2⟩

/-- **Counting cells bounds the probability.** Given a table of bounds of the cut points of `K ≥ 2` bins, a
    set `A` of vectors of `n` numbers and `m` different cells: if, for every choice of cut points within the
    table's bounds and in increasing order, `A` holds every point of each of the `m` cells, then
    `m ≤ K ^ n * P(A)` for `n` independent standard normal numbers. -/
theorem cells_le_measure (hK : 2 ≤ K) {lo hi : ℕ → ℝ} (ht : TableBounds K lo hi) {n : ℕ}
    (S : Finset (Fin n → Fin K)) (A : Set (Fin n → ℝ))
    (hA : ∀ q : ℕ → ℝ, (∀ j, 0 < j → j < K → lo j ≤ q j ∧ q j ≤ hi j) →
      Increasing K q → ∀ c ∈ S, cell K q c ⊆ A) :
    (S.card : ℝ≥0∞) ≤ (K : ℝ≥0∞) ^ n * stdNormalVec n A := by
  obtain ⟨q, hq, hb⟩ := exists_quantiles ht
  exact card_le_of_cells hK hq S A (hA q hb hq.increasing)

/-! ## The test of `NormalTable.lean` is right -/

theorem realSeries_succ (t : ℝ) (n : ℕ) :
    realSeries t (n + 1) =
      realSeries t n + (-1) ^ n * t ^ (2 * n + 1) / ((2 ^ n * n.factorial * (2 * n + 1) : ℕ) : ℝ) := by
  unfold realSeries
  rw [Finset.sum_range_succ]

theorem series_cast (t : ℚ) (n : ℕ) : ((series t n : ℚ) : ℝ) = realSeries (t : ℝ) n := by
  induction n with
  | zero => simp [series, realSeries]
  | succ n ih =>
    rw [realSeries_succ, ← ih]
    simp only [series, seriesTerm]
    push_cast
    rfl

theorem pi_lt_piUp : Real.pi < ((piUp : ℚ) : ℝ) := by
  have e : ((piUp : ℚ) : ℝ) = 3.14159265358979323847 := by
    simp only [piUp]
    norm_num
  rw [e]
  exact Real.pi_lt_d20

theorem piLow_lt_pi : ((piLow : ℚ) : ℝ) < Real.pi := by
  have e : ((piLow : ℚ) : ℝ) = 3.14159265358979323846 := by
    simp only [piLow]
    norm_num
  rw [e]
  exact Real.pi_gt_d20

/-- `sqrt (2 π)`, which the test never computes. -/
def s2pi : ℝ := √(2 * Real.pi)

theorem s2pi_pos : 0 < s2pi := Real.sqrt_pos.mpr (by positivity)

theorem s2pi_mul_self : s2pi * s2pi = 2 * Real.pi := Real.mul_self_sqrt (by positivity)

theorem upperOk_sound {t p : ℚ} (hp : 0 ≤ p) (h : upperOk t p = true) :
    (p : ℝ) ≤ s2pi⁻¹ * G t := by
  simp only [upperOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ht, hL⟩, hsq⟩ := h
  have ht' : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hp' : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hL' : (0 : ℝ) ≤ realSeries (t : ℝ) (2 * terms) := by
    rw [← series_cast]
    exact_mod_cast hL
  have hsq' : 2 * ((piUp : ℚ) : ℝ) * ((p : ℝ) * p) ≤
      realSeries (t : ℝ) (2 * terms) * realSeries (t : ℝ) (2 * terms) := by
    rw [← series_cast]
    exact_mod_cast hsq
  have hG : realSeries (t : ℝ) (2 * terms) ≤ G t := by
    have h := G_series (2 * terms) ht'
    rw [pow_mul, neg_one_sq, one_pow, one_mul] at h
    linarith
  have hle : (p : ℝ) * s2pi ≤ realSeries (t : ℝ) (2 * terms) := by
    by_contra hcon
    have hlt := mul_self_lt_mul_self hL' (not_le.mp hcon)
    have h2 : (p : ℝ) * s2pi * (p * s2pi) = 2 * Real.pi * (p * p) := by
      rw [← s2pi_mul_self]
      ring
    have h3 : 2 * Real.pi * ((p : ℝ) * p) ≤ 2 * ((piUp : ℚ) : ℝ) * (p * p) := by
      have := mul_nonneg hp' hp'
      have := pi_lt_piUp
      nlinarith
    linarith
  rw [le_inv_mul_iff₀ s2pi_pos, mul_comm]
  linarith

theorem lowerOk_sound {t p : ℚ} (hp : 0 ≤ p) (h : lowerOk t p = true) :
    s2pi⁻¹ * G t ≤ (p : ℝ) := by
  have hp' : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rcases le_total (t : ℝ) 0 with ht | ht
  · have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr s2pi_pos.le) (G_nonpos ht)
    linarith
  · simp only [lowerOk, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ht0 | hsq
    · have ht0' : (t : ℝ) ≤ 0 := by exact_mod_cast ht0
      have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr s2pi_pos.le) (G_nonpos ht0')
      linarith
    · have hsq' : realSeries (t : ℝ) (2 * terms + 1) * realSeries (t : ℝ) (2 * terms + 1) ≤
          2 * ((piLow : ℚ) : ℝ) * ((p : ℝ) * p) := by
        rw [← series_cast]
        exact_mod_cast hsq
      have hG : G t ≤ realSeries (t : ℝ) (2 * terms + 1) := by
        have h := G_series (2 * terms + 1) ht
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at h
        linarith
      have hle : G t ≤ (p : ℝ) * s2pi := by
        by_contra hcon
        have hps : 0 ≤ (p : ℝ) * s2pi := mul_nonneg hp' s2pi_pos.le
        have hlt := mul_self_lt_mul_self hps (lt_of_lt_of_le (not_le.mp hcon) hG)
        have h2 : (p : ℝ) * s2pi * (p * s2pi) = 2 * Real.pi * (p * p) := by
          rw [← s2pi_mul_self]
          ring
        have h3 : 2 * ((piLow : ℚ) : ℝ) * ((p : ℝ) * p) ≤ 2 * Real.pi * (p * p) := by
          have := mul_nonneg hp' hp'
          have := piLow_lt_pi
          nlinarith
        linarith
      rw [inv_mul_le_iff₀ s2pi_pos, mul_comm]
      exact hle

theorem cdf_eq' (t : ℝ) : cdf t = 1 / 2 + s2pi⁻¹ * G t := cdf_eq t

/-- An entry that passes the test bounds its cut point. -/
theorem entryOk_sound {K j : ℕ} {lo hi : ℚ} (h : entryOk K j lo hi = true) :
    (lo : ℝ) ≤ (hi : ℝ) ∧ cdf (lo : ℝ) ≤ (j : ℝ) / K ∧ (j : ℝ) / K ≤ cdf (hi : ℝ) := by
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, h⟩ := h
  have hpc : (((j : ℚ) / (K : ℚ) - 1 / 2 : ℚ) : ℝ) = (j : ℝ) / K - 1 / 2 := by push_cast; ring
  refine ⟨by exact_mod_cast hle, ?_⟩
  rw [cdf_eq', cdf_eq']
  split_ifs at h with hp
  · simp only [Bool.and_eq_true] at h
    have h1 := lowerOk_sound hp h.1
    have h2 := upperOk_sound hp h.2
    rw [hpc] at h1 h2
    constructor <;> linarith
  · have hp' : (0 : ℚ) ≤ -((j : ℚ) / (K : ℚ) - 1 / 2) := by linarith [not_le.mp hp]
    simp only [Bool.and_eq_true] at h
    have h1 := lowerOk_sound hp' h.1
    have h2 := upperOk_sound hp' h.2
    simp only [Rat.cast_neg] at h1 h2
    rw [hpc, G_neg] at h1 h2
    constructor <;> linarith

/-- A table that passes the test bounds the cut points: entry `j - 1` of the two arrays is for cut point
    `j`. -/
theorem tableOk_sound {K : ℕ} {lo hi : Array ℚ} (h : tableOk K lo hi = true) :
    2 ≤ K ∧ TableBounds K (fun j => ((lo.getD (j - 1) 0 : ℚ) : ℝ))
      (fun j => ((hi.getD (j - 1) 0 : ℚ) : ℝ)) := by
  simp only [tableOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hK, _⟩, _⟩, hall⟩ := h
  refine ⟨hK, fun j hj0 hjK => ?_⟩
  have he := hall (j - 1) (by omega)
  have hj : j - 1 + 1 = j := by omega
  rw [hj] at he
  exact entryOk_sound he

end

end CompactCheck.Normal
