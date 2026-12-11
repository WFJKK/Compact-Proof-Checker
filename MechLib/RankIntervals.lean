import MechLib.TopValues
import MechLib.Quadrature

/-!
# Ranks and top values with values in given intervals: brackets by products

The laws of `MechLib.TopValues` are integrals. When the value of the coordinate in question is only
known to lie in an interval `[a, b]` (a bin of a table, say), they are bracketed by products, which
for bins of equal probability are rational numbers:

* Coordinate `i` in `A ⊆ [a, b]` with exactly the coordinates of `U` above it: between
  `ν(b, ∞)^|U| ν(-∞, a]^m ν(A)` and `ν(a, ∞)^|U| ν(-∞, b]^m ν(A)`, `m = n - 1 - |U|`
  (`pi_above_ge`, `pi_above_le`); the same with rank `r` and the factor `C(n - 1, r)`
  (`pi_rankAbove_ge`, `pi_rankAbove_le`).
* Coordinates `p 0, …, p (k - 1)` in sets `I 0, …, I (k - 1)` and every other coordinate below all
  of them: between `∏ ν(I a) · ν(-∞, c)ⁿ⁻ᵏ` with `c` below every `I a` and `∏ ν(I a) · ν(-∞, d)ⁿ⁻ᵏ`
  with `d` above one `I a` (`pi_top_ge`, `pi_top_le`); a box of such coordinates has exactly the
  product (`pi_top_box_eq`).

For the second largest of `n` numbers, `U` is the position of the largest; for the median of
`2m + 1`, the rank is `m`. With `K` bins of probability `1/K` each, the brackets are multiples of
powers of `1/K`.
-/

namespace MechLib

open MeasureTheory Set Finset
open scoped ENNReal

variable {n : ℕ}

/-- Coordinate `i` in `A ⊆ [a, b]` with exactly the coordinates of `U` above it: at least
`ν(b, ∞)^|U| ν(-∞, a]^(n - 1 - |U|) ν(A)`. -/
theorem pi_above_ge (ν : Measure ℝ) [SigmaFinite ν] (i : Fin n) (U : Finset (Fin n)) (hiU : i ∉ U)
    {A : Set ℝ} (hA : MeasurableSet A) {a b : ℝ} (hab : ∀ t ∈ A, a ≤ t ∧ t ≤ b) :
    ν (Ioi b) ^ U.card * ν (Iic a) ^ (n - 1 - U.card) * ν A ≤
      Measure.pi (fun _ : Fin n => ν) {x | x i ∈ A ∧ ∀ j, j ≠ i → (x i < x j ↔ j ∈ U)} := by
  rw [pi_above_eq_lintegral ν i U hiU hA]
  refine mul_le_setLIntegral_of_le hA fun t ht => ?_
  gcongr
  · exact (hab t ht).2
  · exact (hab t ht).1

/-- Coordinate `i` in `A ⊆ [a, b]` with exactly the coordinates of `U` above it: at most
`ν(a, ∞)^|U| ν(-∞, b]^(n - 1 - |U|) ν(A)`. -/
theorem pi_above_le (ν : Measure ℝ) [SigmaFinite ν] (i : Fin n) (U : Finset (Fin n)) (hiU : i ∉ U)
    {A : Set ℝ} (hA : MeasurableSet A) {a b : ℝ} (hab : ∀ t ∈ A, a ≤ t ∧ t ≤ b) :
    Measure.pi (fun _ : Fin n => ν) {x | x i ∈ A ∧ ∀ j, j ≠ i → (x i < x j ↔ j ∈ U)} ≤
      ν (Ioi a) ^ U.card * ν (Iic b) ^ (n - 1 - U.card) * ν A := by
  rw [pi_above_eq_lintegral ν i U hiU hA]
  refine setLIntegral_le_mul_of_le hA fun t ht => ?_
  gcongr
  · exact (hab t ht).1
  · exact (hab t ht).2

/-- Coordinate `i` of rank `r` (exactly `r` coordinates above it) with value in `A ⊆ [a, b]`: at
least `C(n - 1, r) ν(b, ∞)^r ν(-∞, a]^(n - 1 - r) ν(A)`. -/
theorem pi_rankAbove_ge (ν : Measure ℝ) [SigmaFinite ν] (i : Fin n) (r : ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) {a b : ℝ} (hab : ∀ t ∈ A, a ≤ t ∧ t ≤ b) :
    (n - 1).choose r * (ν (Ioi b) ^ r * ν (Iic a) ^ (n - 1 - r) * ν A) ≤
      Measure.pi (fun _ : Fin n => ν) {x | x i ∈ A ∧ rankAbove x i = r} := by
  rw [pi_rankAbove_eq_lintegral ν i r hA]
  refine mul_le_mul' le_rfl (mul_le_setLIntegral_of_le hA fun t ht => ?_)
  gcongr
  · exact (hab t ht).2
  · exact (hab t ht).1

/-- Coordinate `i` of rank `r` with value in `A ⊆ [a, b]`: at most
`C(n - 1, r) ν(a, ∞)^r ν(-∞, b]^(n - 1 - r) ν(A)`. -/
theorem pi_rankAbove_le (ν : Measure ℝ) [SigmaFinite ν] (i : Fin n) (r : ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) {a b : ℝ} (hab : ∀ t ∈ A, a ≤ t ∧ t ≤ b) :
    Measure.pi (fun _ : Fin n => ν) {x | x i ∈ A ∧ rankAbove x i = r} ≤
      (n - 1).choose r * (ν (Ioi a) ^ r * ν (Iic b) ^ (n - 1 - r) * ν A) := by
  rw [pi_rankAbove_eq_lintegral ν i r hA]
  refine mul_le_mul' le_rfl (setLIntegral_le_mul_of_le hA fun t ht => ?_)
  gcongr
  · exact (hab t ht).1
  · exact (hab t ht).2

variable {k : ℕ}

/-- A box: coordinates `p a` in `I a`, every other coordinate in `J`. Its probability is
`∏ ν(I a) · ν(J)ⁿ⁻ᵏ`. -/
theorem pi_top_box_eq (ν : Measure ℝ) [SigmaFinite ν] (p : Fin k ↪ Fin n) (I : Fin k → Set ℝ)
    (J : Set ℝ) :
    Measure.pi (fun _ : Fin n => ν) {x | (∀ a, x (p a) ∈ I a) ∧ ∀ q, q ∉ range p → x q ∈ J} =
      (∏ a, ν (I a)) * ν J ^ (n - k) := by
  classical
  have hnot : ∀ q, q ∉ range p → ¬∃ a, p a = q := fun q hq => by simpa [Set.mem_range] using hq
  have hset : {x : Fin n → ℝ | (∀ a, x (p a) ∈ I a) ∧ ∀ q, q ∉ range p → x q ∈ J} =
      Set.pi univ (Function.extend p I fun _ => J) := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h1, h2⟩ q
      by_cases hq : q ∈ range p
      · obtain ⟨a, rfl⟩ := hq
        rw [p.injective.extend_apply]
        exact h1 a
      · rw [Function.extend_apply' _ _ _ (hnot q hq)]
        exact h2 q hq
    · intro h
      refine ⟨fun a => ?_, fun q hq => ?_⟩
      · have := h (p a)
        rwa [p.injective.extend_apply] at this
      · have := h q
        rwa [Function.extend_apply' _ _ _ (hnot q hq)] at this
  rw [hset, Measure.pi_pi,
    ← Finset.prod_filter_mul_prod_filter_not univ (fun q => q ∈ range p)]
  have hmap : (univ.filter fun q => q ∈ range p) = univ.map p := by
    ext q
    simp [Set.mem_range]
  have hcard : (univ.filter fun q => q ∉ range p).card = n - k := by
    rw [Finset.filter_not, hmap, Finset.card_sdiff_of_subset (subset_univ _), Finset.card_map,
      card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  congr 1
  · rw [hmap, Finset.prod_map]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [p.injective.extend_apply]
  · rw [Finset.prod_congr rfl fun q hq => by
      rw [Function.extend_apply' _ _ _ (hnot q (by simpa using hq))], Finset.prod_const, hcard]

/-- Coordinates `p a` in `I a` and every other coordinate below all of them: at least
`∏ ν(I a) · ν(-∞, c)ⁿ⁻ᵏ` when `c` is at most every value of every `I a`. -/
theorem pi_top_ge (ν : Measure ℝ) [SigmaFinite ν] (p : Fin k ↪ Fin n) (I : Fin k → Set ℝ)
    {c : ℝ} (hc : ∀ a, ∀ t ∈ I a, c ≤ t) :
    (∏ a, ν (I a)) * ν (Iio c) ^ (n - k) ≤
      Measure.pi (fun _ : Fin n => ν)
        {x | (∀ a, x (p a) ∈ I a) ∧ ∀ q, q ∉ range p → ∀ a, x q < x (p a)} := by
  rw [← pi_top_box_eq ν p I (Iio c)]
  exact measure_mono fun x hx =>
    ⟨hx.1, fun q hq a => lt_of_lt_of_le (hx.2 q hq) (hc a _ (hx.1 a))⟩

/-- Coordinates `p a` in `I a` and every other coordinate below all of them: at most
`∏ ν(I a) · ν(-∞, d)ⁿ⁻ᵏ` when `d` is at least every value of one `I a₀`. -/
theorem pi_top_le (ν : Measure ℝ) [SigmaFinite ν] (p : Fin k ↪ Fin n) (I : Fin k → Set ℝ)
    (a₀ : Fin k) {d : ℝ} (hd : ∀ t ∈ I a₀, t ≤ d) :
    Measure.pi (fun _ : Fin n => ν)
        {x | (∀ a, x (p a) ∈ I a) ∧ ∀ q, q ∉ range p → ∀ a, x q < x (p a)} ≤
      (∏ a, ν (I a)) * ν (Iio d) ^ (n - k) := by
  rw [← pi_top_box_eq ν p I (Iio d)]
  exact measure_mono fun x hx =>
    ⟨hx.1, fun q hq => lt_of_lt_of_le (hx.2 q hq a₀) (hd _ (hx.1 a₀))⟩

end MechLib
