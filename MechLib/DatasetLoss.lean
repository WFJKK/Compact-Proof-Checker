import MechLib.CrossEntropy
import MechLib.Pinsker

/-!
# Loss and accuracy on a finite set of examples

A language model is judged on a finite set `D` of examples (a token in its context): its total
cross-entropy and how many it gets right.

* At most `(total loss) / t` examples have loss at least `t` (`card_filter_mul_le_sum`); with
  `t = log 2`, at most `(total loss) / log 2` examples are wrong, since an example whose label is
  not the strict argmax has loss at least `log 2` (`card_mul_log_two_le_sum_crossEntropy`).
* Logits moved by at most `e d` on example `d` move the total loss by at most `2 ∑_d e d`
  (`abs_sum_crossEntropy_sub_le`).
* A total bounded cell by cell: with each example's loss at most the bound `B c` of its cell, the
  total is at most `∑_c (examples in cell c) * B c` (`sum_le_sum_card_mul_of_cells`).
* The floor for predictors that see only a feature `φ` of the example (the previous token, say):
  whatever logits they give each value of `φ`, their total loss is at least
  `∑_g ∑_v n(g, v) * log (n(g) / n(g, v))`, the counts' conditional entropy, where `n(g)` examples
  have `φ = g` and `n(g, v)` of them the label `v` (`sum_mul_log_le_sum_crossEntropy`); a predictor
  that ignores the example has the labels' entropy as its floor. The uniform prediction has loss
  `log (number of labels)` (`crossEntropy_const`).
-/

namespace MechLib

open Finset

variable {δ ι : Type*}

/-- Markov on a finite set: at most `(∑_d L d) / t` of the examples have `L d ≥ t`, for `L ≥ 0`. -/
theorem card_filter_mul_le_sum (D : Finset δ) (L : δ → ℝ) (hL : ∀ d ∈ D, 0 ≤ L d) (t : ℝ) :
    ((D.filter fun d => t ≤ L d).card : ℝ) * t ≤ ∑ d ∈ D, L d := by
  calc ((D.filter fun d => t ≤ L d).card : ℝ) * t = ∑ d ∈ D.filter fun d => t ≤ L d, t := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ D.filter fun d => t ≤ L d, L d := sum_le_sum fun d hd => (mem_filter.1 hd).2
    _ ≤ ∑ d ∈ D, L d := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun d hd _ => hL d hd

/-- At most `(total loss) / log 2` examples are wrong: if every example in `wrong` has a label `y d`
that is not the strict argmax of its logits (another logit at least as large), then
`(number wrong) * log 2 ≤ total loss`. -/
theorem card_mul_log_two_le_sum_crossEntropy (D : Finset δ) (s : Finset ι) (z : δ → ι → ℝ)
    (y : δ → ι) (hy : ∀ d ∈ D, y d ∈ s) (wrong : δ → Prop) [DecidablePred wrong]
    (hw : ∀ d ∈ D, wrong d → ∃ j ∈ s, j ≠ y d ∧ z d (y d) ≤ z d j) :
    ((D.filter wrong).card : ℝ) * Real.log 2 ≤ ∑ d ∈ D, crossEntropy s (z d) (y d) := by
  refine le_trans ?_ (card_filter_mul_le_sum D _ (fun d hd => crossEntropy_nonneg (hy d hd))
    (Real.log 2))
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
  refine Nat.cast_le.2 (card_le_card fun d hd => ?_)
  obtain ⟨hdD, hwd⟩ := mem_filter.1 hd
  obtain ⟨j, hj, hjy, hle⟩ := hw d hdD hwd
  exact mem_filter.2 ⟨hdD, log_two_le_crossEntropy_of_le (hy d hdD) hj hjy hle⟩

/-- Logits moved by at most `e d` on each example `d` move the total loss by at most
`2 ∑_d e d`. -/
theorem abs_sum_crossEntropy_sub_le (D : Finset δ) (s : Finset ι) (z z' : δ → ι → ℝ)
    (y : δ → ι) (hy : ∀ d ∈ D, y d ∈ s) (e : δ → ℝ)
    (hz : ∀ d ∈ D, ∀ j ∈ s, |z' d j - z d j| ≤ e d) :
    |∑ d ∈ D, crossEntropy s (z' d) (y d) - ∑ d ∈ D, crossEntropy s (z d) (y d)| ≤
      2 * ∑ d ∈ D, e d := by
  rw [← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun d hd => abs_crossEntropy_sub_le (hy d hd) (hz d hd))

/-- A total bounded cell by cell: if every example lies in a cell of `C` and its value is at most
its cell's bound, the total is at most `∑_c (examples in cell c) * B c`. -/
theorem sum_le_sum_card_mul_of_cells {γ : Type*} [DecidableEq γ] (D : Finset δ) (C : Finset γ)
    (cell : δ → γ) (hC : ∀ d ∈ D, cell d ∈ C) (L : δ → ℝ) (B : γ → ℝ)
    (hB : ∀ d ∈ D, L d ≤ B (cell d)) :
    ∑ d ∈ D, L d ≤ ∑ c ∈ C, ((D.filter fun d => cell d = c).card : ℝ) * B c := by
  calc ∑ d ∈ D, L d ≤ ∑ d ∈ D, B (cell d) := sum_le_sum hB
    _ = ∑ c ∈ C, ∑ d ∈ D.filter fun d => cell d = c, B (cell d) :=
        (sum_fiberwise_of_maps_to hC _).symm
    _ = ∑ c ∈ C, ((D.filter fun d => cell d = c).card : ℝ) * B c := by
        refine sum_congr rfl fun c _ => ?_
        rw [sum_eq_card_nsmul (b := B c) fun d hd => by rw [(mem_filter.1 hd).2], nsmul_eq_mul]

/-- The uniform prediction (all logits equal) has loss `log (number of labels)`. -/
theorem crossEntropy_const (s : Finset ι) (c : ℝ) {y : ι} (hy : y ∈ s) :
    crossEntropy s (fun _ => c) y = Real.log s.card := by
  rw [crossEntropy_eq_log_sum hy]
  simp

/-- **The floor for predictors that see only a feature.** A predictor that gives the logits `z g`
to every example with feature `φ d = g` has total loss at least
`∑_g ∑_v n(g, v) * log (n(g) / n(g, v))`, where `n(g)` examples have `φ = g` and `n(g, v)` of them
the label `v` (Gibbs' inequality, group by group). -/
theorem sum_mul_log_le_sum_crossEntropy {γ : Type*} [DecidableEq γ] [DecidableEq ι]
    (D : Finset δ) (s : Finset ι) (φ : δ → γ) (y : δ → ι) (hy : ∀ d ∈ D, y d ∈ s)
    (z : γ → ι → ℝ) :
    ∑ g ∈ D.image φ, ∑ v ∈ s, ((D.filter fun d => φ d = g ∧ y d = v).card : ℝ) *
        Real.log ((D.filter fun d => φ d = g).card /
          (D.filter fun d => φ d = g ∧ y d = v).card) ≤
      ∑ d ∈ D, crossEntropy s (z (φ d)) (y d) := by
  rw [← sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem φ hd)
    (fun d => crossEntropy s (z (φ d)) (y d))]
  refine sum_le_sum fun g hg => ?_
  obtain ⟨d₀, hd₀, hφ⟩ := mem_image.1 hg
  have hs : s.Nonempty := ⟨y d₀, hy d₀ hd₀⟩
  have hGs : ∀ d ∈ D.filter (fun d => φ d = g), y d ∈ s := fun d hd => hy d (mem_filter.1 hd).1
  -- the counts
  set n : ℝ := ((D.filter fun d => φ d = g).card : ℝ) with hn_def
  set a : ι → ℝ := fun v => ((D.filter fun d => φ d = g ∧ y d = v).card : ℝ) with ha_def
  have hn : 0 < n := by
    rw [hn_def]
    exact_mod_cast card_pos.2 ⟨d₀, mem_filter.2 ⟨hd₀, hφ⟩⟩
  have ha0 : ∀ v, 0 ≤ a v := fun v => Nat.cast_nonneg _
  have hsum : ∑ v ∈ s, a v = n := by
    rw [hn_def, card_eq_sum_card_fiberwise hGs]
    push_cast
    refine sum_congr rfl fun v _ => ?_
    rw [ha_def, filter_filter]
  -- the group's loss, label by label
  have e1 : ∑ d ∈ D.filter (fun d => φ d = g), crossEntropy s (z (φ d)) (y d) =
      ∑ v ∈ s, a v * crossEntropy s (z g) v := by
    rw [sum_congr rfl fun d hd => by rw [(mem_filter.1 hd).2], ← sum_fiberwise_of_maps_to hGs]
    refine sum_congr rfl fun v _ => ?_
    rw [filter_filter, sum_eq_card_nsmul (b := crossEntropy s (z g) v)
      fun d hd => by rw [(mem_filter.1 hd).2.2], nsmul_eq_mul]
  rw [e1]
  -- Gibbs: the gap is `n` times a divergence
  have hkl := kl_nonneg (s := s) (p := fun v => a v / n) (q := softmax s (z g))
    (fun v _ => div_nonneg (ha0 v) hn.le) (fun v _ => softmax_nonneg)
    (fun v _ h0 => absurd h0 (softmax_pos hs).ne')
    (by rw [← sum_div, hsum, div_self hn.ne']) (sum_softmax hs)
  have key : ∑ v ∈ s, a v * crossEntropy s (z g) v - ∑ v ∈ s, a v * Real.log (n / a v) =
      n * kl s (fun v => a v / n) (softmax s (z g)) := by
    rw [kl, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [crossEntropy_eq_neg_log_softmax hv]
    have hq := softmax_pos (z := z g) (i := v) hs
    rcases (ha0 v).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · rw [Real.log_div (div_pos hpos hn).ne' hq.ne', Real.log_div hn.ne' hpos.ne',
        Real.log_div hpos.ne' hn.ne']
      field_simp
      ring
  have : 0 ≤ n * kl s (fun v => a v / n) (softmax s (z g)) := mul_nonneg hn.le hkl
  linarith

end MechLib
