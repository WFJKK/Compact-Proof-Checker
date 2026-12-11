import MechLib.Softmax
import MechLib.Pinsker
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Cross-entropy: bounds from the logits

`crossEntropy s z y = logSumExp s z - z y`, the loss of logits `z` on the classes `s` when the right
class is `y`: `-log softmax_y` (`crossEntropy_eq_neg_log_softmax`). The loss that classifiers and
language models are trained with, per input or per token.

* Forms: `log ∑ exp (z j - z y)` (`crossEntropy_eq_log_sum`) and
  `log (1 + ∑_{j ≠ y} exp (z j - z y))` (`crossEntropy_eq_log_one_add`); it is at least `0`
  (`crossEntropy_nonneg`).
* From a margin: if every other logit is at least `m` below `z y`, the loss is at most
  `log (1 + (n - 1) exp (-m))` and so at most `(n - 1) exp (-m)`, with `n` the number of classes
  (`crossEntropy_le_of_margin`, `crossEntropy_le_mul_exp_of_margin`).
* From below: at least `log (1 + exp (z j - z y))` for every other class `j`
  (`log_one_add_exp_le_crossEntropy`). A wrong answer (some `z j ≥ z y`) costs at least `log 2`
  (`log_two_le_crossEntropy_of_le`), so a loss below `log 2` means the right class has the largest
  logit (`lt_of_crossEntropy_lt_log_two`), and the probability of a wrong answer is at most the
  expected loss over `log 2` (`measure_le_lintegral_div_log_two`).
* Logits moved by at most `δ`: the log-sum-exp moves by at most `δ` (`abs_logSumExp_sub_le`), the
  loss by at most `2δ` (`abs_crossEntropy_sub_le`), and the output distributions are within `2δ` in
  Kullback-Leibler divergence (`kl_softmax_le`). So a simpler model whose logits are within `δ` of
  the network's has a loss within `2δ`, on every input.
* Larger logits with the right class on top cost less: scaling the logits by `c ≥ 1` does not raise
  the loss (`crossEntropy_mul_le`). A network without biases scales its logits with its input.
* Sequences: the losses of the tokens add up to `-log` of the product of their probabilities
  (`sum_crossEntropy_eq_neg_log_prod`), the log-likelihood a language model is scored by.
-/

namespace MechLib

open Finset
open scoped ENNReal

variable {ι : Type*} {s : Finset ι} {z z' : ι → ℝ} {y : ι}

/-- The cross-entropy of logits `z` on the classes `s` at the right class `y`. -/
noncomputable def crossEntropy (s : Finset ι) (z : ι → ℝ) (y : ι) : ℝ := logSumExp s z - z y

theorem crossEntropy_def (s : Finset ι) (z : ι → ℝ) (y : ι) :
    crossEntropy s z y = logSumExp s z - z y := rfl

theorem crossEntropy_eq_neg_log_softmax (hy : y ∈ s) :
    crossEntropy s z y = -Real.log (softmax s z y) := by
  rw [softmax_eq_exp_sub_logSumExp ⟨y, hy⟩, Real.log_exp, crossEntropy_def]
  ring

theorem crossEntropy_nonneg (hy : y ∈ s) : 0 ≤ crossEntropy s z y :=
  sub_nonneg.2 (le_logSumExp hy)

theorem crossEntropy_eq_log_sum (hy : y ∈ s) :
    crossEntropy s z y = Real.log (∑ j ∈ s, Real.exp (z j - z y)) := by
  have hpos := sum_exp_pos (z := z) ⟨y, hy⟩
  have e : ∑ j ∈ s, Real.exp (z j - z y) = (∑ j ∈ s, Real.exp (z j)) / Real.exp (z y) := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => Real.exp_sub _ _
  rw [e, Real.log_div hpos.ne' (Real.exp_pos _).ne', Real.log_exp, crossEntropy_def, logSumExp]

theorem crossEntropy_eq_log_one_add [DecidableEq ι] (hy : y ∈ s) :
    crossEntropy s z y = Real.log (1 + ∑ j ∈ s.erase y, Real.exp (z j - z y)) := by
  rw [crossEntropy_eq_log_sum hy, ← add_sum_erase s _ hy, sub_self, Real.exp_zero]

/-- From a margin `m`: the loss is at most `log (1 + (n - 1) exp (-m))`. -/
theorem crossEntropy_le_of_margin (hy : y ∈ s) {m : ℝ} (hm : ∀ j ∈ s, j ≠ y → m ≤ z y - z j) :
    crossEntropy s z y ≤ Real.log (1 + (s.card - 1) * Real.exp (-m)) := by
  classical
  rw [crossEntropy_eq_log_one_add hy]
  have hsum : ∑ j ∈ s.erase y, Real.exp (z j - z y) ≤ (s.card - 1) * Real.exp (-m) := by
    have := Finset.sum_le_card_nsmul (s.erase y) (fun j => Real.exp (z j - z y)) (Real.exp (-m))
      fun j hj => Real.exp_le_exp.2 (by
        have := hm j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
        linarith)
    rw [nsmul_eq_mul, card_erase_of_mem hy] at this
    have h1 : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.2 ⟨y, hy⟩
    rwa [Nat.cast_sub (by exact_mod_cast h1), Nat.cast_one] at this
  have hpos : 0 < 1 + ∑ j ∈ s.erase y, Real.exp (z j - z y) :=
    add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ => (Real.exp_pos _).le)
  exact Real.log_le_log hpos (by linarith)

/-- From a margin `m`: the loss is at most `(n - 1) exp (-m)`. -/
theorem crossEntropy_le_mul_exp_of_margin (hy : y ∈ s) {m : ℝ}
    (hm : ∀ j ∈ s, j ≠ y → m ≤ z y - z j) :
    crossEntropy s z y ≤ (s.card - 1) * Real.exp (-m) := by
  refine (crossEntropy_le_of_margin hy hm).trans ?_
  have h1 : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.2 ⟨y, hy⟩
  have h0 : 0 ≤ (s.card - 1 : ℝ) * Real.exp (-m) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + (s.card - 1 : ℝ) * Real.exp (-m) by linarith)
  linarith

/-- From below: the loss is at least `log (1 + exp (z j - z y))` for every other class `j`. -/
theorem log_one_add_exp_le_crossEntropy (hy : y ∈ s) {j : ι} (hj : j ∈ s) (hjy : j ≠ y) :
    Real.log (1 + Real.exp (z j - z y)) ≤ crossEntropy s z y := by
  classical
  rw [crossEntropy_eq_log_one_add hy]
  refine Real.log_le_log (by positivity) ?_
  have := single_le_sum (f := fun k => Real.exp (z k - z y)) (fun k _ => (Real.exp_pos _).le)
    (Finset.mem_erase.2 ⟨hjy, hj⟩)
  linarith

/-- A wrong answer costs at least `log 2`: if another class has a logit at least `z y`. -/
theorem log_two_le_crossEntropy_of_le (hy : y ∈ s) {j : ι} (hj : j ∈ s) (hjy : j ≠ y)
    (h : z y ≤ z j) : Real.log 2 ≤ crossEntropy s z y := by
  refine le_trans ?_ (log_one_add_exp_le_crossEntropy hy hj hjy)
  refine Real.log_le_log (by norm_num) ?_
  have : (1 : ℝ) ≤ Real.exp (z j - z y) := Real.one_le_exp (by linarith)
  linarith

/-- A loss below `log 2` means the right class has the largest logit, strictly. -/
theorem lt_of_crossEntropy_lt_log_two (hy : y ∈ s) (h : crossEntropy s z y < Real.log 2) :
    ∀ j ∈ s, j ≠ y → z j < z y := by
  intro j hj hjy
  by_contra hle
  push Not at hle
  exact absurd (log_two_le_crossEntropy_of_le hy hj hjy hle) (not_le.2 h)

/-- The probability of a wrong answer is at most the expected loss over `log 2`: if the loss `L` is
at least `log 2` on the set `W` of wrong answers, then `μ W ≤ ∫ L dμ / log 2` (Markov). -/
theorem measure_le_lintegral_div_log_two {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) {L : α → ℝ≥0∞} (hL : AEMeasurable L μ) {W : Set α}
    (hW : ∀ x ∈ W, ENNReal.ofReal (Real.log 2) ≤ L x) :
    μ W ≤ (∫⁻ x, L x ∂μ) / ENNReal.ofReal (Real.log 2) := by
  have hc : ENNReal.ofReal (Real.log 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.log_pos (by norm_num)
  have hmark := MeasureTheory.mul_meas_ge_le_lintegral₀ hL (ENNReal.ofReal (Real.log 2))
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact le_trans (mul_le_mul' le_rfl (MeasureTheory.measure_mono fun x hx => hW x hx)) hmark

/-- Logits moved by at most `δ` move the log-sum-exp by at most `δ`. -/
theorem abs_logSumExp_sub_le (hs : s.Nonempty) {δ : ℝ} (hz : ∀ j ∈ s, |z' j - z j| ≤ δ) :
    |logSumExp s z' - logSumExp s z| ≤ δ := by
  have hpos := sum_exp_pos (z := z) hs
  have hpos' := sum_exp_pos (z := z') hs
  have up : ∀ {a b : ι → ℝ}, (∀ j ∈ s, a j ≤ b j + δ) →
      logSumExp s a ≤ logSumExp s b + δ := by
    intro a b h
    have hb := sum_exp_pos (z := b) hs
    have ha := sum_exp_pos (z := a) hs
    have hle : ∑ j ∈ s, Real.exp (a j) ≤ Real.exp δ * ∑ j ∈ s, Real.exp (b j) := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [h j hj])
    have := Real.log_le_log ha hle
    rw [Real.log_mul (Real.exp_pos δ).ne' hb.ne', Real.log_exp] at this
    unfold logSumExp
    linarith
  rw [abs_le]
  constructor
  · have := up (a := z) (b := z') fun j hj => by linarith [(abs_le.1 (hz j hj)).1]
    linarith
  · have := up (a := z') (b := z) fun j hj => by linarith [(abs_le.1 (hz j hj)).2]
    linarith

/-- Logits moved by at most `δ` move the loss by at most `2δ`. -/
theorem abs_crossEntropy_sub_le (hy : y ∈ s) {δ : ℝ} (hz : ∀ j ∈ s, |z' j - z j| ≤ δ) :
    |crossEntropy s z' y - crossEntropy s z y| ≤ 2 * δ := by
  have h1 := abs_logSumExp_sub_le ⟨y, hy⟩ hz
  have h2 := hz y hy
  rw [crossEntropy_def, crossEntropy_def]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Logits moved by at most `δ` move the output distribution by at most `2δ` in
Kullback-Leibler divergence: `KL(softmax z ‖ softmax z') ≤ 2δ`. -/
theorem kl_softmax_le (hs : s.Nonempty) {δ : ℝ} (hz : ∀ j ∈ s, |z' j - z j| ≤ δ) :
    kl s (softmax s z) (softmax s z') ≤ 2 * δ := by
  have hL := abs_logSumExp_sub_le hs hz
  have each : ∀ i ∈ s, Real.log (softmax s z i / softmax s z' i) ≤ 2 * δ := by
    intro i hi
    rw [softmax_eq_exp_sub_logSumExp hs, softmax_eq_exp_sub_logSumExp hs, ← Real.exp_sub,
      Real.log_exp]
    have := hz i hi
    rw [abs_le] at this hL
    linarith [this.1, hL.2]
  unfold kl
  calc ∑ i ∈ s, softmax s z i * Real.log (softmax s z i / softmax s z' i)
      ≤ ∑ i ∈ s, softmax s z i * (2 * δ) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (each i hi) softmax_nonneg
    _ = 2 * δ := by rw [← sum_mul, sum_softmax hs, one_mul]

/-- With the right class on top, scaling the logits by `c ≥ 1` does not raise the loss. -/
theorem crossEntropy_mul_le (hy : y ∈ s) (h : ∀ j ∈ s, z j ≤ z y) {c : ℝ} (hc : 1 ≤ c) :
    crossEntropy s (fun j => c * z j) y ≤ crossEntropy s z y := by
  rw [crossEntropy_eq_log_sum hy, crossEntropy_eq_log_sum hy]
  refine Real.log_le_log (sum_pos (fun j _ => Real.exp_pos _) ⟨y, hy⟩)
    (sum_le_sum fun j hj => Real.exp_le_exp.2 ?_)
  have hjy : z j - z y ≤ 0 := by linarith [h j hj]
  nlinarith

/-- Sequences: the losses of the tokens `t ∈ T` add up to `-log` of the product of the
probabilities the model gives the right tokens. -/
theorem sum_crossEntropy_eq_neg_log_prod {τ : Type*} (T : Finset τ) (zs : τ → ι → ℝ)
    (ys : τ → ι) (hy : ∀ t ∈ T, ys t ∈ s) :
    ∑ t ∈ T, crossEntropy s (zs t) (ys t) = -Real.log (∏ t ∈ T, softmax s (zs t) (ys t)) := by
  rw [Real.log_prod (fun t ht => (softmax_pos ⟨ys t, hy t ht⟩).ne'), ← sum_neg_distrib]
  exact sum_congr rfl fun t ht => crossEntropy_eq_neg_log_softmax (hy t ht)

end MechLib
