import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Errors through a stack of layers

A deep network is a stack of layers, and a proof about it often replaces each layer by something
simpler (a stand-in): a linear piece, a lookup, an attention pattern held fixed. `stack f m` applies
`f 0`, then `f 1`, up to `f (m - 1)`.

* If each layer `f k` stretches distances by at most `L k`, and each stand-in `g k` is within
  `ε k` of `f k` everywhere, then the stack of stand-ins is within `errorStack L ε m` of the
  network, where `errorStack L ε (k + 1) = L k * errorStack L ε k + ε k` (`dist_stack_le`); in
  closed form `∑_k ε k ∏_{k < j < m} L j` (`errorStack_eq_sum`).
* A residual layer `a ↦ a + h a` with `h` stretching by at most `L` stretches by at most `1 + L`
  (`dist_add_self_le`).
* A recurrent network is such a stack, one layer per input: with `f k = F · (x k)` and
  `g k = F · (x' k)`, a step that stretches states by at most `L` and moves by at most
  `c |x k - x' k|` when its input moves gives `ε k = c |x k - x' k|`.

With the logits read out at the end, a logit error of `δ` moves the cross-entropy by at most `2δ`
and keeps the answer where the margin exceeds `2δ` (`MechLib.CrossEntropy`, `MechLib.Margins`): the
loss and accuracy of a language model from those of its simplified stand-in.
-/

namespace MechLib

open Finset

variable {X : Type*}

/-- `stack f m`: apply `f 0`, then `f 1`, …, then `f (m - 1)`. -/
def stack (f : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | k + 1 => f k ∘ stack f k

@[simp] theorem stack_zero (f : ℕ → X → X) : stack f 0 = id := rfl

theorem stack_succ (f : ℕ → X → X) (k : ℕ) : stack f (k + 1) = f k ∘ stack f k := rfl

/-- The error bound of a stack: `0` before any layer, and `L k * e + ε k` after layer `k`. -/
def errorStack (L ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => L k * errorStack L ε k + ε k

theorem errorStack_zero (L ε : ℕ → ℝ) : errorStack L ε 0 = 0 := rfl

theorem errorStack_succ (L ε : ℕ → ℝ) (k : ℕ) :
    errorStack L ε (k + 1) = L k * errorStack L ε k + ε k := rfl

/-- The error bound in closed form: `∑_{k < m} ε k ∏_{k < j < m} L j`. -/
theorem errorStack_eq_sum (L ε : ℕ → ℝ) (m : ℕ) :
    errorStack L ε m = ∑ k ∈ range m, ε k * ∏ j ∈ Ioo k m, L j := by
  induction m with
  | zero => simp [errorStack_zero]
  | succ m ih =>
    rw [errorStack_succ, ih, sum_range_succ, mul_sum]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      have hkm : k < m := mem_range.1 hk
      have e : Ioo k (m + 1) = insert m (Ioo k m) := by
        ext j
        simp only [mem_Ioo, mem_insert]
        omega
      rw [e, prod_insert (by simp)]
      ring
    · have : Ioo m (m + 1) = ∅ := by
        ext j
        simp only [mem_Ioo, Finset.notMem_empty, iff_false, not_and]
        omega
      rw [this, prod_empty, mul_one]

variable [PseudoMetricSpace X]

/-- Errors through a stack: if every layer `f k` stretches distances by at most `L k ≥ 0` and every
stand-in `g k` is within `ε k` of `f k` at every point, then the stack of stand-ins is within
`errorStack L ε m` of the stack of layers, at every input. -/
theorem dist_stack_le (f g : ℕ → X → X) (L ε : ℕ → ℝ) (hL0 : ∀ k, 0 ≤ L k)
    (hL : ∀ k a b, dist (f k a) (f k b) ≤ L k * dist a b) (hε : ∀ k a, dist (f k a) (g k a) ≤ ε k)
    (m : ℕ) (x : X) : dist (stack f m x) (stack g m x) ≤ errorStack L ε m := by
  induction m with
  | zero => simp [errorStack_zero]
  | succ k ih =>
    rw [stack_succ, stack_succ, errorStack_succ, Function.comp_apply, Function.comp_apply]
    calc dist (f k (stack f k x)) (g k (stack g k x))
        ≤ dist (f k (stack f k x)) (f k (stack g k x)) +
            dist (f k (stack g k x)) (g k (stack g k x)) := dist_triangle _ _ _
      _ ≤ L k * dist (stack f k x) (stack g k x) + ε k := add_le_add (hL k _ _) (hε k _)
      _ ≤ L k * errorStack L ε k + ε k := by
        gcongr
        exact hL0 k

/-- A residual layer `a ↦ a + h a`, with `h` stretching distances by at most `L`, stretches them by
at most `1 + L`. -/
theorem dist_add_self_le {E : Type*} [SeminormedAddCommGroup E] {h : E → E} {L : ℝ}
    (hh : ∀ a b, dist (h a) (h b) ≤ L * dist a b) (a b : E) :
    dist (a + h a) (b + h b) ≤ (1 + L) * dist a b := by
  calc dist (a + h a) (b + h b) ≤ dist a b + dist (h a) (h b) := dist_add_add_le _ _ _ _
    _ ≤ dist a b + L * dist a b := add_le_add le_rfl (hh a b)
    _ = (1 + L) * dist a b := by ring

end MechLib
