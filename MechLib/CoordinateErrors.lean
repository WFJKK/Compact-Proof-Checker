import MechLib.Layers
import MechLib.ReLU
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Errors through a stack of layers, coordinate by coordinate

`MechLib.Layers` carries one number through a stack: a distance. A proof about a small network
usually keeps one error per coordinate instead (per hidden unit, per entry of the residual stream),
which is much tighter: a layer whose `i`-th output moves by at most `∑_j M i j * |a j - b j|` when
its input moves from `a` to `b` passes the errors on through the matrix `M` (for a ReLU layer,
`M i j = |W i j|`).

* `errorVec M ε (k + 1) i = ∑_j M k i j * errorVec M ε k j + ε k i`, from `0`: the error of
  coordinate `i` after `k + 1` layers when stand-in `k` is within `ε k i` of layer `k`
  (`abs_stack_sub_le`). The bounds need to hold only along the two runs, and only for the layers
  used (`abs_stack_sub_le_of_along`).
* A ReLU layer `a ↦ relu (∑_j W i j * a j + c i)` has `M = |W|` (`abs_relu_affine_sub_le`); a
  recurrent step that also reads an input adds what the input's change moves
  (`abs_relu_step_sub_le`).
* A recurrent ReLU network run on two input sequences from the same start: its states differ in
  coordinate `i` by at most `errorVec |W| (fun k i => ∑_p |U i p| * |x' k p - x k p|) m i`
  (`abs_rnn_sub_le`; one input number per step: `abs_rnn_scalar_sub_le`).
* A read-out `∑_i v i * a i` moves by at most `∑_i |v i| * e i` (`abs_readout_sub_le`).
* With row sums of `M k` at most `L k` and `ε k i ≤ η k`, every coordinate's bound is at most the
  distance bound of `MechLib.Layers` (`errorVec_le_errorStack`).
-/

namespace MechLib

open Finset

variable {ι : Type*} [Fintype ι]

/-- The error bound of each coordinate after `k` layers: `0` before any layer, and
`∑_j M k i j * e j + ε k i` after layer `k`. -/
def errorVec (M : ℕ → ι → ι → ℝ) (ε : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun i => ∑ j, M k i j * errorVec M ε k j + ε k i

@[simp] theorem errorVec_zero (M : ℕ → ι → ι → ℝ) (ε : ℕ → ι → ℝ) (i : ι) :
    errorVec M ε 0 i = 0 := rfl

theorem errorVec_succ (M : ℕ → ι → ι → ℝ) (ε : ℕ → ι → ℝ) (k : ℕ) (i : ι) :
    errorVec M ε (k + 1) i = ∑ j, M k i j * errorVec M ε k j + ε k i := rfl

theorem errorVec_nonneg {M : ℕ → ι → ι → ℝ} {ε : ℕ → ι → ℝ} (hM : ∀ k i j, 0 ≤ M k i j)
    (hε : ∀ k i, 0 ≤ ε k i) (m : ℕ) (i : ι) : 0 ≤ errorVec M ε m i := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [errorVec_succ]
    exact add_nonneg (sum_nonneg fun j _ => mul_nonneg (hM m i j) (ih j)) (hε m i)

/-- Larger errors per layer give larger bounds. -/
theorem errorVec_mono {M : ℕ → ι → ι → ℝ} {ε ε' : ℕ → ι → ℝ} (hM : ∀ k i j, 0 ≤ M k i j)
    (h : ∀ k i, ε k i ≤ ε' k i) (m : ℕ) (i : ι) : errorVec M ε m i ≤ errorVec M ε' m i := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [errorVec_succ, errorVec_succ]
    exact add_le_add (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hM m i j)) (h m i)

/-- Errors through a stack, coordinate by coordinate, needing the bounds only along the two runs
and only for the first `m` layers: if layer `k` moves coordinate `i` by at most
`∑_j M k i j * |a j - b j|` between the network's state `a` and the stand-ins' state `b`, and
stand-in `k` is within `ε k i` of layer `k` at the stand-ins' state, then after `m` layers the two
runs differ in coordinate `i` by at most `errorVec M ε m i`. -/
theorem abs_stack_sub_le_of_along {f g : ℕ → (ι → ℝ) → ι → ℝ} {M : ℕ → ι → ι → ℝ}
    {ε : ℕ → ι → ℝ} {m : ℕ} (x : ι → ℝ) (hM : ∀ k < m, ∀ i j, 0 ≤ M k i j)
    (hf : ∀ k < m, ∀ i, |f k (stack f k x) i - f k (stack g k x) i| ≤
      ∑ j, M k i j * |stack f k x j - stack g k x j|)
    (hg : ∀ k < m, ∀ i, |f k (stack g k x) i - g k (stack g k x) i| ≤ ε k i) (i : ι) :
    |stack f m x i - stack g m x i| ≤ errorVec M ε m i := by
  suffices h : ∀ n ≤ m, ∀ i, |stack f n x i - stack g n x i| ≤ errorVec M ε n i from
    h m le_rfl i
  intro n hn
  induction n with
  | zero => intro i; simp
  | succ n ih =>
    have hnm : n < m := hn
    have ih' := ih hnm.le
    intro i
    rw [stack_succ, stack_succ, errorVec_succ, Function.comp_apply, Function.comp_apply]
    calc |f n (stack f n x) i - g n (stack g n x) i|
        ≤ |f n (stack f n x) i - f n (stack g n x) i| +
            |f n (stack g n x) i - g n (stack g n x) i| := abs_sub_le _ _ _
      _ ≤ ∑ j, M n i j * |stack f n x j - stack g n x j| + ε n i :=
          add_le_add (hf n hnm i) (hg n hnm i)
      _ ≤ ∑ j, M n i j * errorVec M ε n j + ε n i :=
          add_le_add (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih' j) (hM n hnm i j))
            le_rfl

/-- Errors through a stack, coordinate by coordinate: if every layer `f k` moves coordinate `i` by
at most `∑_j M k i j * |a j - b j|` (with `M ≥ 0`) and every stand-in `g k` is within `ε k i` of
`f k` in coordinate `i`, then the stack of stand-ins is within `errorVec M ε m i` of the network in
coordinate `i`, at every input. -/
theorem abs_stack_sub_le {f g : ℕ → (ι → ℝ) → ι → ℝ} {M : ℕ → ι → ι → ℝ} {ε : ℕ → ι → ℝ}
    (hM : ∀ k i j, 0 ≤ M k i j)
    (hf : ∀ k a b i, |f k a i - f k b i| ≤ ∑ j, M k i j * |a j - b j|)
    (hg : ∀ k a i, |f k a i - g k a i| ≤ ε k i) (m : ℕ) (x : ι → ℝ) (i : ι) :
    |stack f m x i - stack g m x i| ≤ errorVec M ε m i :=
  abs_stack_sub_le_of_along x (fun k _ => hM k) (fun k _ i => hf k _ _ i)
    (fun k _ i => hg k _ i) i

/-- A weighted sum moves by at most the weights' sizes times the moves. -/
theorem abs_sum_mul_sub_sum_mul_le {κ : Type*} [Fintype κ] (w a b : κ → ℝ) :
    |∑ j, w j * a j - ∑ j, w j * b j| ≤ ∑ j, |w j| * |a j - b j| := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
  rw [← mul_sub, abs_mul]

omit [Fintype ι] in
/-- A ReLU layer `a ↦ relu (∑_j W i j * a j + c i)` moves coordinate `i` by at most
`∑_j |W i j| * |a j - b j|`. -/
theorem abs_relu_affine_sub_le {κ : Type*} [Fintype κ] (W : ι → κ → ℝ) (c : ι → ℝ)
    (a b : κ → ℝ) (i : ι) :
    |relu (∑ j, W i j * a j + c i) - relu (∑ j, W i j * b j + c i)| ≤
      ∑ j, |W i j| * |a j - b j| := by
  refine (abs_relu_sub_relu_le _ _).trans ?_
  rw [add_sub_add_right_eq_sub]
  exact abs_sum_mul_sub_sum_mul_le _ _ _

/-- A recurrent step `a ↦ relu (∑_j W i j * a j + ∑_p U i p * t p + c i)`, its state moved from
`b` to `a` and its input from `t'` to `t`: coordinate `i` moves by at most
`∑_j |W i j| * |a j - b j| + ∑_p |U i p| * |t p - t' p|`. -/
theorem abs_relu_step_sub_le {κ : Type*} [Fintype κ] (W : ι → ι → ℝ) (U : ι → κ → ℝ)
    (c : ι → ℝ) (a b : ι → ℝ) (t t' : κ → ℝ) (i : ι) :
    |relu (∑ j, W i j * a j + ∑ p, U i p * t p + c i) -
        relu (∑ j, W i j * b j + ∑ p, U i p * t' p + c i)| ≤
      ∑ j, |W i j| * |a j - b j| + ∑ p, |U i p| * |t p - t' p| := by
  refine (abs_relu_sub_relu_le _ _).trans ?_
  have e : ∑ j, W i j * a j + ∑ p, U i p * t p + c i -
      (∑ j, W i j * b j + ∑ p, U i p * t' p + c i) =
      (∑ j, W i j * a j - ∑ j, W i j * b j) + (∑ p, U i p * t p - ∑ p, U i p * t' p) := by
    ring
  rw [e]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_sum_mul_sub_sum_mul_le _ _ _) (abs_sum_mul_sub_sum_mul_le _ _ _))

/-- A recurrent ReLU network `h ↦ relu (W h + U t + c)`, run from the same start `h₀` on the
inputs `x 0, …, x (m - 1)` and on `x' 0, …, x' (m - 1)`: after `m` steps its states differ in
coordinate `i` by at most `errorVec |W| (fun k i => ∑_p |U i p| * |x k p - x' k p|) m i`. -/
theorem abs_rnn_sub_le {κ : Type*} [Fintype κ] (W : ι → ι → ℝ) (U : ι → κ → ℝ) (c : ι → ℝ)
    (x x' : ℕ → κ → ℝ) (h₀ : ι → ℝ) (m : ℕ) (i : ι) :
    |stack (fun k a i => relu (∑ j, W i j * a j + ∑ p, U i p * x k p + c i)) m h₀ i -
        stack (fun k a i => relu (∑ j, W i j * a j + ∑ p, U i p * x' k p + c i)) m h₀ i| ≤
      errorVec (fun _ i j => |W i j|) (fun k i => ∑ p, |U i p| * |x k p - x' k p|) m i := by
  refine abs_stack_sub_le (fun _ _ _ => abs_nonneg _) (fun k a b i => ?_) (fun k a i => ?_) m h₀ i
  · have := abs_relu_affine_sub_le W (fun i => ∑ p, U i p * x k p + c i) a b i
    simpa only [add_assoc] using this
  · have := abs_relu_step_sub_le W U c a a (x k) (x' k) i
    simpa using this

/-- `abs_rnn_sub_le` for networks that read one number per step: `h ↦ relu (W h + u t + c)`. -/
theorem abs_rnn_scalar_sub_le (W : ι → ι → ℝ) (u c : ι → ℝ) (x x' : ℕ → ℝ) (h₀ : ι → ℝ)
    (m : ℕ) (i : ι) :
    |stack (fun k a i => relu (∑ j, W i j * a j + u i * x k + c i)) m h₀ i -
        stack (fun k a i => relu (∑ j, W i j * a j + u i * x' k + c i)) m h₀ i| ≤
      errorVec (fun _ i j => |W i j|) (fun k i => |u i| * |x k - x' k|) m i := by
  have := abs_rnn_sub_le W (fun i (_ : Unit) => u i) c (fun k _ => x k) (fun k _ => x' k) h₀ m i
  simpa using this

/-- A read-out `∑_i v i * a i` moves by at most `∑_i |v i| * e i` when coordinate `i` moves by at
most `e i`. -/
theorem abs_readout_sub_le (v a b e : ι → ℝ) (h : ∀ i, |a i - b i| ≤ e i) :
    |∑ i, v i * a i - ∑ i, v i * b i| ≤ ∑ i, |v i| * e i :=
  (abs_sum_mul_sub_sum_mul_le v a b).trans
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))

theorem errorStack_nonneg {L ε : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k) (hε : ∀ k, 0 ≤ ε k) (m : ℕ) :
    0 ≤ errorStack L ε m := by
  induction m with
  | zero => simp [errorStack_zero]
  | succ m ih => rw [errorStack_succ]; exact add_nonneg (mul_nonneg (hL m) ih) (hε m)

/-- With the row sums of `M k` at most `L k` and every `ε k i` at most `η k`, the bound of every
coordinate is at most the single bound of `MechLib.Layers`. -/
theorem errorVec_le_errorStack {M : ℕ → ι → ι → ℝ} {ε : ℕ → ι → ℝ} {L η : ℕ → ℝ}
    (hM : ∀ k i j, 0 ≤ M k i j) (hL : ∀ k i, ∑ j, M k i j ≤ L k) (hε : ∀ k i, ε k i ≤ η k)
    (hL0 : ∀ k, 0 ≤ L k) (hη0 : ∀ k, 0 ≤ η k) (m : ℕ) (i : ι) :
    errorVec M ε m i ≤ errorStack L η m := by
  induction m generalizing i with
  | zero => simp [errorStack_zero]
  | succ m ih =>
    rw [errorVec_succ, errorStack_succ]
    have hE := errorStack_nonneg hL0 hη0 m
    calc ∑ j, M m i j * errorVec M ε m j + ε m i
        ≤ ∑ j, M m i j * errorStack L η m + η m :=
          add_le_add (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hM m i j)) (hε m i)
      _ = (∑ j, M m i j) * errorStack L η m + η m := by rw [sum_mul]
      _ ≤ L m * errorStack L η m + η m :=
          add_le_add (mul_le_mul_of_nonneg_right (hL m i) hE) le_rfl

end MechLib
