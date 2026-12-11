import MechLib.Norms

/-!
# Convolutions

A one-dimensional convolution with a filter `w` on a finite set `s` of offsets, on a signal
`x : ℤ → ℝ`: `conv1 s w x i = ∑ j ∈ s, w j * x (i - j)`.

* Shifting the input shifts the output by the same amount (`conv1_shift`); the map is linear
  (`conv1_add`, `conv1_smul`).
* Sizes: an output is at most the filter's absolute sum times the largest input
  (`abs_conv1_le`), and on any finite window the outputs' squares sum to at most the filter's
  absolute sum squared times the input's energy, for an input that is zero outside a finite set
  (`sum_sq_conv1_le`, Young's inequality).
-/

namespace MechLib

open Finset

variable {s : Finset ℤ} {w x y : ℤ → ℝ}

/-- A one-dimensional convolution with a filter `w` on the offsets `s`:
    `conv1 s w x i = ∑ j ∈ s, w j * x (i - j)`. -/
def conv1 (s : Finset ℤ) (w x : ℤ → ℝ) (i : ℤ) : ℝ := ∑ j ∈ s, w j * x (i - j)

/-- Shifting the input shifts the output by the same amount. -/
theorem conv1_shift (c i : ℤ) : conv1 s w (fun t => x (t - c)) i = conv1 s w x (i - c) := by
  simp only [conv1]
  refine sum_congr rfl fun j _ => ?_
  congr 2
  ring

theorem conv1_add (i : ℤ) : conv1 s w (fun t => x t + y t) i = conv1 s w x i + conv1 s w y i := by
  simp only [conv1, mul_add, sum_add_distrib]

theorem conv1_smul (a : ℝ) (i : ℤ) : conv1 s w (fun t => a * x t) i = a * conv1 s w x i := by
  simp only [conv1, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- An output is at most the filter's absolute sum times the largest input. -/
theorem abs_conv1_le {M : ℝ} (hx : ∀ t, |x t| ≤ M) (i : ℤ) :
    |conv1 s w x i| ≤ (∑ j ∈ s, |w j|) * M := by
  simp only [conv1, sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx _) (abs_nonneg _)

/-- Young's inequality on a window: for an input that is zero outside `T`, the outputs on any
    finite window `I` have `∑ (conv1 x i)² ≤ (∑ |w j|)² ∑_{t ∈ T} x t²`. -/
theorem sum_sq_conv1_le (I T : Finset ℤ) (hx : ∀ t ∉ T, x t = 0) :
    ∑ i ∈ I, conv1 s w x i ^ 2 ≤ (∑ j ∈ s, |w j|) ^ 2 * ∑ t ∈ T, x t ^ 2 := by
  set W := ∑ j ∈ s, |w j| with hW
  have hW0 : 0 ≤ W := sum_nonneg fun j _ => abs_nonneg _
  -- weighted Cauchy–Schwarz for each output
  have hcs : ∀ i, conv1 s w x i ^ 2 ≤ W * ∑ j ∈ s, |w j| * x (i - j) ^ 2 := by
    intro i
    have h1 : |conv1 s w x i| ≤ ∑ j ∈ s, |w j| * |x (i - j)| := by
      simp only [conv1]
      refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq (sum_congr rfl fun j _ => abs_mul _ _))
    have h2 : (∑ j ∈ s, |w j| * |x (i - j)|) ^ 2 ≤ W * ∑ j ∈ s, |w j| * |x (i - j)| ^ 2 :=
      sq_sum_mul_le_sum_mul_sum_mul_sq s (w := fun j => |w j|) (fun j => |x (i - j)|)
        (fun j _ => abs_nonneg _)
    calc conv1 s w x i ^ 2 = |conv1 s w x i| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j ∈ s, |w j| * |x (i - j)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ W * ∑ j ∈ s, |w j| * |x (i - j)| ^ 2 := h2
      _ = W * ∑ j ∈ s, |w j| * x (i - j) ^ 2 := by simp only [sq_abs]
  -- each shifted window holds at most the energy of `x`
  have hshift : ∀ j, ∑ i ∈ I, x (i - j) ^ 2 ≤ ∑ t ∈ T, x t ^ 2 := by
    intro j
    rw [← sum_image (f := fun t => x t ^ 2) (s := I) (g := fun i => i - j)
      (fun a _ b _ h => by simpa using h)]
    calc ∑ t ∈ I.image (fun i => i - j), x t ^ 2
        = ∑ t ∈ (I.image (fun i => i - j)).filter (· ∈ T), x t ^ 2 := by
          rw [sum_filter]
          refine sum_congr rfl fun t _ => ?_
          split_ifs with ht
          · rfl
          · rw [hx t ht]; ring
      _ ≤ ∑ t ∈ T, x t ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (fun t ht => (mem_filter.mp ht).2)
            fun t _ _ => sq_nonneg _
  calc ∑ i ∈ I, conv1 s w x i ^ 2 ≤ ∑ i ∈ I, W * ∑ j ∈ s, |w j| * x (i - j) ^ 2 :=
        sum_le_sum fun i _ => hcs i
    _ = W * ∑ j ∈ s, |w j| * ∑ i ∈ I, x (i - j) ^ 2 := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
    _ ≤ W * ∑ j ∈ s, |w j| * ∑ t ∈ T, x t ^ 2 := by
        gcongr with j hj
        exact hshift j
    _ = W ^ 2 * ∑ t ∈ T, x t ^ 2 := by rw [← sum_mul, ← hW]; ring

end MechLib
