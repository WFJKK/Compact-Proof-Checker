import MechLib.Layers
import MechLib.ReLU
import MechLib.Boxes

/-!
# Sets of states through a stack of layers

A proof about a recurrent network often follows a set of states through the steps: a box (a range
for every unit) or a zonotope (a centre plus a sum of generators times numbers in `[-1, 1]`).

* If every layer maps its set into the next one, the stack maps the first set into the last
  (`stack_mem_of_forall`).
* A ReLU unit `relu (∑_j W j * a j + c)` on a box `l ≤ a ≤ u` lies between the ReLUs of the
  smallest and largest values of its input (`relu_affine_mem_Icc`).
* A ReLU of a number in `[l, u]` with `l < 0 < u` lies between `λ z` and `λ z + μ`, with
  `λ = u / (u - l)` and `μ = -λ l` (`mul_le_relu_le_add`), so it is `λ z + μ/2 + e μ/2` with one new
  number `e` in `[-1, 1]` (`exists_relu_eq_zonotope`): the zonotope step of a ReLU layer.
-/

namespace MechLib

open Finset

/-- If every layer maps its set into the next one, the stack maps the first set into the last. -/
theorem stack_mem_of_forall {X : Type*} {f : ℕ → X → X} {S : ℕ → Set X} {m : ℕ}
    (hf : ∀ k < m, ∀ a ∈ S k, f k a ∈ S (k + 1)) {x : X} (hx : x ∈ S 0) : stack f m x ∈ S m := by
  suffices h : ∀ j ≤ m, stack f j x ∈ S j from h m le_rfl
  intro j hj
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [stack_succ, Function.comp_apply]
    exact hf j hj _ (ih (Nat.le_of_succ_le hj))

/-- A ReLU unit on a box `l ≤ a ≤ u` lies between the ReLUs of the smallest and the largest value
of its input. -/
theorem relu_affine_mem_Icc {κ : Type*} {s : Finset κ} {W l u a : κ → ℝ} (c : ℝ)
    (hl : ∀ j ∈ s, l j ≤ a j) (hu : ∀ j ∈ s, a j ≤ u j) :
    relu (∑ j ∈ s, (max (W j) 0 * l j + min (W j) 0 * u j) + c) ≤
        relu (∑ j ∈ s, W j * a j + c) ∧
      relu (∑ j ∈ s, W j * a j + c) ≤
        relu (∑ j ∈ s, (max (W j) 0 * u j + min (W j) 0 * l j) + c) :=
  ⟨relu_le_relu (add_le_add (le_sum_mul_of_mem_box hl hu) le_rfl),
    relu_le_relu (add_le_add (sum_mul_le_of_mem_box hl hu) le_rfl)⟩

/-- The ReLU of a number in `[l, u]` with `l < 0 < u` lies between `λ z` and `λ z + μ`,
`λ = u / (u - l)`, `μ = -λ l`. -/
theorem mul_le_relu_le_add {l u z : ℝ} (hl : l ≤ z) (hu : z ≤ u) (hl0 : l < 0) (hu0 : 0 < u) :
    u / (u - l) * z ≤ relu z ∧ relu z ≤ u / (u - l) * z + -(u / (u - l) * l) := by
  have hpos : 0 < u - l := by linarith
  constructor
  · refine mul_le_relu (div_nonneg hu0.le hpos.le) ?_ z
    rw [div_le_one hpos]
    linarith
  · have h := relu_le_chord_of_nonpos_of_nonneg hl hu hl0.le hu0.le (by linarith)
    calc relu z ≤ u * (z - l) / (u - l) := h
      _ = u / (u - l) * z + -(u / (u - l) * l) := by ring

/-- **The zonotope step of a ReLU.** A number `z` in `[l, u]` with `l < 0 < u` has
`relu z = λ z + μ/2 + e μ/2` for some `e` in `[-1, 1]`, with `λ = u / (u - l)` and `μ = -λ l`. -/
theorem exists_relu_eq_zonotope {l u z : ℝ} (hl : l ≤ z) (hu : z ≤ u) (hl0 : l < 0)
    (hu0 : 0 < u) :
    ∃ e : ℝ, |e| ≤ 1 ∧
      relu z = u / (u - l) * z + -(u / (u - l) * l) / 2 + e * (-(u / (u - l) * l) / 2) := by
  have hpos : 0 < u - l := by linarith
  set lam := u / (u - l) with hlam
  set mu := -(lam * l) with hmu
  have hmu0 : 0 < mu := by
    rw [hmu, neg_pos]
    exact mul_neg_of_pos_of_neg (div_pos hu0 hpos) hl0
  obtain ⟨h1, h2⟩ := mul_le_relu_le_add hl hu hl0 hu0
  refine ⟨(2 * (relu z - lam * z) - mu) / mu, ?_, ?_⟩
  · rw [abs_le, le_div_iff₀ hmu0, div_le_iff₀ hmu0]
    constructor <;> linarith
  · field_simp
    ring

end MechLib
