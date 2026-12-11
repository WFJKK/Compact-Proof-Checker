import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Rotary position embeddings (RoPE)

A query or key is a list of pairs of coordinates, `x : ι → ℝ × ℝ`. RoPE at position `m` turns the
`k`-th pair by the angle `m * θ k` (`rope`; `rot` is the turn of the plane), and a score is the sum
of the dot products of the pairs (`pairDot`).

* The score depends on the two positions through their difference alone:
  `⟨RoPE_m q, RoPE_n k⟩ = ⟨RoPE_(m - n) q, k⟩` (`pairDot_rope`), so moving both positions by the
  same amount changes nothing (`pairDot_rope_add`), and at equal positions RoPE changes no score
  (`pairDot_rope_same`). In the plane: `dot2_rot_rot`.
* RoPE keeps sizes (`pairDot_rope_self`, `dot2_rot_self`), so bounds on the sizes of queries and
  keys hold after it.
-/

namespace MechLib

open Finset Real

variable {ι : Type*}

/-- A turn of the plane by the angle `α`. -/
noncomputable def rot (α : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (cos α * u.1 - sin α * u.2, sin α * u.1 + cos α * u.2)

/-- The dot product of two points of the plane. -/
def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- RoPE at position `m` with frequencies `θ`: the `k`-th pair of coordinates turned by
    `m * θ k`. -/
noncomputable def rope (θ : ι → ℝ) (m : ℝ) (x : ι → ℝ × ℝ) (k : ι) : ℝ × ℝ :=
  rot (m * θ k) (x k)

/-- The score between a query and a key: the sum of the dot products of their pairs. -/
def pairDot (s : Finset ι) (x y : ι → ℝ × ℝ) : ℝ := ∑ k ∈ s, dot2 (x k) (y k)

theorem dot2_rot_rot (α β : ℝ) (u v : ℝ × ℝ) :
    dot2 (rot α u) (rot β v) = dot2 (rot (α - β) u) v := by
  simp only [dot2, rot, cos_sub, sin_sub]
  ring

/-- A turn keeps lengths. -/
theorem dot2_rot_self (α : ℝ) (u : ℝ × ℝ) : dot2 (rot α u) (rot α u) = dot2 u u := by
  simp only [dot2, rot]
  have h := sin_sq_add_cos_sq α
  nlinarith [h]

/-- The score of RoPE depends on the two positions through their difference alone:
    `⟨RoPE_m q, RoPE_n k⟩ = ⟨RoPE_(m - n) q, k⟩`. -/
theorem pairDot_rope (s : Finset ι) (θ : ι → ℝ) (m n : ℝ) (q k : ι → ℝ × ℝ) :
    pairDot s (rope θ m q) (rope θ n k) = pairDot s (rope θ (m - n) q) k := by
  simp only [pairDot, rope]
  refine sum_congr rfl fun j _ => ?_
  rw [dot2_rot_rot, sub_mul]

/-- Moving both positions by the same amount does not change the score. -/
theorem pairDot_rope_add (s : Finset ι) (θ : ι → ℝ) (m n c : ℝ) (q k : ι → ℝ × ℝ) :
    pairDot s (rope θ (m + c) q) (rope θ (n + c) k) = pairDot s (rope θ m q) (rope θ n k) := by
  rw [pairDot_rope, pairDot_rope]
  congr 2
  ring

/-- RoPE keeps the size of a query or key. -/
theorem pairDot_rope_self (s : Finset ι) (θ : ι → ℝ) (m : ℝ) (q : ι → ℝ × ℝ) :
    pairDot s (rope θ m q) (rope θ m q) = pairDot s q q := by
  simp only [pairDot, rope]
  exact sum_congr rfl fun j _ => dot2_rot_self _ _

/-- At equal positions RoPE changes no score. -/
theorem pairDot_rope_same (s : Finset ι) (θ : ι → ℝ) (m : ℝ) (q k : ι → ℝ × ℝ) :
    pairDot s (rope θ m q) (rope θ m k) = pairDot s q k := by
  rw [pairDot_rope, sub_self]
  simp only [pairDot, rope, zero_mul, rot, cos_zero, sin_zero]
  refine sum_congr rfl fun j _ => ?_
  simp [dot2]

end MechLib
