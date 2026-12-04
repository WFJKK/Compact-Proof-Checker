import MechLib.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Segment

/-!
# Convex functions on ranges and boxes

A convex function is largest at the edge of its domain, so to bound it from above over a range or
a box it is enough to look at the ends or the corners.

* On a range: `le_max_of_convexOn_Icc` (a convex function on `[l, u]` is at most the larger of
  its two end values) and `min_le_of_concaveOn_Icc`.
* On a box `l i ≤ x i ≤ u i`: the box is the convex hull of its corners (`box_eq_convexHull`), so
  a convex function is at most its value at some corner (`exists_corner_ge_of_convexOn`), and at
  most any number that bounds it at every corner (`le_of_convexOn_of_corners`); a concave function
  is at least its value at some corner (`exists_corner_le_of_concaveOn`).
* A corner is a point `y` with `y i = l i` or `y i = u i` for every `i`; a box in `n` coordinates
  has `2 ^ n` of them.

For sums and maxima of convex functions, weighted means (Jensen: `ConvexOn.map_sum_le`) and the
general statement about convex hulls (`ConvexOn.exists_ge_of_mem_convexHull`), see Mathlib's
`Mathlib/Analysis/Convex/Function.lean` and `Mathlib/Analysis/Convex/Jensen.lean`.
-/

namespace MechLib

open Set

/-- A convex function on a range is at most the larger of its values at the two ends. -/
theorem le_max_of_convexOn_Icc {f : ℝ → ℝ} {l u x : ℝ} (hf : ConvexOn ℝ (Icc l u) f)
    (hx : x ∈ Icc l u) : f x ≤ max (f l) (f u) :=
  hf.le_max_of_mem_Icc (left_mem_Icc.2 (hx.1.trans hx.2)) (right_mem_Icc.2 (hx.1.trans hx.2)) hx

/-- A concave function on a range is at least the smaller of its values at the two ends. -/
theorem min_le_of_concaveOn_Icc {f : ℝ → ℝ} {l u x : ℝ} (hf : ConcaveOn ℝ (Icc l u) f)
    (hx : x ∈ Icc l u) : min (f l) (f u) ≤ f x :=
  hf.min_le_of_mem_Icc (left_mem_Icc.2 (hx.1.trans hx.2)) (right_mem_Icc.2 (hx.1.trans hx.2)) hx

variable {ι : Type*} [Finite ι]

/-- A box is the convex hull of its corners. -/
theorem box_eq_convexHull {l u : ι → ℝ} (h : ∀ i, l i ≤ u i) :
    (univ.pi fun i => Icc (l i) (u i)) =
      convexHull ℝ (univ.pi fun i => ({l i, u i} : Set ℝ)) := by
  rw [convexHull_pi]
  congr 1
  funext i
  rw [convexHull_pair, segment_eq_Icc (h i)]

/-- A convex function on a box is at most its value at some corner of the box. -/
theorem exists_corner_ge_of_convexOn {f : (ι → ℝ) → ℝ} {l u x : ι → ℝ}
    (hf : ConvexOn ℝ (univ.pi fun i => Icc (l i) (u i)) f) (hx : ∀ i, l i ≤ x i ∧ x i ≤ u i) :
    ∃ y : ι → ℝ, (∀ i, y i = l i ∨ y i = u i) ∧ f x ≤ f y := by
  have hlu : ∀ i, l i ≤ u i := fun i => (hx i).1.trans (hx i).2
  have hxbox : x ∈ univ.pi fun i => Icc (l i) (u i) := fun i _ => hx i
  rw [box_eq_convexHull hlu] at hxbox
  have hsub : (univ.pi fun i => ({l i, u i} : Set ℝ)) ⊆ univ.pi fun i => Icc (l i) (u i) := by
    intro y hy i hi
    rcases hy i hi with h | h
    · rw [h]; exact left_mem_Icc.2 (hlu i)
    · rw [mem_singleton_iff.1 h]; exact right_mem_Icc.2 (hlu i)
  obtain ⟨y, hy, hle⟩ := hf.exists_ge_of_mem_convexHull hsub hxbox
  refine ⟨y, fun i => ?_, hle⟩
  rcases hy i (mem_univ i) with h | h
  · exact Or.inl h
  · exact Or.inr (mem_singleton_iff.1 h)

/-- A convex function on a box is at most any number that bounds it at every corner. -/
theorem le_of_convexOn_of_corners {f : (ι → ℝ) → ℝ} {l u x : ι → ℝ} {M : ℝ}
    (hf : ConvexOn ℝ (univ.pi fun i => Icc (l i) (u i)) f) (hx : ∀ i, l i ≤ x i ∧ x i ≤ u i)
    (hM : ∀ y : ι → ℝ, (∀ i, y i = l i ∨ y i = u i) → f y ≤ M) : f x ≤ M := by
  obtain ⟨y, hy, hle⟩ := exists_corner_ge_of_convexOn hf hx
  exact hle.trans (hM y hy)

/-- A concave function on a box is at least its value at some corner of the box. -/
theorem exists_corner_le_of_concaveOn {f : (ι → ℝ) → ℝ} {l u x : ι → ℝ}
    (hf : ConcaveOn ℝ (univ.pi fun i => Icc (l i) (u i)) f) (hx : ∀ i, l i ≤ x i ∧ x i ≤ u i) :
    ∃ y : ι → ℝ, (∀ i, y i = l i ∨ y i = u i) ∧ f y ≤ f x := by
  have hlu : ∀ i, l i ≤ u i := fun i => (hx i).1.trans (hx i).2
  have hxbox : x ∈ univ.pi fun i => Icc (l i) (u i) := fun i _ => hx i
  rw [box_eq_convexHull hlu] at hxbox
  have hsub : (univ.pi fun i => ({l i, u i} : Set ℝ)) ⊆ univ.pi fun i => Icc (l i) (u i) := by
    intro y hy i hi
    rcases hy i hi with h | h
    · rw [h]; exact left_mem_Icc.2 (hlu i)
    · rw [mem_singleton_iff.1 h]; exact right_mem_Icc.2 (hlu i)
  obtain ⟨y, hy, hle⟩ := hf.exists_le_of_mem_convexHull hsub hxbox
  refine ⟨y, fun i => ?_, hle⟩
  rcases hy i (mem_univ i) with h | h
  · exact Or.inl h
  · exact Or.inr (mem_singleton_iff.1 h)

end MechLib
