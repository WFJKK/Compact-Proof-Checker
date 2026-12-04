import MechLib.Basic

/-!
# A linear function over a box

For coefficients `a` and a box `l i ≤ x i ≤ u i`:

* the exact range of `∑ i, a i * x i`: it is at most `∑ i, (max (a i) 0 * u i + min (a i) 0 * l i)`
  (`sum_mul_le_of_mem_box`), at least `∑ i, (max (a i) 0 * l i + min (a i) 0 * u i)`
  (`le_sum_mul_of_mem_box`), and both are reached at a corner of the box (`sum_mul_upperCorner`,
  `sum_mul_lowerCorner`);
* the same by centre and radius: if `|x i - c i| ≤ r i` then
  `|∑ i, a i * x i - ∑ i, a i * c i| ≤ ∑ i, |a i| * r i` (`abs_sum_mul_sub_le`), and the two forms
  agree for `c = (l + u) / 2`, `r = (u - l) / 2` (`max_mul_add_min_mul_eq`);
* a function that is monotone in every coordinate takes its least and greatest value over the box
  at the two corners `l` and `u` (`le_of_monotone_of_mem_box`).
-/

namespace MechLib

open Finset

variable {ι : Type*} {s : Finset ι} {a l u x c r : ι → ℝ}

/-- One coordinate: `a * x` is at most `max a 0 * u + min a 0 * l` for `l ≤ x ≤ u`. -/
theorem mul_le_max_mul_add_min_mul {a l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    a * x ≤ max a 0 * u + min a 0 * l := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, min_eq_right h]; nlinarith
  · rw [max_eq_right h, min_eq_left h]; nlinarith

/-- One coordinate: `a * x` is at least `max a 0 * l + min a 0 * u` for `l ≤ x ≤ u`. -/
theorem max_mul_add_min_mul_le_mul {a l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    max a 0 * l + min a 0 * u ≤ a * x := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, min_eq_right h]; nlinarith
  · rw [max_eq_right h, min_eq_left h]; nlinarith

/-- The greatest value of a linear function over a box is at most the sum of the coordinates'
greatest values. -/
theorem sum_mul_le_of_mem_box (hl : ∀ i ∈ s, l i ≤ x i) (hu : ∀ i ∈ s, x i ≤ u i) :
    ∑ i ∈ s, a i * x i ≤ ∑ i ∈ s, (max (a i) 0 * u i + min (a i) 0 * l i) :=
  Finset.sum_le_sum fun i hi => mul_le_max_mul_add_min_mul (hl i hi) (hu i hi)

/-- The least value of a linear function over a box is at least the sum of the coordinates' least
values. -/
theorem le_sum_mul_of_mem_box (hl : ∀ i ∈ s, l i ≤ x i) (hu : ∀ i ∈ s, x i ≤ u i) :
    ∑ i ∈ s, (max (a i) 0 * l i + min (a i) 0 * u i) ≤ ∑ i ∈ s, a i * x i :=
  Finset.sum_le_sum fun i hi => max_mul_add_min_mul_le_mul (hl i hi) (hu i hi)

/-- The upper bound is the value at a corner of the box: `u i` where `a i ≥ 0`, `l i` elsewhere. -/
theorem sum_mul_upperCorner (s : Finset ι) (a l u : ι → ℝ) :
    ∑ i ∈ s, a i * (if 0 ≤ a i then u i else l i) =
      ∑ i ∈ s, (max (a i) 0 * u i + min (a i) 0 * l i) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 ≤ a i
  · simp only [h, ↓reduceIte, max_eq_left h, min_eq_right h]; ring
  · have h' : a i ≤ 0 := le_of_not_ge h
    simp only [h, ↓reduceIte, max_eq_right h', min_eq_left h']; ring

/-- The lower bound is the value at the opposite corner. -/
theorem sum_mul_lowerCorner (s : Finset ι) (a l u : ι → ℝ) :
    ∑ i ∈ s, a i * (if 0 ≤ a i then l i else u i) =
      ∑ i ∈ s, (max (a i) 0 * l i + min (a i) 0 * u i) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 ≤ a i
  · simp only [h, ↓reduceIte, max_eq_left h, min_eq_right h]; ring
  · have h' : a i ≤ 0 := le_of_not_ge h
    simp only [h, ↓reduceIte, max_eq_right h', min_eq_left h']; ring

/-- By centre and radius: a linear function moves by at most `∑ i, |a i| * r i` when every
coordinate stays within `r i` of `c i`. -/
theorem abs_sum_mul_sub_le (h : ∀ i ∈ s, |x i - c i| ≤ r i) :
    |∑ i ∈ s, a i * x i - ∑ i ∈ s, a i * c i| ≤ ∑ i ∈ s, |a i| * r i := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ i ∈ s, (a i * x i - a i * c i)|
      ≤ ∑ i ∈ s, |a i * x i - a i * c i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |a i| * r i := Finset.sum_le_sum fun i hi => by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

/-- The two forms of the upper end agree: ends `l`, `u` and centre `(l + u) / 2` with radius
`(u - l) / 2`. -/
theorem max_mul_add_min_mul_eq (a l u : ℝ) :
    max a 0 * u + min a 0 * l = a * ((l + u) / 2) + |a| * ((u - l) / 2) := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg h]; ring
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos h]; ring

/-- A function that is monotone in every coordinate is, over a box, between its values at the
corners `l` and `u`. -/
theorem le_of_monotone_of_mem_box {f : (ι → ℝ) → ℝ} (hf : Monotone f) {l x u : ι → ℝ}
    (hl : l ≤ x) (hu : x ≤ u) : f l ≤ f x ∧ f x ≤ f u :=
  ⟨hf hl, hf hu⟩

end MechLib
