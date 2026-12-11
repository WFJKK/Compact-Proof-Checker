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

Linear constraints `∑ i ∈ s, A j i * x i ≤ b j` (`j ∈ t`): a vector `y ≥ 0` is a certificate that
a checker can supply, and these turn it into a bound.

* Weak duality: if `∑ j ∈ t, y j * A j i = c i`, then `∑ i ∈ s, c i * x i ≤ ∑ j ∈ t, y j * b j`
  (`sum_mul_le_of_dual`); for `x ≥ 0`, `c i ≤ ∑ j ∈ t, y j * A j i` is enough
  (`sum_mul_le_of_dual_of_nonneg`).
* With a box `l ≤ x ≤ u` every `y ≥ 0` gives a bound, with no equation to meet: the part of `c`
  that `y` does not cover is bounded over the box (`sum_mul_le_of_dual_box`).
* No solution (Farkas's certificate): `∑ j ∈ t, y j * A j i = 0` for every `i` and
  `∑ j ∈ t, y j * b j < 0` (`not_forall_sum_mul_le_of_dual`).
* Strict constraints, as in a cone cut by half-spaces through the origin: a combination of them
  with coefficients `≥ 0`, not all `0`, is again positive (`sum_mul_pos_of_comb`, and
  `sum_mul_nonneg_of_comb` for weak ones); a combination equal to `0` leaves no solution
  (`not_forall_pos_of_comb_eq_zero`); constraints that are such combinations of others can be
  dropped (`forall_pos_iff_of_comb`).
-/

namespace MechLib

open Finset

variable {ι κ : Type*} {s : Finset ι} {t : Finset κ} {a l u x c r : ι → ℝ}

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

/-! ### Linear constraints and dual certificates -/

/-- The two orders of a double sum: `∑ i, (∑ j, y j A j i) x i = ∑ j, y j ∑ i, A j i x i`. -/
theorem sum_comb_mul_eq (A : κ → ι → ℝ) (y : κ → ℝ) (x : ι → ℝ) :
    ∑ i ∈ s, (∑ j ∈ t, y j * A j i) * x i = ∑ j ∈ t, y j * ∑ i ∈ s, A j i * x i := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Weak duality. If `x` satisfies `∑ i ∈ s, A j i * x i ≤ b j` for every `j ∈ t`, any `y ≥ 0` with
`∑ j ∈ t, y j * A j i = c i` for every `i ∈ s` bounds the objective:
`∑ i ∈ s, c i * x i ≤ ∑ j ∈ t, y j * b j`. The vector `y` is a certificate a checker can supply. -/
theorem sum_mul_le_of_dual {A : κ → ι → ℝ} {b : κ → ℝ} {c : ι → ℝ} {y : κ → ℝ}
    (hy : ∀ j ∈ t, 0 ≤ y j) (hc : ∀ i ∈ s, ∑ j ∈ t, y j * A j i = c i)
    (hx : ∀ j ∈ t, ∑ i ∈ s, A j i * x i ≤ b j) :
    ∑ i ∈ s, c i * x i ≤ ∑ j ∈ t, y j * b j :=
  calc ∑ i ∈ s, c i * x i = ∑ i ∈ s, (∑ j ∈ t, y j * A j i) * x i :=
        Finset.sum_congr rfl fun i hi => by rw [hc i hi]
    _ = ∑ j ∈ t, y j * ∑ i ∈ s, A j i * x i := sum_comb_mul_eq A y x
    _ ≤ ∑ j ∈ t, y j * b j :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hx j hj) (hy j hj)

/-- Weak duality for `x ≥ 0`: then `y ≥ 0` with `c i ≤ ∑ j ∈ t, y j * A j i` is enough. -/
theorem sum_mul_le_of_dual_of_nonneg {A : κ → ι → ℝ} {b : κ → ℝ} {c : ι → ℝ} {y : κ → ℝ}
    (hy : ∀ j ∈ t, 0 ≤ y j) (hc : ∀ i ∈ s, c i ≤ ∑ j ∈ t, y j * A j i)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx : ∀ j ∈ t, ∑ i ∈ s, A j i * x i ≤ b j) :
    ∑ i ∈ s, c i * x i ≤ ∑ j ∈ t, y j * b j :=
  calc ∑ i ∈ s, c i * x i ≤ ∑ i ∈ s, (∑ j ∈ t, y j * A j i) * x i :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hc i hi) (hx0 i hi)
    _ = ∑ j ∈ t, y j * ∑ i ∈ s, A j i * x i := sum_comb_mul_eq A y x
    _ ≤ ∑ j ∈ t, y j * b j :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hx j hj) (hy j hj)

/-- Duality with a box. If `x` satisfies the constraints `∑ i ∈ s, A j i * x i ≤ b j` (`j ∈ t`) and
lies in the box `l ≤ x ≤ u`, then every `y ≥ 0` gives a bound, with no equation to meet: the part
`d i = c i - ∑ j ∈ t, y j * A j i` of the objective that `y` does not cover is bounded over the box.
`∑ i ∈ s, c i * x i ≤ ∑ j ∈ t, y j * b j + ∑ i ∈ s, (max (d i) 0 * u i + min (d i) 0 * l i)`. -/
theorem sum_mul_le_of_dual_box {A : κ → ι → ℝ} {b : κ → ℝ} {y : κ → ℝ}
    (hy : ∀ j ∈ t, 0 ≤ y j) (hx : ∀ j ∈ t, ∑ i ∈ s, A j i * x i ≤ b j)
    (hl : ∀ i ∈ s, l i ≤ x i) (hu : ∀ i ∈ s, x i ≤ u i) :
    ∑ i ∈ s, c i * x i ≤ ∑ j ∈ t, y j * b j
      + ∑ i ∈ s, (max (c i - ∑ j ∈ t, y j * A j i) 0 * u i
          + min (c i - ∑ j ∈ t, y j * A j i) 0 * l i) := by
  have h1 : ∑ i ∈ s, (c i - ∑ j ∈ t, y j * A j i) * x i
      ≤ ∑ i ∈ s, (max (c i - ∑ j ∈ t, y j * A j i) 0 * u i
          + min (c i - ∑ j ∈ t, y j * A j i) 0 * l i) :=
    sum_mul_le_of_mem_box hl hu
  have h2 : ∑ i ∈ s, (∑ j ∈ t, y j * A j i) * x i ≤ ∑ j ∈ t, y j * b j := by
    rw [sum_comb_mul_eq]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hx j hj) (hy j hj)
  have h3 : ∑ i ∈ s, c i * x i = ∑ i ∈ s, (c i - ∑ j ∈ t, y j * A j i) * x i
      + ∑ i ∈ s, (∑ j ∈ t, y j * A j i) * x i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- No solution (Farkas's certificate): if some `y ≥ 0` has `∑ j ∈ t, y j * A j i = 0` for every
`i ∈ s` and `∑ j ∈ t, y j * b j < 0`, no `x` satisfies all the constraints
`∑ i ∈ s, A j i * x i ≤ b j` (`j ∈ t`). -/
theorem not_forall_sum_mul_le_of_dual {A : κ → ι → ℝ} {b : κ → ℝ} {y : κ → ℝ}
    (hy : ∀ j ∈ t, 0 ≤ y j) (hA : ∀ i ∈ s, ∑ j ∈ t, y j * A j i = 0)
    (hb : ∑ j ∈ t, y j * b j < 0) : ¬ ∀ j ∈ t, ∑ i ∈ s, A j i * x i ≤ b j := by
  intro hx
  have h := sum_mul_le_of_dual (c := fun _ => 0) hy hA hx
  simp only [zero_mul, Finset.sum_const_zero] at h
  linarith

/-- A constraint implied by others. If `w i = ∑ j ∈ t, y j * A j i` for every `i ∈ s` with `y ≥ 0`
and some `y j > 0` (`j ∈ t`), the strict constraints `0 < ∑ i ∈ s, A j i * x i` (`j ∈ t`) give
`0 < ∑ i ∈ s, w i * x i`. -/
theorem sum_mul_pos_of_comb {A : κ → ι → ℝ} {w : ι → ℝ} {y : κ → ℝ}
    (hy : ∀ j ∈ t, 0 ≤ y j) (hy' : ∃ j ∈ t, 0 < y j)
    (hw : ∀ i ∈ s, ∑ j ∈ t, y j * A j i = w i) (hx : ∀ j ∈ t, 0 < ∑ i ∈ s, A j i * x i) :
    0 < ∑ i ∈ s, w i * x i := by
  have e : ∑ i ∈ s, w i * x i = ∑ j ∈ t, y j * ∑ i ∈ s, A j i * x i := by
    rw [← sum_comb_mul_eq]
    exact Finset.sum_congr rfl fun i hi => by rw [hw i hi]
  rw [e]
  obtain ⟨j, hj, hpos⟩ := hy'
  exact Finset.sum_pos' (fun k hk => mul_nonneg (hy k hk) (hx k hk).le)
    ⟨j, hj, mul_pos hpos (hx j hj)⟩

/-- The same with weak inequalities: `0 ≤ ∑ i ∈ s, A j i * x i` for every `j ∈ t` and
`w = ∑ j ∈ t, y j • A j` with `y ≥ 0` give `0 ≤ ∑ i ∈ s, w i * x i`. -/
theorem sum_mul_nonneg_of_comb {A : κ → ι → ℝ} {w : ι → ℝ} {y : κ → ℝ}
    (hy : ∀ j ∈ t, 0 ≤ y j) (hw : ∀ i ∈ s, ∑ j ∈ t, y j * A j i = w i)
    (hx : ∀ j ∈ t, 0 ≤ ∑ i ∈ s, A j i * x i) : 0 ≤ ∑ i ∈ s, w i * x i := by
  have e : ∑ i ∈ s, w i * x i = ∑ j ∈ t, y j * ∑ i ∈ s, A j i * x i := by
    rw [← sum_comb_mul_eq]
    exact Finset.sum_congr rfl fun i hi => by rw [hw i hi]
  rw [e]
  exact Finset.sum_nonneg fun k hk => mul_nonneg (hy k hk) (hx k hk)

/-- An empty cone. If some `y ≥ 0`, with some `y j > 0` (`j ∈ t`), has
`∑ j ∈ t, y j * A j i = 0` for every `i ∈ s`, no `x` satisfies all the strict constraints
`0 < ∑ i ∈ s, A j i * x i` (`j ∈ t`). -/
theorem not_forall_pos_of_comb_eq_zero {A : κ → ι → ℝ} {y : κ → ℝ}
    (hy : ∀ j ∈ t, 0 ≤ y j) (hy' : ∃ j ∈ t, 0 < y j) (hA : ∀ i ∈ s, ∑ j ∈ t, y j * A j i = 0) :
    ¬ ∀ j ∈ t, 0 < ∑ i ∈ s, A j i * x i := by
  intro hx
  have h := sum_mul_pos_of_comb (w := fun _ => 0) hy hy' hA hx
  simp at h

/-- Dropping implied constraints. If `t' ⊆ t` and every constraint of `t` outside `t'` is a
combination of those of `t'` with coefficients `Y k j ≥ 0`, not all `0`, the strict constraints of
`t` and of `t'` have the same solutions. -/
theorem forall_pos_iff_of_comb {A : κ → ι → ℝ} {t' : Finset κ} (ht : t' ⊆ t) (Y : κ → κ → ℝ)
    (hY : ∀ k ∈ t, k ∉ t' → (∀ j ∈ t', 0 ≤ Y k j) ∧ (∃ j ∈ t', 0 < Y k j) ∧
      ∀ i ∈ s, ∑ j ∈ t', Y k j * A j i = A k i) :
    (∀ j ∈ t, 0 < ∑ i ∈ s, A j i * x i) ↔ ∀ j ∈ t', 0 < ∑ i ∈ s, A j i * x i := by
  refine ⟨fun h j hj => h j (ht hj), fun h k hk => ?_⟩
  by_cases hk' : k ∈ t'
  · exact h k hk'
  · obtain ⟨h0, hpos, hcomb⟩ := hY k hk hk'
    exact sum_mul_pos_of_comb h0 hpos hcomb h

end MechLib
