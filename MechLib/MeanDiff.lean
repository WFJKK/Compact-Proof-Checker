import MechLib.Basic

/-!
# Bounding a sum of two terms that share a variable, one variable at a time

To bound `f x y + g y z` over all `x`, `y`, `z` one would look at every triple. Take any summary
`h y` of `f · y` (its mean over `x` is the usual choice). Then

    f x y + g y z = (h y + g y z) + (f x y - h y)

and the two brackets can be bounded separately, each over pairs only:

* `add_le_add_of_summary`, `le_add_of_summary`: the bounds add up;
* `abs_sub_le_of_summary`: if `|f x y - h y| ≤ ε` everywhere, the summarised term is within `ε` of
  the true one, so bounding with the summary loses at most `2 * ε` between the lower and the upper
  bound;
* `mean`: the mean of `f` over a finite set, which lies between any bounds of `f` (`le_mean`,
  `mean_le`), with deviations that sum to zero (`sum_sub_mean`); so the best lower bound of
  `f - mean` is at most 0 and the best upper bound at least 0 (`exists_le_mean`, `exists_mean_le`).
-/

namespace MechLib

open Finset

variable {X Y Z : Type*}

/-- A lower bound for `f x y + g y z` from a lower bound for `h y + g y z` and one for
`f x y - h y`, where `h` is any summary of `f` that does not depend on `x`. -/
theorem le_add_of_summary {f : X → Y → ℝ} {g : Y → Z → ℝ} (h : Y → ℝ) {a b : ℝ}
    (ha : ∀ y z, a ≤ h y + g y z) (hb : ∀ x y, b ≤ f x y - h y) (x : X) (y : Y) (z : Z) :
    a + b ≤ f x y + g y z := by
  linarith [ha y z, hb x y]

/-- An upper bound for `f x y + g y z` from an upper bound for `h y + g y z` and one for
`f x y - h y`. -/
theorem add_le_add_of_summary {f : X → Y → ℝ} {g : Y → Z → ℝ} (h : Y → ℝ) {a b : ℝ}
    (ha : ∀ y z, h y + g y z ≤ a) (hb : ∀ x y, f x y - h y ≤ b) (x : X) (y : Y) (z : Z) :
    f x y + g y z ≤ a + b := by
  linarith [ha y z, hb x y]

/-- If the summary is within `ε` of `f`, the summarised term is within `ε` of the true one. -/
theorem abs_sub_le_of_summary {f : X → Y → ℝ} {g : Y → Z → ℝ} (h : Y → ℝ) {ε : ℝ}
    (hε : ∀ x y, |f x y - h y| ≤ ε) (x : X) (y : Y) (z : Z) :
    |(f x y + g y z) - (h y + g y z)| ≤ ε := by
  have := hε x y
  have e : (f x y + g y z) - (h y + g y z) = f x y - h y := by ring
  rwa [e]

/-- The mean of `f` over a finite set. -/
noncomputable def mean (s : Finset X) (f : X → ℝ) : ℝ := (∑ x ∈ s, f x) / s.card

theorem mean_def (s : Finset X) (f : X → ℝ) : mean s f = (∑ x ∈ s, f x) / s.card := rfl

/-- The mean is at most any upper bound of the values. -/
theorem mean_le {s : Finset X} {f : X → ℝ} (hs : s.Nonempty) {M : ℝ} (h : ∀ x ∈ s, f x ≤ M) :
    mean s f ≤ M := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 hs
  have hsum := Finset.sum_le_card_nsmul s f M h
  rw [nsmul_eq_mul] at hsum
  rw [mean_def, div_le_iff₀ hcard]
  linarith

/-- The mean is at least any lower bound of the values. -/
theorem le_mean {s : Finset X} {f : X → ℝ} (hs : s.Nonempty) {m : ℝ} (h : ∀ x ∈ s, m ≤ f x) :
    m ≤ mean s f := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 hs
  have hsum := Finset.card_nsmul_le_sum s f m h
  rw [nsmul_eq_mul] at hsum
  rw [mean_def, le_div_iff₀ hcard]
  linarith

/-- The deviations from the mean sum to zero. -/
theorem sum_sub_mean {s : Finset X} {f : X → ℝ} (hs : s.Nonempty) :
    ∑ x ∈ s, (f x - mean s f) = 0 := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hs).ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mean_def, mul_div_cancel₀ _ hcard]
  ring

/-- Some value is at most the mean. -/
theorem exists_le_mean {s : Finset X} {f : X → ℝ} (hs : s.Nonempty) : ∃ x ∈ s, f x ≤ mean s f := by
  by_contra hcon
  push Not at hcon
  have hpos : 0 < ∑ x ∈ s, (f x - mean s f) :=
    Finset.sum_pos (fun x hx => sub_pos.2 (hcon x hx)) hs
  rw [sum_sub_mean hs] at hpos
  exact lt_irrefl _ hpos

/-- Some value is at least the mean. -/
theorem exists_mean_le {s : Finset X} {f : X → ℝ} (hs : s.Nonempty) : ∃ x ∈ s, mean s f ≤ f x := by
  by_contra hcon
  push Not at hcon
  have hneg : ∑ x ∈ s, (f x - mean s f) < 0 :=
    Finset.sum_neg (fun x hx => sub_neg.2 (hcon x hx)) hs
  rw [sum_sub_mean hs] at hneg
  exact lt_irrefl _ hneg

/-- The bound with the mean as summary: a lower bound for `mean_x f + g` and one for
`f - mean_x f` add up to a lower bound for `f + g`. -/
theorem le_add_of_mean {s : Finset X} {f : X → Y → ℝ} {g : Y → Z → ℝ} {a b : ℝ}
    (ha : ∀ y z, a ≤ mean s (fun x => f x y) + g y z)
    (hb : ∀ x y, b ≤ f x y - mean s (fun x' => f x' y)) (x : X) (y : Y) (z : Z) :
    a + b ≤ f x y + g y z :=
  le_add_of_summary (fun y => mean s (fun x => f x y)) ha hb x y z

/-- The same from above. -/
theorem add_le_add_of_mean {s : Finset X} {f : X → Y → ℝ} {g : Y → Z → ℝ} {a b : ℝ}
    (ha : ∀ y z, mean s (fun x => f x y) + g y z ≤ a)
    (hb : ∀ x y, f x y - mean s (fun x' => f x' y) ≤ b) (x : X) (y : Y) (z : Z) :
    f x y + g y z ≤ a + b :=
  add_le_add_of_summary (fun y => mean s (fun x => f x y)) ha hb x y z

end MechLib
