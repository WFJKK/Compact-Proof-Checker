import MechLib.Basic

/-!
# Margins: when the largest output stays the largest

For outputs `y : ι → ℝ` and an index `c`, the margin is how far `y c` is above every other
output.

* `lt_of_margin`: a positive margin makes `c` the strict maximiser, and `unique_of_margin` the
  only index that no other beats.
* `lt_of_margin_of_abs_sub_le`: if `y c - y j ≥ m` for every other `j` and `y'` is within `ε` of
  `y` at every index, with `2 * ε < m`, then `c` is still the strict maximiser of `y'`.
* `lt_of_margin_of_spread`: if `y c - y j ≥ m` and an added term `e` has spread
  `e j - e c ≤ D < m`, then `c` is still the strict maximiser of `y + e`.
* `margin_add`: margins of a sum add up.
* `lt_of_lipschitz`: for outputs that change by at most `L * d` when the input moves by `d`.
-/

namespace MechLib

variable {ι : Type*} {y y' e : ι → ℝ} {c : ι}

/-- With margin `m > 0`, the output at `c` is strictly above every other output. -/
theorem lt_of_margin {m : ℝ} (hm : 0 < m) (h : ∀ j, j ≠ c → m ≤ y c - y j) {j : ι} (hj : j ≠ c) :
    y j < y c := by
  linarith [h j hj]

/-- With a positive margin at `c`, an index whose output is at least every output is `c`. -/
theorem unique_of_margin {m : ℝ} (hm : 0 < m) (h : ∀ j, j ≠ c → m ≤ y c - y j) {k : ι}
    (hk : ∀ j, y j ≤ y k) : k = c := by
  by_contra hne
  have := lt_of_margin hm h hne
  linarith [hk c]

/-- A margin survives a change of every output by at most `ε`, when `2 * ε` is below the margin. -/
theorem lt_of_margin_of_abs_sub_le {m ε : ℝ} (h : ∀ j, j ≠ c → m ≤ y c - y j)
    (hε : ∀ j, |y' j - y j| ≤ ε) (hm : 2 * ε < m) {j : ι} (hj : j ≠ c) : y' j < y' c := by
  have hc := (abs_le.1 (hε c)).1
  have hj' := (abs_le.1 (hε j)).2
  linarith [h j hj]

/-- A margin survives an added term whose spread towards `c` is below the margin. -/
theorem lt_of_margin_of_spread {m D : ℝ} (h : ∀ j, j ≠ c → m ≤ y c - y j)
    (hD : ∀ j, e j - e c ≤ D) (hm : D < m) {j : ι} (hj : j ≠ c) : y j + e j < y c + e c := by
  linarith [h j hj, hD j]

/-- Margins of a sum add up. -/
theorem margin_add {m₁ m₂ : ℝ} (h₁ : ∀ j, j ≠ c → m₁ ≤ y c - y j)
    (h₂ : ∀ j, j ≠ c → m₂ ≤ e c - e j) {j : ι} (hj : j ≠ c) :
    m₁ + m₂ ≤ (y c + e c) - (y j + e j) := by
  linarith [h₁ j hj, h₂ j hj]

/-- For outputs `F x` that move by at most `L * d` in every coordinate when the input moves from
`x₀` to `x`: a margin above `2 * L * d` at `x₀` keeps `c` the strict maximiser at `x`. -/
theorem lt_of_lipschitz {X : Type*} {F : X → ι → ℝ} {x₀ x : X} {m L d : ℝ}
    (h : ∀ j, j ≠ c → m ≤ F x₀ c - F x₀ j) (hL : ∀ j, |F x j - F x₀ j| ≤ L * d)
    (hm : 2 * (L * d) < m) {j : ι} (hj : j ≠ c) : F x j < F x c :=
  lt_of_margin_of_abs_sub_le h hL hm hj

end MechLib
