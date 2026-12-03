import Mathlib.Basic.Real.Basic
import CompactCheck.Bins

/-!
# Cut points within a table's bounds

The cut points between the bins are real numbers that no checker can compute. A checker knows them through a
table of rational bounds (`BinTables.lean`): entry `j - 1` of `lo` is at most cut point `j`, and entry `j - 1`
of `hi` at least. `WithinTable` says so of a choice of cut points, and the two lemmas below say what follows
for one number of one bin:

    lo[j - 1]  <  x  ≤  hi[j]        for x in bin j, when the bin has a cut point on that side.

This is about the inputs alone. It says nothing about a network.
-/

namespace CompactCheck

open CompactCheck.Normal

/-- Cut points within a table's bounds: entry `j - 1` of the two arrays bounds cut point `j`. -/
def WithinTable (K : ℕ) (lo hi : Array ℚ) (q : ℕ → ℝ) : Prop :=
  ∀ j, 0 < j → j < K → ((lo.getD (j - 1) 0 : ℚ) : ℝ) ≤ q j ∧ q j ≤ ((hi.getD (j - 1) 0 : ℚ) : ℝ)

variable {K : ℕ} {lo hi : Array ℚ} {q : ℕ → ℝ}

/-- A number of bin `j` is above the table's lower bound of cut point `j`, if there is a cut point below the
    bin (`0 < j`). -/
theorem WithinTable.lo_lt (hq : WithinTable K lo hi q) {j : ℕ} {x : ℝ} (hx : x ∈ bin K q j)
    (h0 : 0 < j) (hK : j < K) : ((lo.getD (j - 1) 0 : ℚ) : ℝ) < x :=
  lt_of_le_of_lt (hq j h0 hK).1 (lt_of_mem_bin hx h0)

/-- A number of bin `j` is at most the table's upper bound of cut point `j + 1`, if there is a cut point above
    the bin (`j + 1 < K`). -/
theorem WithinTable.le_hi (hq : WithinTable K lo hi q) {j : ℕ} {x : ℝ} (hx : x ∈ bin K q j)
    (hK : j + 1 < K) : x ≤ ((hi.getD j 0 : ℚ) : ℝ) := by
  have h := (hq (j + 1) (Nat.succ_pos j) hK).2
  rw [Nat.add_sub_cancel] at h
  exact le_trans (le_of_mem_bin hx hK) h

end CompactCheck
