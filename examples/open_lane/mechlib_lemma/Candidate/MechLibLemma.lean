import Protected.N_max2_tiny_v8_s0
import MechLib.Softmax
import MechLib.ReLU

/-!
# A lemma that uses the library of general theorems

A lemma, not a proof of the target: with four scores of which one is at least 3 above the others,
the softmax weight of that one is at least `1 / (1 + 3 * exp (-3))`. It is `softmax_ge_of_gap` of
MechLib (MechLib/Softmax.lean) for a set of four indices. The module imports MechLib as it may
import Mathlib; the service imports the same modules for its check.
-/

namespace Candidate.MechLibLemma

open MechLib

/-- Among four scores with a gap of 3, the largest gets weight at least `1 / (1 + 3 * exp (-3))`. -/
theorem attends (z : Fin 4 → ℝ) (i : Fin 4) (h : ∀ j, j ≠ i → z j ≤ z i - 3) :
    1 / (1 + 3 * Real.exp (-3)) ≤ softmax Finset.univ z i := by
  have key := softmax_ge_of_gap (s := Finset.univ) (z := z) (Finset.mem_univ i) (g := 3)
    (fun j _ hj => h j hj)
  have hcard : ((Finset.univ : Finset (Fin 4)).card : ℝ) - 1 = 3 := by
    simp
    norm_num
  rwa [hcard] at key

/-- A ReLU whose input stays between -1 and 3 is below the chord `3 * (x + 1) / 4`. -/
theorem relu_chord (x : ℝ) (hl : -1 ≤ x) (hu : x ≤ 3) : relu x ≤ 3 * (x - -1) / (3 - -1) :=
  relu_le_chord_of_nonpos_of_nonneg hl hu (by norm_num) (by norm_num) (by norm_num)

end Candidate.MechLibLemma
