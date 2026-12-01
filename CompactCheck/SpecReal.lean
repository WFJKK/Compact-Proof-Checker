import CompactCheck.Normal
import CompactCheck.CellCount

/-!
# The spec for real inputs: the probability of a correct answer

For a network that reads `positions` real numbers, each from the standard normal distribution and
independent, a proof bounds the probability that the network answers correctly:

    probCorrect g w task = P( the network is right on x ),   x of `positions` standard normal numbers.

What a reader has to trust, beyond `Spec.lean`'s list: `CorrectAt` (CorrectReal.lean), the semantics of a
graph on a real input (SemanticsReal.lean), the label on real numbers (TaskReal.lean), and this file's
`probCorrect` and `CellsBound`. The measure is Mathlib's: `gaussianReal 0 1` for each number and
`Measure.pi` for the vector (`Normal.stdNormalVec`).

A count is a number of cells: the real line is cut into `bins` bins of probability `1 / bins`, and a cell is
one bin per position, so there are `bins ^ positions` cells of equal probability. A proof with the count `n`
claims `CellsBound n`:

    n / bins ^ positions ≤ probCorrect.

The measure of a set is defined for every set (as an outer measure), so `probCorrect` asks for no proof
that the set of correctly answered inputs is measurable. Every bound proved here goes through cells, which
are measurable, so it is a bound for a measurable set of correctly answered inputs.

Not part of the spec: the cut points are known to a checker through a table of rational bounds in the
weights (`bin_lo`, `bin_hi`). `QuantileBounds` says the table is right; a theorem about a checker assumes
it, and the test `quantileBoundsOk`, in exact arithmetic, establishes it for the weights at hand
(`quantileBounds_of_ok`).
-/

namespace CompactCheck

open MeasureTheory CompactCheck.Normal
open scoped ENNReal

/-- The test that the weights hold a right table of bounds of the cut points of `K` bins
    (`Normal.tableOk`, on the tensors `bin_lo` and `bin_hi`). -/
def quantileBoundsOk (K : ℕ) (w : Weights ℚ) : Bool :=
  match binTables w with
  | some t => tableOk K t.1 t.2
  | none => false

noncomputable section

/-- The probability that the network answers correctly, its input being `task.positions` independent
    standard normal numbers. -/
def probCorrect (g : Graph) (w : Weights ℚ) (task : RTask) : ℝ≥0∞ :=
  stdNormalVec task.positions {x | CorrectAt g w task (List.ofFn x)}

/-- What a count of `n` cells claims: `n / bins ^ positions` is at most the probability of a correct
    answer. -/
def CellsBound (n : ℕ) (g : Graph) (w : Weights ℚ) (task : RTask) : Prop :=
  (n : ℝ≥0∞) ≤ (task.bins : ℝ≥0∞) ^ task.positions * probCorrect g w task

/-- The weights hold a table of bounds of the cut points of `K ≥ 2` bins of equal probability, and the
    bounds are right: entry `j - 1` of `bin_lo` is at most cut point `j`, and entry `j - 1` of `bin_hi` at
    least. -/
def QuantileBounds (K : ℕ) (w : Weights ℚ) : Prop :=
  ∃ lo hi, binTables w = some (lo, hi) ∧ 2 ≤ K ∧
    TableBounds K (fun j => ((lo.getD (j - 1) 0 : ℚ) : ℝ)) (fun j => ((hi.getD (j - 1) 0 : ℚ) : ℝ))

/-- Weights that pass the test hold a right table. -/
theorem quantileBounds_of_ok {K : ℕ} {w : Weights ℚ} (h : quantileBoundsOk K w = true) :
    QuantileBounds K w := by
  unfold quantileBoundsOk at h
  cases ht : binTables w with
  | none => simp [ht] at h
  | some t =>
    simp only [ht] at h
    obtain ⟨hK, hb⟩ := tableOk_sound h
    exact ⟨t.1, t.2, ht, hK, hb⟩

variable {g : Graph} {w : Weights ℚ} {task : RTask}

/-- A smaller count claims less. -/
theorem CellsBound.mono {m n : ℕ} (h : CellsBound n g w task) (hmn : m ≤ n) :
    CellsBound m g w task :=
  le_trans (by exact_mod_cast hmn) h

/-- **The number of right cells bounds the probability of a correct answer.** -/
theorem cellsBound_numCellsRight (hq : QuantileBounds task.bins w) :
    CellsBound (numCellsRight g w task) g w task := by
  classical
  obtain ⟨lo, hi, ht, hK, hb⟩ := hq
  unfold CellsBound probCorrect numCellsRight RTask.space
  rw [← card_filter_eq_countP (n := task.positions) (K := task.bins) fun c => CellRight g w task c]
  refine cells_le_measure hK hb _ _ fun q hw hinc f hf x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
  have hx' := mem_cell.mp hx
  change CorrectAt g w task (List.ofFn x)
  apply hf lo hi ht q hw hinc (List.ofFn x) (by simp)
  intro p hp
  simp only [List.length_ofFn] at hp
  have := hx' ⟨p, hp⟩
  simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hp] using this

/-- What a checker's soundness proof ends with: a count that is at most the number of right cells bounds
    the probability of a correct answer. -/
theorem cellsBound_of_le {n : ℕ} (hq : QuantileBounds task.bins w)
    (h : n ≤ numCellsRight g w task) : CellsBound n g w task :=
  (cellsBound_numCellsRight hq).mono h

end

end CompactCheck
