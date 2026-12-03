import RealNet
import CompactCheck.SpecReal
import CompactCheck.CellRule
import CompactCheck.CountedOps

/-!
# A checker on a network with real inputs: every cell through `rcell`

The brute-force example `rnn_tiny_run`, for a network that reads real numbers (policy v20, first part). There
the checker runs the supplied rule for one input, `I.gsingle`, on every input and counts the passes; here it
runs the supplied rule for one cell, `I.rcell`, on every cell. The proof is that example's, word for word,
with `Correct` replaced by `CellRight` and `numCorrect` by `numCellsRight`; one more line,
`cellsBound_of_le`, turns the count of cells into the bound on the probability of a correct answer:

    n / bins ^ positions ≤ P(the network is right),   the input independent standard normal numbers.

`D_sound` is the statement the service will ask for on such a network: soundness for every weight that holds
a right table of cut-point bounds (`QuantileBounds`), which the test `quantileBoundsOk` establishes for the
network at hand.

Until the service exports and protects real networks itself, this module is compiled against `RealNet`, written
by `scripts/gen_real_network.py` (ARC's network for the second-largest of 3 numbers), and
`scripts/test_real_inputs.py` is its test. With 1,024 bins there are 2^30 cells, so `D` itself is not run:
the test runs `countCells` on sample cells.
-/

namespace Candidate.RnnRealCells

open CompactCheck RealNet

/-! ## General layer -/

/-- The supplied rule on each cell of `xs`, counting the passes; each call is billed. -/
def countCells (I : Interp) (g : Graph) (task : RTask) : List Input → I.M I.N
  | [] => pure I.nzero
  | x :: xs => do
    let ok ← I.rcell g task x
    let n ← countCells I g task xs
    pure (I.nadd (I.countB ok) n)

/-- The checker: every cell of the task's space. -/
def D : Checker := fun I => countCells I graph task (allInputs task.space)

open Classical in
/-- `countCells` never counts more than the cells that are right, for any weights and bill. -/
theorem countCells_le (env : Env) : ∀ (xs : List Input) (c : Cost) (n : Nat) (c' : Cost),
    (countCells Interp.counting graph task xs).run env c = some (n, c') →
    n ≤ xs.countP (fun x => decide (CellRight graph env.weights task x))
  | [], c, n, c', h => by
    simp only [countCells, CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | x :: xs, c, n, c', h => by
    simp only [countCells, CostM.run_bind] at h
    split at h
    · rename_i ok c1 hs
      split at h
      · rename_i m c2 hm
        have ih := countCells_le env xs c1 m c2 hm
        rw [List.countP_cons]
        simp only [CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
        cases ok with
        | false => simp only [Bool.cond_false, Nat.add_eq] at h; omega
        | true =>
          have hc : CellRight graph env.weights task x := CostM.rcell_cellRight hs
          simp only [Bool.cond_true, Nat.add_eq] at h
          simp only [hc, decide_true, ite_true]
          omega
      · cases h
    · cases h

/-- Soundness, for every weight that holds a right table of cut-point bounds. (`rw` with the definitions:
    left to unify them, Lean unfolds the list of all cells and reaches its recursion limit.) -/
theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    QuantileBounds task.bins w →
    CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task := by
  intro w c n cost hq h
  apply cellsBound_of_le hq
  unfold numCellsRight
  rw [CostM.exec, D] at h
  exact countCells_le ⟨w, c⟩ (allInputs task.space) [] n cost h

end Candidate.RnnRealCells
