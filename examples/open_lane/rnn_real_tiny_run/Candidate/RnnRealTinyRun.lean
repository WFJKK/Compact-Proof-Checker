import Protected.N_rnn2nd_real_tiny_k8_s0
import CompactCheck.SpecReal
import CompactCheck.CellRule
import CompactCheck.CountedOps

/-!
# A scored open-lane proof on a network that reads real numbers: the rule for one cell on every cell

The input is three real numbers, each from the standard normal distribution; the network is a recurrent one
with one layer of 4 units, a ReLU and no biases (`tests/rnn2nd_real_tiny` of the pipeline; which output is
correct is the task's label function to say, `task.label`). A count is a number of cells: each number's line is
cut into 8 bins of equal probability, a cell is one bin per position (512 cells), and a cell counts only if the
network answers every real input in it correctly. A count `n` claims

    n / 8 ^ 3  ≤  P(the network answers correctly).

The checker runs the supplied rule for one cell (`I.rcell`, charged as the service charges it: CountedOps.lean)
on every cell and counts the passes. There is no instance theorem and no claimed count: the manifest says
`"run": "compiled"`, the kernel checks `D_sound`, and the service runs the compiled `D` on the network for the
count and the bill, after it has tested the network's table of cut-point bounds. The proof has the shape of a
brute-force proof on tokens, with `CellRight` and `numCellsRight` for `Correct` and `numCorrect`; one more line,
`cellsBound_of_le`, turns the count of cells into the bound on the probability.
-/

namespace Candidate.RnnRealTinyRun

open CompactCheck Protected.N_rnn2nd_real_tiny_k8_s0

/-! ## General layer -/

/-- The rule for one cell on each cell of `xs`, counting the passes; each call is billed. -/
def countCells (I : Interp) (g : Graph) (task : RTask) : List Input → I.M I.N
  | [] => pure I.nzero
  | x :: xs => do
    let ok ← I.rcell g task x
    let n ← countCells I g task xs
    pure (I.nadd (I.countB ok) n)

/-- The checker: every cell of the task. -/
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

/-- Soundness, for every weight that holds a right table of cut-point bounds: the count bounds the probability
    of a correct answer. -/
theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    QuantileBounds task.bins w →
    CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task := by
  intro w c n cost hq h
  apply cellsBound_of_le hq
  unfold numCellsRight
  rw [CostM.exec, D] at h
  exact countCells_le ⟨w, c⟩ (allInputs task.space) [] n cost h

end Candidate.RnnRealTinyRun
