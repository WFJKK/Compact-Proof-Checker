import Protected.N_rnn2nd_real_tiny_k8_s0
import CompactCheck.SpecReal
import CompactCheck.CountedOps

/-!
# A scored open-lane proof on a network that reads real numbers: every cell, with a test that accepts none

The input is three real numbers, each from the standard normal distribution; the network is a recurrent one
with one layer of 4 units, a ReLU and no biases (`tests/rnn2nd_real_tiny` of the pipeline; which output is
correct is the task's label function to say, `task.label`). A count is a number of cells: each number's line is
cut into 8 bins of equal probability, a cell is one bin per position (512 cells), and a cell counts only if the
network answers every real input in it correctly (`CellRight`). A count `n` claims

    n / 8 ^ 3  ≤  P(the network answers correctly).

The checker goes through every cell, asks a test of one cell, and counts the cells the test accepts. The test
here, `cellOk`, accepts no cell, so the count is 0 and the proof claims nothing. What a test has to establish
is `cellOk_right`: a cell it accepts is right. No such test is supplied.

There is no instance theorem and no claimed count: the manifest says `"run": "compiled"`, the kernel checks
`D_sound`, and the service runs the compiled `D` on the network for the count and the bill, after it has tested
the network's table of cut-point bounds. `numCellsRight` counts the right cells, and one more line,
`cellsBound_of_le`, turns a count of cells into the bound on the probability.
-/

namespace Candidate.RnnRealTinyStart

open CompactCheck Protected.N_rnn2nd_real_tiny_k8_s0

/-! ## General layer -/

/-- A test of one cell. This one accepts no cell and is charged nothing. -/
def cellOk (I : Interp) (_g : Graph) (_task : RTask) (_c : Input) : I.M I.B := pure I.bfalse

/-- What a test of one cell has to satisfy: a cell it accepts is right. -/
theorem cellOk_right {g : Graph} {task : RTask} {c : Input} {env : Env} {cst cst' : Cost}
    (h : (cellOk Interp.counting g task c).run env cst = some (true, cst')) :
    CellRight g env.weights task c := by
  simp [cellOk, CostM.run_pure] at h

/-- The test on each cell of `xs`, counting the cells it accepts. -/
def countCells (I : Interp) (g : Graph) (task : RTask) : List Input → I.M I.N
  | [] => pure I.nzero
  | x :: xs => do
    let ok ← cellOk I g task x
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
          have hc : CellRight graph env.weights task x := cellOk_right hs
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

end Candidate.RnnRealTinyStart
