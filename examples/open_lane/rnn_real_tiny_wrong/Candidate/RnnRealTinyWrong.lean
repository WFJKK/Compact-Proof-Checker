import Protected.N_rnn2nd_real_tiny_k8_s0
import CompactCheck.SpecWrongReal
import CompactCheck.CountedOps

/-!
# A proof of wrong cells whose run the service makes: the statement, on a checker that counts none

On a network on real inputs a scored submission may claim wrong cells (`"claim": "wrong"` in its scored block,
policy v25): the kernel is then asked for `WrongCellsBound n graph w task` (SpecWrongReal.lean) where a proof of
right cells is asked for `CellsBound n graph w task`, under the same table of cut-point bounds. Here a cell is
one of 8 bins for each of the 3 numbers (512 cells), and a count `n` claims

    P(the network answers correctly) ≤ 1 - n / 8 ^ 3.

This example shows the statement and nothing else: its checker counts no cell. How a wrong answer is established
at every point of a cell is the proof's own work; `wrongAt_of_output` and `wrongCellsBound_of_le`
(SpecWrongReal.lean) are where it ends, with `numCellsWrong` as `numCellsRight` is on the other side.
-/

namespace Candidate.RnnRealTinyWrong

open CompactCheck Protected.N_rnn2nd_real_tiny_k8_s0

/-- The checker: no cell is counted. -/
def D : Checker := fun I => pure I.nzero

theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    QuantileBounds task.bins w →
    CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → WrongCellsBound n graph w task := by
  intro w c n cost hq h
  have h' : (pure Interp.counting.nzero : CostM Nat).run ⟨w, c⟩ [] = some (n, cost) := h
  simp only [CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h'
  have h0 : n = 0 := h'.1.symm
  exact wrongCellsBound_of_le hq (by omega)

end Candidate.RnnRealTinyWrong
