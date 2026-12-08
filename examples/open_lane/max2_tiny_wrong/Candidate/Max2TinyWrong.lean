import Protected.N_max2_tiny_v8_s0
import CompactCheck.SpecWrong
import CompactCheck.CountedOps

/-!
# A proof of wrong inputs whose run the service makes: the statement, on a checker that counts none

A scored submission may claim wrong inputs (`"claim": "wrong"` in its scored block, policy v24): the kernel is
then asked for `n ≤ numWrong graph w task` (SpecWrong.lean) where a proof of correct inputs is asked for
`n ≤ numCorrect graph w task`, and the count of the service's run is a number of inputs the network answers
wrongly. This example shows the statement and nothing else: its checker counts no input, on a network that
answers every input correctly. How a wrong answer is established is the proof's own work; `wrong_of_output` and
`wrong_of_singleOk_false` (SpecWrong.lean) are where it ends.
-/

namespace Candidate.Max2TinyWrong

open CompactCheck Protected.N_max2_tiny_v8_s0

/-- The checker: no input is counted. -/
def D : Checker := fun I => pure I.nzero

theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numWrong graph w task := by
  intro w c n cost h
  have h' : (pure Interp.counting.nzero : CostM Nat).run ⟨w, c⟩ [] = some (n, cost) := h
  simp only [CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h'
  have h0 : n = 0 := h'.1.symm
  omega

end Candidate.Max2TinyWrong
