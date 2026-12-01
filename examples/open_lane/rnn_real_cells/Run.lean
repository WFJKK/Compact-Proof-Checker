import Candidate.RnnRealCells

/-! What `scripts/test_real_inputs.py` reads: the table test on the network's weights, the count and the bill
of the supplied rule on the sample cells, each cell's verdict, and the axioms of `D_sound`. -/

open CompactCheck RealNet Candidate.RnnRealCells

def verdicts : List Nat := cells.map fun c =>
  match (CostM.rcell graph task c).run ⟨weights, #[]⟩ [] with
  | some (b, _) => if b then 1 else 0
  | none => 2

#eval IO.println s!"table {quantileBoundsOk task.bins weights}"
#eval IO.println s!"billed {CostM.billed (countCells Interp.counting graph task cells) ⟨weights, #[]⟩}"
#eval IO.println s!"verdicts {verdicts}"
#print axioms D_sound
