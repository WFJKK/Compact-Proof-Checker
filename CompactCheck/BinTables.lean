import CompactCheck.Network

/-!
# The table of cut-point bounds in the weights

A network on real inputs has its input space cut into bins of equal probability (`Bins.lean`,
`NormalTable.lean`). The cut points between the bins are not rational, so the weights carry rational bounds of
them in two tensors: entry `j - 1` of `bin_lo` is a lower bound of cut point `j`, and entry `j - 1` of `bin_hi`
an upper bound. `binTables` reads the two tensors. A checker reads them as it reads any weight
(`I.weight "bin_lo" i`); `CutPoints.lean` says what the table means for the numbers of a bin.

This file uses only core Lean.
-/

namespace CompactCheck

/-- The weights' table of bounds of the cut points: the tensors `bin_lo` and `bin_hi`. -/
def binTables (w : Weights Rat) : Option (Array Rat × Array Rat) :=
  match List.lookup "bin_lo" w, List.lookup "bin_hi" w with
  | some lo, some hi => some (lo.data, hi.data)
  | _, _ => none

end CompactCheck
