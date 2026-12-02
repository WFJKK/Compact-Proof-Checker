import CompactCheck.NormalTable
import CompactCheck.CellRuleDef

/-!
# The test of a network's table of cut-point bounds

A network on real inputs carries rational bounds of the cut points between its bins in its weights
(`bin_lo`, `bin_hi`; `binTables`). `quantileBoundsOk K w` runs the exact-arithmetic test of `NormalTable.lean`
on them. `SpecReal.lean` proves that weights that pass it hold a right table (`quantileBounds_of_ok`), and the
acceptance service runs it, compiled, on the weights of every network on real inputs it is given
(`acceptcheck protected`). It is kept apart from `SpecReal.lean`, whose measure theory the service's own
program does not need.
-/

namespace CompactCheck

/-- The test that the weights hold a right table of bounds of the cut points of `K` bins
    (`Normal.tableOk`, on the tensors `bin_lo` and `bin_hi`). -/
def quantileBoundsOk (K : Nat) (w : Weights Rat) : Bool :=
  match binTables w with
  | some t => Normal.tableOk K t.1 t.2
  | none => false

end CompactCheck
