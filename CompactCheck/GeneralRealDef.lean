import CompactCheck.General

/-!
# The rule for a box of real inputs (the computation)

The general checker's interval arithmetic, started from a box of real inputs instead of one-hot tokens.
`GeneralReal.lean` proves it right.

This file uses only core Lean.
-/

namespace CompactCheck

/-- The interval tensor of a box of real inputs: position `i` lies between `lo[i]` and `hi[i]`. `none`
    unless there are as many lower as upper bounds and all are dyadic. -/
def boxDT (lo hi : Array Rat) : Option DT :=
  if lo.size = hi.size then
    (DT.ofRat ⟨[lo.size + hi.size], lo ++ hi⟩).map fun v =>
      ⟨[1, lo.size, 1], (Array.range lo.size).map fun i => mget v.lo i,
        (Array.range lo.size).map fun i => mget v.lo (lo.size + i), v.e, false⟩
  else none

/-- The rule for a box of real inputs: the general checker's interval arithmetic from the box through the
    network, and the margin test for the output `l`. `some true` when the lower bound of logit `l` is above
    the upper bound of every other logit; `none` where the checker cannot follow the network. -/
def realBox (g : Graph) (dw : DWeights) (lo hi : Array Rat) (l : Nat) : Option Bool := do
  let u ← boxDT lo hi
  let out ← gevalGraph g dw (.dt u)
  marginTest out l

end CompactCheck
