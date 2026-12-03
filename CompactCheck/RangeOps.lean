import CompactCheck.CountedOps

/-!
# Ranges in the counted language

Often all that is known of a number `x` is a lower and an upper bound, `lo ≤ x ≤ hi`. Such a pair `(lo, hi)`
is a range. The functions below compute with ranges in the counted language: the range of a sum from the
ranges of its two terms, the range of a product with a number, and so on.

Each is written for every interpreter `I : Interp` from the interface's own operations (`I.add`,
`I.muladd`, `I.min`, `I.max`, ...), so it is charged what those are charged, and a checker may call it. The
number of operations is in each docstring. What each returns under the counting interpreter, and that the
result is a right range for real numbers, is in `Ranges.lean`.

Nothing here is about a network: these are rules of arithmetic, the same for any numbers.

This file uses only core Lean.
-/

namespace CompactCheck

namespace Interp

variable (I : Interp)

/-- A number as a range: both ends are the number. Free. -/
def rpoint (v : I.V) : I.V × I.V := (v, v)

/-- `x + y`: the sums of the lower ends and of the upper ends. 2 operations. -/
def radd (cat : String) (a b : I.V × I.V) : I.M (I.V × I.V) := do
  let lo ← I.add cat a.1 b.1
  let hi ← I.add cat a.2 b.2
  pure (lo, hi)

/-- `x - y`: lower end minus upper end, and upper end minus lower end. 2 operations. -/
def rsub (cat : String) (a b : I.V × I.V) : I.M (I.V × I.V) := do
  let lo ← I.sub cat a.1 b.2
  let hi ← I.sub cat a.2 b.1
  pure (lo, hi)

/-- `-x`: the two ends negated and swapped. 2 operations. -/
def rneg (cat : String) (a : I.V × I.V) : I.M (I.V × I.V) := do
  let lo ← I.neg cat a.2
  let hi ← I.neg cat a.1
  pure (lo, hi)

/-- `w * x` for a number `w` of either sign: the smaller and the larger of `w * lo` and `w * hi`.
    4 operations. -/
def rscale (cat : String) (w : I.V) (a : I.V × I.V) : I.M (I.V × I.V) := do
  let p ← I.muladd cat I.zero w a.1
  let q ← I.muladd cat I.zero w a.2
  let lo ← I.min cat p q
  let hi ← I.max cat p q
  pure (lo, hi)

/-- `z + w * x` for a number `w`: `rscale`, then `radd`. 6 operations. -/
def rmuladd (cat : String) (acc : I.V × I.V) (w : I.V) (a : I.V × I.V) : I.M (I.V × I.V) := do
  let s ← I.rscale cat w a
  I.radd cat acc s

/-- `x * y` for two ranges: the smallest and the largest of the four products of their ends.
    10 operations. -/
def rmul (cat : String) (a b : I.V × I.V) : I.M (I.V × I.V) := do
  let p1 ← I.muladd cat I.zero a.1 b.1
  let p2 ← I.muladd cat I.zero a.1 b.2
  let p3 ← I.muladd cat I.zero a.2 b.1
  let p4 ← I.muladd cat I.zero a.2 b.2
  let m1 ← I.min cat p1 p2
  let m2 ← I.min cat p3 p4
  let lo ← I.min cat m1 m2
  let n1 ← I.max cat p1 p2
  let n2 ← I.max cat p3 p4
  let hi ← I.max cat n1 n2
  pure (lo, hi)

/-- `max x y`: the larger of the lower ends and the larger of the upper ends. 2 operations. -/
def rmax (cat : String) (a b : I.V × I.V) : I.M (I.V × I.V) := do
  let lo ← I.max cat a.1 b.1
  let hi ← I.max cat a.2 b.2
  pure (lo, hi)

/-- `min x y`: the smaller of the lower ends and the smaller of the upper ends. 2 operations. -/
def rmin (cat : String) (a b : I.V × I.V) : I.M (I.V × I.V) := do
  let lo ← I.min cat a.1 b.1
  let hi ← I.min cat a.2 b.2
  pure (lo, hi)

/-- `max x 0` (the ReLU): each end, or zero if the end is negative. 2 operations. -/
def rrelu (cat : String) (a : I.V × I.V) : I.M (I.V × I.V) := do
  let lo ← I.max cat a.1 I.zero
  let hi ← I.max cat a.2 I.zero
  pure (lo, hi)

/-- `exp x`: the lower bound of `exp` at the lower end and its upper bound at the upper end. 6 operations
    (`I.exp` twice); fails where `I.exp` fails. -/
def rexp (cat : String) (a : I.V × I.V) : I.M (I.V × I.V) := do
  let l ← I.exp cat a.1
  let h ← I.exp cat a.2
  pure (l.1, h.2)

/-- Is every number of `a` below every number of `b`? The upper end of `a` against the lower end of `b`.
    1 operation. -/
def rlt (cat : String) (a b : I.V × I.V) : I.M I.B := I.lt cat a.2 b.1

/-- Is every number of `a` at most every number of `b`? 1 operation. -/
def rle (cat : String) (a b : I.V × I.V) : I.M I.B := I.le cat a.2 b.1

end Interp

end CompactCheck
