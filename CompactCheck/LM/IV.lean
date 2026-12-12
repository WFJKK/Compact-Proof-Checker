import CompactCheck.Exp
import CompactCheck.LM.Model

/-!
# Intervals in fixed point, for language models

An `IV` is either nothing known (`top`) or an interval `[lo, hi] / 2^64` with integer ends: a
fixed-point interval. Every operation of `LMNum` is computed so that the result encloses the real
result whenever the arguments enclose the real arguments (`LM/IVSound.lean`):

* sums and negations are exact;
* a product takes the smallest and largest of the four corner products, exactly, and rounds them
  outwards to `2^-64`; a dot product adds the corners exactly and rounds once at the end;
* `exp` uses `expBoundsParts` (`Exp.lean`), rounded outwards; `tanh x = 1 - 2 / (exp (2x) + 1)`
  grows with `exp (2x)`;
* `1 / √x` uses `Nat.sqrt` at `2^-128`; a quotient takes the four corners when the divisor is
  positive;
* `log` takes candidate ends from a float, moved outwards by `2^-36`, and keeps them only if `exp`
  confirms them: `exp lo ≤ x` and `x ≤ exp hi`. Otherwise, and wherever a divisor or the
  argument of `log` or `1 / √` may be zero or negative, the result is `top`.

Nothing here needs the floats to be right: they only propose numbers that `exp` then checks.

This file uses only core Lean.
-/

namespace CompactCheck.LM

/-- The precision: ends are multiples of `2^-lmPrec`. -/
def lmPrec : Nat := 64

/-- `2^lmPrec`, the number 1 at this precision. -/
def unit : Int := 2 ^ lmPrec

/-- A fixed-point interval: `some (lo, hi)` for `[lo / 2^64, hi / 2^64]`, `none` for nothing
    known. -/
structure IV where
  val : Option (Int × Int)

namespace IV

/-- Nothing known. -/
def top : IV := ⟨none⟩

/-- `[lo, hi] / 2^64`. -/
def iv (lo hi : Int) : IV := ⟨some (lo, hi)⟩

/-- `⌊a / 2^64⌋`. -/
def fl (a : Int) : Int := a / unit

/-- `⌈a / 2^64⌉`. -/
def cl (a : Int) : Int := ceilDiv a unit

def add (a b : IV) : IV :=
  match a.val, b.val with
  | some (l₁, h₁), some (l₂, h₂) => iv (l₁ + l₂) (h₁ + h₂)
  | _, _ => top

def neg (a : IV) : IV :=
  match a.val with
  | some (l, h) => iv (-h) (-l)
  | none => top

/-- The smallest and the largest of the corner products `l₁ l₂, l₁ h₂, h₁ l₂, h₁ h₂`, exactly
    (two products when the first interval is a point, as a weight is). -/
def prodRange (l₁ h₁ l₂ h₂ : Int) : Int × Int :=
  if l₁ = h₁ then
    let p := l₁ * l₂
    let q := l₁ * h₂
    (min p q, max p q)
  else
    let p₁ := l₁ * l₂
    let p₂ := l₁ * h₂
    let p₃ := h₁ * l₂
    let p₄ := h₁ * h₂
    (min (min p₁ p₂) (min p₃ p₄), max (max p₁ p₂) (max p₃ p₄))

def mul (a b : IV) : IV :=
  match a.val, b.val with
  | some (l₁, h₁), some (l₂, h₂) =>
    let r := prodRange l₁ h₁ l₂ h₂
    iv (fl r.1) (cl r.2)
  | _, _ => top

/-- `q` rounded outwards. -/
def ofRat (q : Rat) : IV := iv (q.num * unit / q.den) (ceilDiv (q.num * unit) q.den)

/-- The corner sums of a dot product, exactly, at `2^-128`; `none` if an entry is `top`. -/
def dotAux : List IV → List IV → Int → Int → Option (Int × Int)
  | a :: as, b :: bs, lo, hi =>
    match a.val, b.val with
    | some (l₁, h₁), some (l₂, h₂) =>
      let r := prodRange l₁ h₁ l₂ h₂
      dotAux as bs (lo + r.1) (hi + r.2)
    | _, _ => none
  | _, _, lo, hi => some (lo, hi)

def dot (a b : List IV) : IV :=
  match dotAux a b 0 0 with
  | some (lo, hi) => iv (fl lo) (cl hi)
  | none => top

def larger (a b : IV) : IV :=
  match a.val, b.val with
  | some (l₁, h₁), some (l₂, h₂) => iv (max l₁ l₂) (max h₁ h₂)
  | _, _ => top

/-- Bounds `(L, H)` with `L ≤ exp (a / 2^64) * 2^64 ≤ H`, or `none` for arguments of `2^12` or
    more. -/
def expAt (a : Int) : Option (Int × Int) :=
  (expBoundsParts (decide (a < 0)) a.natAbs (-(lmPrec : Int))).map fun r =>
    (r.1 / 2 ^ (expPrecision - lmPrec), ceilDiv r.2 (2 ^ (expPrecision - lmPrec)))

def exp (a : IV) : IV :=
  match a.val with
  | some (l, h) =>
    match expAt l, expAt h with
    | some (L, _), some (_, H) => iv L H
    | _, _ => top
  | none => top

/-- A guess at `log (a / 2^64)`, at `2^-40`, from a float. Not trusted: `log` checks it. -/
def logGuess (a : Int) : Int :=
  let x := (Float.log (Float.ofInt a) - Float.ofNat lmPrec * Float.log 2) * 1099511627776
  x.floor.toInt64.toInt

/-- `log`, for positive arguments: float guesses moved outwards by `2^-36`, kept if `exp` confirms
    them. -/
def log (a : IV) : IV :=
  match a.val with
  | some (l, h) =>
    if l ≤ 0 then top else
    let bl := logGuess l * 2 ^ (lmPrec - 40) - 2 ^ (lmPrec - 36)
    let bh := logGuess h * 2 ^ (lmPrec - 40) + 2 ^ (lmPrec - 36)
    match expAt bl, expAt bh with
    | some (_, H), some (L, _) => if H ≤ l ∧ h ≤ L then iv bl bh else top
    | _, _ => top
  | none => top

/-- `1 / √x` for positive arguments: with `r ≤ √(x 2^128) < r'`, between `2^128 / r'` and
    `2^128 / r`, at `2^-64`. -/
def rsqrt (a : IV) : IV :=
  match a.val with
  | some (l, h) =>
    if l ≤ 0 then top else
    let rl : Int := (Nat.sqrt (l.toNat * unit.toNat) : Nat)
    let rh : Int := (Nat.sqrt (h.toNat * unit.toNat) + 1 : Nat)
    if rl ≤ 0 then top else iv (unit * unit / rh) (ceilDiv (unit * unit) rl)
  | none => top

def div (a b : IV) : IV :=
  match a.val, b.val with
  | some (l₁, h₁), some (l₂, h₂) =>
    if l₂ ≤ 0 then top else
    iv (min (min (l₁ * unit / h₂) (l₁ * unit / l₂)) (min (h₁ * unit / h₂) (h₁ * unit / l₂)))
      (max (max (ceilDiv (l₁ * unit) h₂) (ceilDiv (l₁ * unit) l₂))
        (max (ceilDiv (h₁ * unit) h₂) (ceilDiv (h₁ * unit) l₂)))
  | _, _ => top

/-- A lower bound on `tanh (a / 2^64) * 2^64`. -/
def tanhLo (a : Int) : Int :=
  match expAt (2 * a) with
  | some (L, _) => if 0 ≤ L then unit - ceilDiv (2 * unit * unit) (L + unit) else -unit
  | none => -unit

/-- An upper bound on `tanh (a / 2^64) * 2^64`. -/
def tanhHi (a : Int) : Int :=
  match expAt (2 * a) with
  | some (_, H) => if 0 ≤ H then unit - 2 * unit * unit / (H + unit) else unit
  | none => unit

def tanh (a : IV) : IV :=
  match a.val with
  | some (l, h) => iv (tanhLo l) (tanhHi h)
  | none => top

/-- `√(2 / π)` at `2^-64`: `14718372293494604904 ≤ √(2/π) 2^64 ≤ 14718372293494604905`. -/
def geluC : IV := iv 14718372293494604904 14718372293494604905

end IV

instance : LMNum IV where
  zero := IV.iv 0 0
  add := IV.add
  mul := IV.mul
  neg := IV.neg
  ofRat := IV.ofRat
  dot := IV.dot
  larger := IV.larger
  exp := IV.exp
  log := IV.log
  rsqrt := IV.rsqrt
  div := IV.div
  tanh := IV.tanh
  geluC := IV.geluC

end CompactCheck.LM
