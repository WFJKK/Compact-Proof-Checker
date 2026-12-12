import CompactCheck.LM.ExpP
import CompactCheck.LM.Model

/-!
# Intervals in fixed point, for language models

An `IV F` is either nothing known (`top`) or an interval `[lo, hi] / 2^F` with integer ends: a
fixed-point interval at precision `F` (64 bits by default; deep models need more, since rounding
errors grow layer by layer). Every operation of `LMNum` is computed so that the result encloses
the real result whenever the arguments enclose the real arguments (`LM/IVSound.lean`):

* sums and negations are exact;
* a product takes the smallest and largest of the four corner products, exactly, and rounds them
  outwards to `2^-F`; a dot product adds the corners exactly and rounds once at the end;
* `exp` uses `expBoundsPartsP` (`LM/ExpP.lean`) at precision `F` (up to 4096 bits);
  `tanh x = 1 - 2 / (exp (2x) + 1)` grows with `exp (2x)`;
* `1 / √x` uses `Nat.sqrt` at `2^-2F`; a quotient takes the four corners when the divisor is
  positive;
* `log` takes candidate ends from a float, moved outwards by `2^-36`, and keeps them only if `exp`
  confirms them: `exp lo ≤ x` and `x ≤ exp hi`. Otherwise, and wherever a divisor or the
  argument of `log` or `1 / √` may be zero or negative, the result is `top`.

Nothing here needs the floats to be right: they only propose numbers that `exp` then checks.

This file uses only core Lean.
-/

namespace CompactCheck.LM

/-- The default precision, in bits. -/
def lmPrec : Nat := 64

/-- `2^F`, the number 1 at precision `F`. -/
def unit (F : Nat) : Int := 2 ^ F

/-- A fixed-point interval at precision `F`: `some (lo, hi)` for `[lo / 2^F, hi / 2^F]`, `none`
    for nothing known. -/
structure IV (F : Nat) where
  val : Option (Int × Int)

namespace IV

variable {F : Nat}

/-- Nothing known. -/
def top : IV F := ⟨none⟩

/-- `[lo, hi] / 2^F`. -/
def iv (lo hi : Int) : IV F := ⟨some (lo, hi)⟩

/-- `⌊a / 2^F⌋`. -/
def fl (F : Nat) (a : Int) : Int := a / unit F

/-- `⌈a / 2^F⌉`. -/
def cl (F : Nat) (a : Int) : Int := ceilDiv a (unit F)

def add (a b : IV F) : IV F :=
  match a.val, b.val with
  | some (l₁, h₁), some (l₂, h₂) => iv (l₁ + l₂) (h₁ + h₂)
  | _, _ => top

def neg (a : IV F) : IV F :=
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

def mul (a b : IV F) : IV F :=
  match a.val, b.val with
  | some (l₁, h₁), some (l₂, h₂) =>
    let r := prodRange l₁ h₁ l₂ h₂
    iv (fl F r.1) (cl F r.2)
  | _, _ => top

/-- `q` rounded outwards. -/
def ofRat (q : Rat) : IV F := iv (q.num * unit F / q.den) (ceilDiv (q.num * unit F) q.den)

/-- The corner sums of a dot product, exactly, at `2^-128`; `none` if an entry is `top`. -/
def dotAux : List (IV F) → List (IV F) → Int → Int → Option (Int × Int)
  | a :: as, b :: bs, lo, hi =>
    match a.val, b.val with
    | some (l₁, h₁), some (l₂, h₂) =>
      let r := prodRange l₁ h₁ l₂ h₂
      dotAux as bs (lo + r.1) (hi + r.2)
    | _, _ => none
  | _, _, lo, hi => some (lo, hi)

def dot (a b : List (IV F)) : IV F :=
  match dotAux a b 0 0 with
  | some (lo, hi) => iv (fl F lo) (cl F hi)
  | none => top

def larger (a b : IV F) : IV F :=
  match a.val, b.val with
  | some (l₁, h₁), some (l₂, h₂) => iv (max l₁ l₂) (max h₁ h₂)
  | _, _ => top

/-- Bounds `(L, H)` with `L ≤ exp (a / 2^F) * 2^F ≤ H`, or `none` for arguments of `2^12` or
    more and for precisions above 4096 bits. -/
def expAt (F : Nat) (a : Int) : Option (Int × Int) :=
  if F ≤ 4096 then expBoundsPartsP F (decide (a < 0)) a.natAbs (-(F : Int)) else none

def exp (a : IV F) : IV F :=
  match a.val with
  | some (l, h) =>
    match expAt F l, expAt F h with
    | some (L, _), some (_, H) => iv L H
    | _, _ => top
  | none => top

/-- A guess at `log (a / 2^F)`, at `2^-40`, from a float. Not trusted: `log` checks it. -/
def logGuess (F : Nat) (a : Int) : Int :=
  let x := (Float.log (Float.ofInt a) - Float.ofNat F * Float.log 2) * 1099511627776
  x.floor.toInt64.toInt

/-- `log`, for positive arguments: float guesses moved outwards by `2^-36`, kept if `exp` confirms
    them. -/
def log (a : IV F) : IV F :=
  match a.val with
  | some (l, h) =>
    if l ≤ 0 then top else
    let bl := logGuess F l * 2 ^ (F - 40) - 2 ^ (F - 36)
    let bh := logGuess F h * 2 ^ (F - 40) + 2 ^ (F - 36)
    match expAt F bl, expAt F bh with
    | some (_, H), some (L, _) => if H ≤ l ∧ h ≤ L then iv bl bh else top
    | _, _ => top
  | none => top

/-- `1 / √x` for positive arguments: with `r ≤ √(x 2^2F) < r'`, between `2^2F / r'` and
    `2^2F / r`, at `2^-F`. -/
def rsqrt (a : IV F) : IV F :=
  match a.val with
  | some (l, h) =>
    if l ≤ 0 then top else
    let rl : Int := (Nat.sqrt (l.toNat * (unit F).toNat) : Nat)
    let rh : Int := (Nat.sqrt (h.toNat * (unit F).toNat) + 1 : Nat)
    if rl ≤ 0 then top else iv (unit F * unit F / rh) (ceilDiv (unit F * unit F) rl)
  | none => top

def div (a b : IV F) : IV F :=
  match a.val, b.val with
  | some (l₁, h₁), some (l₂, h₂) =>
    if l₂ ≤ 0 then top else
    iv (min (min (l₁ * unit F / h₂) (l₁ * unit F / l₂))
        (min (h₁ * unit F / h₂) (h₁ * unit F / l₂)))
      (max (max (ceilDiv (l₁ * unit F) h₂) (ceilDiv (l₁ * unit F) l₂))
        (max (ceilDiv (h₁ * unit F) h₂) (ceilDiv (h₁ * unit F) l₂)))
  | _, _ => top

/-- A lower bound on `tanh (a / 2^F) * 2^F`. -/
def tanhLo (F : Nat) (a : Int) : Int :=
  match expAt F (2 * a) with
  | some (L, _) => if 0 ≤ L then unit F - ceilDiv (2 * unit F * unit F) (L + unit F) else -unit F
  | none => -unit F

/-- An upper bound on `tanh (a / 2^F) * 2^F`. -/
def tanhHi (F : Nat) (a : Int) : Int :=
  match expAt F (2 * a) with
  | some (_, H) => if 0 ≤ H then unit F - 2 * unit F * unit F / (H + unit F) else unit F
  | none => unit F

def tanh (a : IV F) : IV F :=
  match a.val with
  | some (l, h) => iv (tanhLo F l) (tanhHi F h)
  | none => top

end IV

instance (F : Nat) : LMNum (IV F) where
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

end CompactCheck.LM
