import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs

/-!
# A test for bounds of the standard normal's quantiles (computable part)

For networks whose inputs are real numbers, each from the standard normal distribution, the input space is
cut into bins of equal probability: with `K` bins the cut points are the quantiles `q_1 < ... < q_{K-1}`,
where the distribution function is `j / K`. They are not rational, so a checker works with rational bounds
`lo_j ≤ q_j ≤ hi_j`. This file is the test that a table of such bounds is right, in exact rational
arithmetic; `Normal.lean` proves that a table passing it does bound the quantiles.

With `G t = ∫ s in 0..t, exp (-s^2 / 2)` the distribution function is `1/2 + G t / sqrt (2 π)`, and for
`0 ≤ t` the partial sums of

    Σ_k (-1)^k t^(2k+1) / (2^k k! (2k+1))

bound `G t` from below (an even number of terms) and from above (an odd number). The test compares squares,
so that `sqrt (2 π)` is never computed: for `0 ≤ p`,

    p ≤ G t / sqrt (2 π)   follows from   0 ≤ t,  0 ≤ L,  2 π p² ≤ L²   with L a lower sum,
    G t / sqrt (2 π) ≤ p   follows from   t ≤ 0,  or  U² ≤ 2 π p²        with U an upper sum,

and π is replaced by a rational bound on the safe side (Mathlib's `Real.pi_gt_d20`, `Real.pi_lt_d20`).
-/

namespace CompactCheck.Normal

/-- Term `k` of the series of `∫ s in 0..t, exp (-s^2 / 2)`. -/
def seriesTerm (t : ℚ) (k : Nat) : ℚ :=
  (-1) ^ k * t ^ (2 * k + 1) / ((2 ^ k * k.factorial * (2 * k + 1) : Nat) : ℚ)

/-- The first `n` terms of the series. -/
def series (t : ℚ) : Nat → ℚ
  | 0 => 0
  | n + 1 => series t n + seriesTerm t n

/-- Rational numbers on either side of π, to 20 decimals. -/
def piLow : ℚ := 314159265358979323846 / 100000000000000000000
def piUp : ℚ := 314159265358979323847 / 100000000000000000000

/-- Half the number of terms the test sums: lower sums have `2 * terms`, upper sums `2 * terms + 1`. -/
def terms : Nat := 20

/-- For `0 ≤ p`: enough for `p ≤ G t / sqrt (2 π)`. -/
def upperOk (t p : ℚ) : Bool :=
  decide (0 ≤ t) && decide (0 ≤ series t (2 * terms)) &&
    decide (2 * piUp * (p * p) ≤ series t (2 * terms) * series t (2 * terms))

/-- For `0 ≤ p`: enough for `G t / sqrt (2 π) ≤ p`. -/
def lowerOk (t p : ℚ) : Bool :=
  decide (t ≤ 0) ||
    decide (series t (2 * terms + 1) * series t (2 * terms + 1) ≤ 2 * piLow * (p * p))

/-- Enough for `lo ≤ q_j ≤ hi`, where `q_j` is the point at which the distribution function is `j / K`:
    the test above with `p = j / K - 1/2`, mirrored when `p` is negative. -/
def entryOk (K j : Nat) (lo hi : ℚ) : Bool :=
  let p : ℚ := (j : ℚ) / (K : ℚ) - 1 / 2
  decide (lo ≤ hi) &&
    (if 0 ≤ p then lowerOk lo p && upperOk hi p else lowerOk (-hi) (-p) && upperOk (-lo) (-p))

/-- The test for a table: `K - 1` lower and `K - 1` upper bounds, entry `i` for the quantile `q_{i+1}`. -/
def tableOk (K : Nat) (lo hi : Array ℚ) : Bool :=
  decide (2 ≤ K) && lo.size == K - 1 && hi.size == K - 1 &&
    (List.range (K - 1)).all fun i => entryOk K (i + 1) (lo.getD i 0) (hi.getD i 0)

end CompactCheck.Normal
