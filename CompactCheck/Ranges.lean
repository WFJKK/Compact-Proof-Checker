import Mathlib.Tactic.Linarith
import CompactCheck.RangeOps
import CompactCheck.ExpSound

/-!
# Ranges: computing with numbers known only by a lower and an upper bound

A range is a pair `(lo, hi)` of rational numbers, and a real number `x` is in it when `lo ≤ x ≤ hi`
(`InRange`). If `x` is in `a` and `y` is in `b`, then

    x + y      is in   (a.lo + b.lo, a.hi + b.hi)
    x - y      is in   (a.lo - b.hi, a.hi - b.lo)
    w * x      is in   (min (w * a.lo) (w * a.hi), max (w * a.lo) (w * a.hi))     for a number w
    max x 0    is in   (max a.lo 0, max a.hi 0)

and so on: `Ranges.add`, `Ranges.sub`, `Ranges.scale`, `Ranges.relu`, ... below, each with the theorem that
it is right (`InRange.add`, ...). Carrying a range for every number of a computation in this way gives a
range for its result, whatever the numbers inside the ranges are.

`RangeOps.lean` has the same rules as counted computations (`I.radd`, `I.rsub`, `I.rscale`, `I.rrelu`, ...).
The last part of this file says what each of them returns and is charged under the counting interpreter.

Nothing here is about a network: these are rules of arithmetic, the same for any numbers.
-/

namespace CompactCheck

/-- The real number `x` lies in the range `a`: between its two ends. -/
def InRange (a : ℚ × ℚ) (x : ℝ) : Prop := (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)

/-! ## The rules -/

namespace Ranges

/-- The range of `x + y`. -/
def add (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 + b.1, a.2 + b.2)

/-- The range of `x - y`. -/
def sub (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 - b.2, a.2 - b.1)

/-- The range of `-x`. -/
def neg (a : ℚ × ℚ) : ℚ × ℚ := (-a.2, -a.1)

/-- The range of `w * x` for a number `w` of either sign. -/
def scale (w : ℚ) (a : ℚ × ℚ) : ℚ × ℚ := (min (w * a.1) (w * a.2), max (w * a.1) (w * a.2))

/-- The range of `x * y`: the smallest and the largest of the four products of ends. -/
def mul (a b : ℚ × ℚ) : ℚ × ℚ :=
  (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)),
    max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)))

/-- The range of `max x y`. -/
def maxOf (a b : ℚ × ℚ) : ℚ × ℚ := (max a.1 b.1, max a.2 b.2)

/-- The range of `min x y`. -/
def minOf (a b : ℚ × ℚ) : ℚ × ℚ := (min a.1 b.1, min a.2 b.2)

/-- The range of `max x 0`, the ReLU. -/
def relu (a : ℚ × ℚ) : ℚ × ℚ := (max a.1 0, max a.2 0)

end Ranges

/-! ## The rules are right -/

/-- A real number between two others, times a number `w` of either sign, is between the two products. -/
theorem mul_between {l u x : ℝ} (w : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    min (w * l) (w * u) ≤ w * x ∧ w * x ≤ max (w * l) (w * u) := by
  rcases le_total 0 w with hw | hw
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hl hw),
      le_max_of_le_right (mul_le_mul_of_nonneg_left hu hw)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hu hw),
      le_max_of_le_left (mul_le_mul_of_nonpos_left hl hw)⟩

namespace InRange

variable {a b : ℚ × ℚ} {x y : ℝ}

/-- A rational number is in the range whose two ends it is. -/
theorem point (q : ℚ) : InRange (q, q) (q : ℝ) := ⟨le_refl _, le_refl _⟩

/-- A wider range holds what a narrower one holds. -/
theorem mono (hx : InRange a x) (h1 : b.1 ≤ a.1) (h2 : a.2 ≤ b.2) : InRange b x :=
  ⟨le_trans (by exact_mod_cast h1) hx.1, le_trans hx.2 (by exact_mod_cast h2)⟩

theorem add (hx : InRange a x) (hy : InRange b y) : InRange (Ranges.add a b) (x + y) := by
  constructor <;> simp only [Ranges.add, Rat.cast_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem sub (hx : InRange a x) (hy : InRange b y) : InRange (Ranges.sub a b) (x - y) := by
  constructor <;> simp only [Ranges.sub, Rat.cast_sub] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem neg (hx : InRange a x) : InRange (Ranges.neg a) (-x) := by
  constructor <;> simp only [Ranges.neg, Rat.cast_neg] <;> linarith [hx.1, hx.2]

theorem scale (w : ℚ) (hx : InRange a x) : InRange (Ranges.scale w a) ((w : ℝ) * x) := by
  have h := mul_between (w : ℝ) hx.1 hx.2
  constructor <;> simp only [Ranges.scale, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  · exact h.1
  · exact h.2

theorem mul (hx : InRange a x) (hy : InRange b y) : InRange (Ranges.mul a b) (x * y) := by
  have h := mul_between y hx.1 hx.2
  have h1 := mul_between (a.1 : ℝ) hy.1 hy.2
  have h2 := mul_between (a.2 : ℝ) hy.1 hy.2
  rw [mul_comm y x, mul_comm y (a.1 : ℝ), mul_comm y (a.2 : ℝ)] at h
  constructor <;> simp only [Ranges.mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  · exact le_trans (min_le_min h1.1 h2.1) h.1
  · exact le_trans h.2 (max_le_max h1.2 h2.2)

theorem maxOf (hx : InRange a x) (hy : InRange b y) : InRange (Ranges.maxOf a b) (max x y) := by
  constructor <;> simp only [Ranges.maxOf, Rat.cast_max]
  · exact max_le_max hx.1 hy.1
  · exact max_le_max hx.2 hy.2

theorem minOf (hx : InRange a x) (hy : InRange b y) : InRange (Ranges.minOf a b) (min x y) := by
  constructor <;> simp only [Ranges.minOf, Rat.cast_min]
  · exact min_le_min hx.1 hy.1
  · exact min_le_min hx.2 hy.2

theorem relu (hx : InRange a x) : InRange (Ranges.relu a) (max x 0) := by
  constructor <;> simp only [Ranges.relu, Rat.cast_max, Rat.cast_zero]
  · exact max_le_max hx.1 (le_refl _)
  · exact max_le_max hx.2 (le_refl _)

/-- `exp x`, from the bounds of `exp` at the two ends (`expInterval`, which is what `I.exp` returns). -/
theorem exp {l h : ℚ × ℚ} (hx : InRange a x) (h1 : expInterval a.1 = some l)
    (h2 : expInterval a.2 = some h) : InRange (l.1, h.2) (Real.exp x) :=
  ⟨le_trans (expInterval_spec (lo := l.1) (hi := l.2) h1).1 (Real.exp_le_exp.mpr hx.1),
    le_trans (Real.exp_le_exp.mpr hx.2) (expInterval_spec (lo := h.1) (hi := h.2) h2).2⟩

/-- Every number of `a` is below every number of `b` when the upper end of `a` is below the lower end of
    `b`. -/
theorem lt_of_lt (hx : InRange a x) (hy : InRange b y) (h : a.2 < b.1) : x < y :=
  lt_of_le_of_lt hx.2 (lt_of_lt_of_le (by exact_mod_cast h) hy.1)

theorem le_of_le (hx : InRange a x) (hy : InRange b y) (h : a.2 ≤ b.1) : x ≤ y :=
  le_trans hx.2 (le_trans (by exact_mod_cast h) hy.1)

end InRange

/-! ## The counted computations of `RangeOps.lean` under the counting interpreter

`Ranges.ofQ` reads the two ends of a range of the counting interpreter as rational numbers. Each equation
says what a counted computation returns and what it adds to the bill. With the rules above: if `x` is in
`Ranges.ofQ a` and `y` is in `Ranges.ofQ b`, and `(Interp.counting.radd cat a b).run env c = some (r, c')`,
then `x + y` is in `Ranges.ofQ r`. -/

namespace Ranges

/-- The two ends of a range of the counting interpreter, as rational numbers. -/
def ofQ (a : Q × Q) : ℚ × ℚ := (a.1.val, a.2.val)

/-- A range of rational numbers as a range of the counting interpreter. -/
def toQ (a : ℚ × ℚ) : Q × Q := (⟨a.1⟩, ⟨a.2⟩)

@[simp] theorem ofQ_toQ (a : ℚ × ℚ) : ofQ (toQ a) = a := rfl

@[simp] theorem ofQ_rpoint (v : Q) : ofQ (Interp.counting.rpoint v) = (v.val, v.val) := rfl

end Ranges

namespace Interp

open Ranges

theorem counting_radd_run (cat : String) (a b : Q × Q) (env : Env) (c : Cost) :
    (counting.radd cat a b).run env c =
      some (toQ (Ranges.add (ofQ a) (ofQ b)), (c.add cat 1).add cat 1) := rfl

theorem counting_rsub_run (cat : String) (a b : Q × Q) (env : Env) (c : Cost) :
    (counting.rsub cat a b).run env c =
      some (toQ (Ranges.sub (ofQ a) (ofQ b)), (c.add cat 1).add cat 1) := rfl

theorem counting_rneg_run (cat : String) (a : Q × Q) (env : Env) (c : Cost) :
    (counting.rneg cat a).run env c = some (toQ (Ranges.neg (ofQ a)), (c.add cat 1).add cat 1) := rfl

theorem counting_rscale_run (cat : String) (w : Q) (a : Q × Q) (env : Env) (c : Cost) :
    (counting.rscale cat w a).run env c =
      some (toQ (Ranges.scale w.val (ofQ a)), (((c.add cat 1).add cat 1).add cat 1).add cat 1) := by
  have h : (counting.rscale cat w a).run env c =
      some ((Q.mk (Min.min (0 + w.val * a.1.val) (0 + w.val * a.2.val)),
        Q.mk (Max.max (0 + w.val * a.1.val) (0 + w.val * a.2.val))),
        (((c.add cat 1).add cat 1).add cat 1).add cat 1) := rfl
  rw [h]
  simp only [zero_add, Ranges.scale, toQ, ofQ]

theorem counting_rmuladd_run (cat : String) (acc : Q × Q) (w : Q) (a : Q × Q) (env : Env) (c : Cost) :
    (counting.rmuladd cat acc w a).run env c =
      some (toQ (Ranges.add (ofQ acc) (Ranges.scale w.val (ofQ a))),
        (((((c.add cat 1).add cat 1).add cat 1).add cat 1).add cat 1).add cat 1) := by
  have h : (counting.rmuladd cat acc w a).run env c =
      (match (counting.rscale cat w a).run env c with
        | some (s, c1) => (counting.radd cat acc s).run env c1
        | none => none) := rfl
  rw [h, counting_rscale_run]
  rfl

theorem counting_rmul_run (cat : String) (a b : Q × Q) (env : Env) (c : Cost) :
    (counting.rmul cat a b).run env c =
      some (toQ (Ranges.mul (ofQ a) (ofQ b)),
        (((((((((c.add cat 1).add cat 1).add cat 1).add cat 1).add cat 1).add cat 1).add cat 1).add cat
          1).add cat 1).add cat 1) := by
  have h : (counting.rmul cat a b).run env c =
      some ((Q.mk (Min.min (Min.min (0 + a.1.val * b.1.val) (0 + a.1.val * b.2.val))
          (Min.min (0 + a.2.val * b.1.val) (0 + a.2.val * b.2.val))),
        Q.mk (Max.max (Max.max (0 + a.1.val * b.1.val) (0 + a.1.val * b.2.val))
          (Max.max (0 + a.2.val * b.1.val) (0 + a.2.val * b.2.val)))),
        (((((((((c.add cat 1).add cat 1).add cat 1).add cat 1).add cat 1).add cat 1).add cat 1).add cat
          1).add cat 1).add cat 1) := rfl
  rw [h]
  simp only [zero_add, Ranges.mul, toQ, ofQ]

theorem counting_rmax_run (cat : String) (a b : Q × Q) (env : Env) (c : Cost) :
    (counting.rmax cat a b).run env c =
      some (toQ (Ranges.maxOf (ofQ a) (ofQ b)), (c.add cat 1).add cat 1) := rfl

theorem counting_rmin_run (cat : String) (a b : Q × Q) (env : Env) (c : Cost) :
    (counting.rmin cat a b).run env c =
      some (toQ (Ranges.minOf (ofQ a) (ofQ b)), (c.add cat 1).add cat 1) := rfl

theorem counting_rrelu_run (cat : String) (a : Q × Q) (env : Env) (c : Cost) :
    (counting.rrelu cat a).run env c = some (toQ (Ranges.relu (ofQ a)), (c.add cat 1).add cat 1) := rfl

theorem counting_rlt_run (cat : String) (a b : Q × Q) (env : Env) (c : Cost) :
    (counting.rlt cat a b).run env c = some (decide (a.2.val < b.1.val), c.add cat 1) := rfl

theorem counting_rle_run (cat : String) (a b : Q × Q) (env : Env) (c : Cost) :
    (counting.rle cat a b).run env c = some (decide (a.2.val ≤ b.1.val), c.add cat 1) := rfl

/-- A run of `rexp` that returns: `exp` had bounds at both ends (`expInterval`), the result is the lower
    bound at the lower end and the upper bound at the upper end, and the bill grew by 3 twice. With
    `InRange.exp`: `exp x` is in `ofQ r` for every `x` in `ofQ a`. -/
theorem counting_rexp_spec {cat : String} {a r : Q × Q} {env : Env} {c c' : Cost}
    (h : (counting.rexp cat a).run env c = some (r, c')) :
    ∃ l u : ℚ × ℚ, expInterval a.1.val = some l ∧ expInterval a.2.val = some u ∧
      ofQ r = (l.1, u.2) ∧ c' = (c.add cat 3).add cat 3 := by
  simp only [rexp, counting_bind, counting_pure, CostM.run_bind, CostM.run_pure, CostM.qexp] at h
  cases h1 : expInterval a.1.val with
  | none => simp [h1] at h
  | some l =>
    cases h2 : expInterval a.2.val with
    | none => simp [h1, h2] at h
    | some u =>
      simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨l, u, rfl, rfl, rfl, rfl⟩

end Interp

end CompactCheck
