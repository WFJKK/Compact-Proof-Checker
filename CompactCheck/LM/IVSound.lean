import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import CompactCheck.ExpSound
import CompactCheck.LM.IV

/-!
# The intervals enclose the real results

`Encl a x`: the interval `a` contains the real number `x` (or nothing is known). For every
operation of `LM/IV.lean`: if the arguments enclose real numbers, the result encloses the real
operation's result on them (`encl_add`, ..., `encl_geluC`).
-/

namespace CompactCheck.LM

open Real

/-- `a` encloses `x`: `lo ≤ x 2^64 ≤ hi`, or nothing is known. -/
def Encl (a : IV) (x : ℝ) : Prop :=
  match a.val with
  | none => True
  | some (l, h) => (l : ℝ) ≤ x * 2 ^ lmPrec ∧ x * 2 ^ lmPrec ≤ h

namespace IV

theorem encl_top (x : ℝ) : Encl top x := trivial

theorem encl_iv {l h : ℤ} {x : ℝ} :
    Encl (iv l h) x ↔ (l : ℝ) ≤ x * 2 ^ lmPrec ∧ x * 2 ^ lmPrec ≤ h := Iff.rfl

theorem U_pos : (0 : ℝ) < 2 ^ lmPrec := by positivity

theorem unit_pos : (0 : ℤ) < unit := by unfold unit; positivity

theorem unit_cast : ((unit : ℤ) : ℝ) = 2 ^ lmPrec := by simp [unit]

theorem fl_le (a : ℤ) : (fl a : ℝ) ≤ a / 2 ^ lmPrec := by
  have := ediv_le_div (a := a) unit_pos
  rwa [unit_cast] at this

theorem le_cl (a : ℤ) : (a : ℝ) / 2 ^ lmPrec ≤ cl a := by
  have := div_le_ceilDiv (a := a) unit_pos
  rwa [unit_cast] at this

/-! ## Sums, products, constants -/

theorem encl_add {a b : IV} {x y : ℝ} (ha : Encl a x) (hb : Encl b y) :
    Encl (add a b) (x + y) := by
  obtain ⟨_ | ⟨l₁, h₁⟩⟩ := a <;> obtain ⟨_ | ⟨l₂, h₂⟩⟩ := b <;> try exact trivial
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  change Encl (iv (l₁ + l₂) (h₁ + h₂)) (x + y)
  rw [encl_iv]
  push_cast
  constructor <;> nlinarith

theorem encl_neg {a : IV} {x : ℝ} (ha : Encl a x) : Encl (neg a) (-x) := by
  obtain ⟨_ | ⟨l, h⟩⟩ := a
  · exact trivial
  obtain ⟨h1, h2⟩ := ha
  change Encl (iv (-h) (-l)) (-x)
  rw [encl_iv]
  push_cast
  constructor <;> linarith

theorem min_le_mul {a b c x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) : min (a * c) (b * c) ≤ x * c := by
  rcases le_total 0 c with hc | hc
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 hc)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 hc)

theorem mul_le_max {a b c x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) : x * c ≤ max (a * c) (b * c) := by
  rcases le_total 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_right h2 hc).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right h1 hc).trans (le_max_left _ _)

/-- A product of two numbers in intervals lies between the smallest and the largest corner
    product. -/
theorem corners {l₁ h₁ l₂ h₂ X Y : ℝ} (hx1 : l₁ ≤ X) (hx2 : X ≤ h₁) (hy1 : l₂ ≤ Y)
    (hy2 : Y ≤ h₂) :
    min (min (l₁ * l₂) (l₁ * h₂)) (min (h₁ * l₂) (h₁ * h₂)) ≤ X * Y ∧
      X * Y ≤ max (max (l₁ * l₂) (l₁ * h₂)) (max (h₁ * l₂) (h₁ * h₂)) := by
  have e1 : min (l₁ * l₂) (l₁ * h₂) ≤ l₁ * Y := by
    have := min_le_mul (c := l₁) hy1 hy2
    simpa only [mul_comm] using this
  have e2 : min (h₁ * l₂) (h₁ * h₂) ≤ h₁ * Y := by
    have := min_le_mul (c := h₁) hy1 hy2
    simpa only [mul_comm] using this
  have e3 : l₁ * Y ≤ max (l₁ * l₂) (l₁ * h₂) := by
    have := mul_le_max (c := l₁) hy1 hy2
    simpa only [mul_comm] using this
  have e4 : h₁ * Y ≤ max (h₁ * l₂) (h₁ * h₂) := by
    have := mul_le_max (c := h₁) hy1 hy2
    simpa only [mul_comm] using this
  exact ⟨(min_le_min e1 e2).trans (min_le_mul hx1 hx2),
    (mul_le_max hx1 hx2).trans (max_le_max e3 e4)⟩

theorem prodRange_spec {l₁ h₁ l₂ h₂ : ℤ} {X Y : ℝ} (hx1 : (l₁ : ℝ) ≤ X) (hx2 : X ≤ h₁)
    (hy1 : (l₂ : ℝ) ≤ Y) (hy2 : Y ≤ h₂) :
    ((prodRange l₁ h₁ l₂ h₂).1 : ℝ) ≤ X * Y ∧ X * Y ≤ (prodRange l₁ h₁ l₂ h₂).2 := by
  unfold prodRange
  split_ifs with h
  · subst h
    have hX : X = l₁ := le_antisymm hx2 hx1
    subst hX
    push_cast
    constructor
    · have := min_le_mul (c := (l₁ : ℝ)) hy1 hy2
      simpa only [mul_comm] using this
    · have := mul_le_max (c := (l₁ : ℝ)) hy1 hy2
      simpa only [mul_comm] using this
  · push_cast
    exact corners hx1 hx2 hy1 hy2

theorem encl_mul {a b : IV} {x y : ℝ} (ha : Encl a x) (hb : Encl b y) :
    Encl (mul a b) (x * y) := by
  obtain ⟨_ | ⟨l₁, h₁⟩⟩ := a <;> obtain ⟨_ | ⟨l₂, h₂⟩⟩ := b <;> try exact trivial
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  change Encl (iv (fl (prodRange l₁ h₁ l₂ h₂).1) (cl (prodRange l₁ h₁ l₂ h₂).2)) (x * y)
  rw [encl_iv]
  have hP := prodRange_spec ha1 ha2 hb1 hb2
  have hU := U_pos
  have e : x * 2 ^ lmPrec * (y * 2 ^ lmPrec) / 2 ^ lmPrec = x * y * 2 ^ lmPrec := by
    field_simp
  constructor
  · calc (fl (prodRange l₁ h₁ l₂ h₂).1 : ℝ) ≤ ((prodRange l₁ h₁ l₂ h₂).1 : ℝ) / 2 ^ lmPrec :=
          fl_le _
      _ ≤ x * 2 ^ lmPrec * (y * 2 ^ lmPrec) / 2 ^ lmPrec :=
          div_le_div_of_nonneg_right hP.1 hU.le
      _ = x * y * 2 ^ lmPrec := e
  · calc x * y * 2 ^ lmPrec = x * 2 ^ lmPrec * (y * 2 ^ lmPrec) / 2 ^ lmPrec := e.symm
      _ ≤ ((prodRange l₁ h₁ l₂ h₂).2 : ℝ) / 2 ^ lmPrec := div_le_div_of_nonneg_right hP.2 hU.le
      _ ≤ _ := le_cl _

theorem encl_ofRat (q : ℚ) : Encl (ofRat q) (q : ℝ) := by
  change Encl (iv (q.num * unit / q.den) (ceilDiv (q.num * unit) q.den)) (q : ℝ)
  rw [encl_iv]
  have hd : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  have hq : (q : ℝ) * 2 ^ lmPrec = ((q.num * unit : ℤ) : ℝ) / ((q.den : ℤ) : ℝ) := by
    rw [Rat.cast_def]
    push_cast [unit_cast]
    ring
  rw [hq]
  exact ⟨ediv_le_div hd, div_le_ceilDiv hd⟩

theorem dotAux_spec : ∀ {as bs : List IV} {xs ys : List ℝ} {lo hi L H : ℤ},
    List.Forall₂ Encl as xs → List.Forall₂ Encl bs ys → dotAux as bs lo hi = some (L, H) →
    (L : ℝ) ≤ lo + (List.zipWith (· * ·) xs ys).sum * (2 ^ lmPrec * 2 ^ lmPrec) ∧
      (hi : ℝ) + (List.zipWith (· * ·) xs ys).sum * (2 ^ lmPrec * 2 ^ lmPrec) ≤ H
  | [], bs, xs, ys, lo, hi, L, H, hx, _, h => by
    cases hx
    simp only [dotAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | a :: as, [], xs, ys, lo, hi, L, H, hx, hy, h => by
    cases hy
    simp only [dotAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hx
    simp
  | a :: as, b :: bs, xs, ys, lo, hi, L, H, hx, hy, h => by
    cases hx with
    | cons hax hxs =>
    cases hy with
    | cons hby hys =>
    rename_i x xs' y ys'
    obtain ⟨_ | ⟨l₁, h₁⟩⟩ := a <;> obtain ⟨_ | ⟨l₂, h₂⟩⟩ := b <;>
      simp only [dotAux, reduceCtorEq] at h
    obtain ⟨ha1, ha2⟩ := hax
    obtain ⟨hb1, hb2⟩ := hby
    have hP := prodRange_spec ha1 ha2 hb1 hb2
    have ih := dotAux_spec hxs hys h
    simp only [List.zipWith_cons_cons, List.sum_cons]
    push_cast at ih
    constructor <;> nlinarith [ih.1, ih.2, hP.1, hP.2]

theorem encl_dot {as bs : List IV} {xs ys : List ℝ} (ha : List.Forall₂ Encl as xs)
    (hb : List.Forall₂ Encl bs ys) : Encl (dot as bs) (List.zipWith (· * ·) xs ys).sum := by
  unfold dot
  rcases h : dotAux as bs 0 0 with _ | ⟨L, H⟩
  · exact trivial
  obtain ⟨h1, h2⟩ := dotAux_spec ha hb h
  simp only [Int.cast_zero, zero_add] at h1 h2
  change Encl (iv (fl L) (cl H)) _
  rw [encl_iv]
  have hU := U_pos
  set S := (List.zipWith (· * ·) xs ys).sum
  have e : S * (2 ^ lmPrec * 2 ^ lmPrec) / 2 ^ lmPrec = S * 2 ^ lmPrec := by field_simp
  constructor
  · calc (fl L : ℝ) ≤ (L : ℝ) / 2 ^ lmPrec := fl_le _
      _ ≤ S * (2 ^ lmPrec * 2 ^ lmPrec) / 2 ^ lmPrec := div_le_div_of_nonneg_right h1 hU.le
      _ = S * 2 ^ lmPrec := e
  · calc S * 2 ^ lmPrec = S * (2 ^ lmPrec * 2 ^ lmPrec) / 2 ^ lmPrec := e.symm
      _ ≤ (H : ℝ) / 2 ^ lmPrec := div_le_div_of_nonneg_right h2 hU.le
      _ ≤ _ := le_cl _

theorem encl_larger {a b : IV} {x y : ℝ} (ha : Encl a x) (hb : Encl b y) :
    Encl (larger a b) (max x y) := by
  obtain ⟨_ | ⟨l₁, h₁⟩⟩ := a <;> obtain ⟨_ | ⟨l₂, h₂⟩⟩ := b <;> try exact trivial
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  change Encl (iv (max l₁ l₂) (max h₁ h₂)) (max x y)
  rw [encl_iv, max_mul_of_nonneg _ _ U_pos.le]
  push_cast
  exact ⟨max_le_max ha1 hb1, max_le_max ha2 hb2⟩

/-! ## The exponential and the logarithm -/

theorem expAt_spec {a L H : ℤ} (h : expAt a = some (L, H)) :
    (L : ℝ) ≤ Real.exp (a / 2 ^ lmPrec) * 2 ^ lmPrec ∧
      Real.exp (a / 2 ^ lmPrec) * 2 ^ lmPrec ≤ H := by
  unfold expAt at h
  obtain ⟨r, hr, hLH⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨L', H'⟩ := r
  simp only [Prod.mk.injEq] at hLH
  obtain ⟨rfl, rfl⟩ := hLH
  have hb := expBoundsParts_spec hr
  have harg : ((if decide (a < 0) = true then -1 else 1 : ℝ)) *
      (((a.natAbs : ℕ) : ℝ) * (2 : ℝ) ^ (-(lmPrec : ℤ))) = (a : ℝ) / 2 ^ lmPrec := by
    rw [Nat.cast_natAbs, zpow_neg, zpow_natCast]
    by_cases ha : a < 0
    · simp only [ha, decide_true, ↓reduceIte]
      rw [Int.cast_abs, abs_of_neg (by exact_mod_cast ha)]
      ring
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [Int.cast_abs, abs_of_nonneg (by exact_mod_cast (not_lt.mp ha))]
      ring
  rw [harg] at hb
  have h56 : (0 : ℤ) < 2 ^ (expPrecision - lmPrec) := by positivity
  have e : (2 : ℝ) ^ expPrecision = 2 ^ (expPrecision - lmPrec) * 2 ^ lmPrec := by
    rw [← pow_add]
    norm_num [expPrecision, lmPrec]
  have hc : (((2 : ℤ) ^ (expPrecision - lmPrec) : ℤ) : ℝ) = 2 ^ (expPrecision - lmPrec) := by
    push_cast; rfl
  have hpos : (0 : ℝ) < 2 ^ (expPrecision - lmPrec) := by positivity
  rw [e] at hb
  constructor
  · calc ((L' / 2 ^ (expPrecision - lmPrec) : ℤ) : ℝ)
        ≤ (L' : ℝ) / (((2 : ℤ) ^ (expPrecision - lmPrec) : ℤ) : ℝ) := ediv_le_div h56
      _ ≤ _ := by
          rw [hc, div_le_iff₀ hpos]
          linarith [hb.1]
  · calc Real.exp (a / 2 ^ lmPrec) * 2 ^ lmPrec
        ≤ (H' : ℝ) / (((2 : ℤ) ^ (expPrecision - lmPrec) : ℤ) : ℝ) := by
          rw [hc, le_div_iff₀ hpos]
          linarith [hb.2]
      _ ≤ _ := div_le_ceilDiv h56

theorem encl_exp {a : IV} {x : ℝ} (ha : Encl a x) : Encl (exp a) (Real.exp x) := by
  obtain ⟨_ | ⟨l, h⟩⟩ := a
  · exact trivial
  obtain ⟨hx1, hx2⟩ := ha
  have hU := U_pos
  have hl : (l : ℝ) / 2 ^ lmPrec ≤ x := by rw [div_le_iff₀ hU]; exact hx1
  have hh : x ≤ (h : ℝ) / 2 ^ lmPrec := by rw [le_div_iff₀ hU]; exact hx2
  change Encl (match expAt l, expAt h with
    | some (L, _), some (_, H) => iv L H
    | _, _ => top) (Real.exp x)
  rcases el : expAt l with _ | ⟨L, H₁⟩ <;> rcases eh : expAt h with _ | ⟨L₂, H⟩ <;>
    try exact trivial
  change Encl (iv L H) (Real.exp x)
  rw [encl_iv]
  have s1 := (expAt_spec el).1
  have s2 := (expAt_spec eh).2
  constructor
  · calc (L : ℝ) ≤ Real.exp ((l : ℝ) / 2 ^ lmPrec) * 2 ^ lmPrec := s1
      _ ≤ Real.exp x * 2 ^ lmPrec := by gcongr
  · calc Real.exp x * 2 ^ lmPrec ≤ Real.exp ((h : ℝ) / 2 ^ lmPrec) * 2 ^ lmPrec := by gcongr
      _ ≤ H := s2

theorem encl_log {a : IV} {x : ℝ} (ha : Encl a x) : Encl (log a) (Real.log x) := by
  obtain ⟨_ | ⟨l, h⟩⟩ := a
  · exact trivial
  obtain ⟨hx1, hx2⟩ := ha
  have hU := U_pos
  unfold log
  simp only
  split_ifs with hl0
  · exact trivial
  have hl : (0 : ℝ) < l := by exact_mod_cast not_le.mp hl0
  have hx : 0 < x := by
    have : 0 < x * 2 ^ lmPrec := lt_of_lt_of_le hl hx1
    exact pos_of_mul_pos_left this hU.le
  split
  · rename_i _ H₁ L₂ _ e1 e2
    split_ifs with hc
    · rw [encl_iv]
      obtain ⟨c1, c2⟩ := hc
      have s1 := (expAt_spec e1).2
      have s2 := (expAt_spec e2).1
      constructor
      · -- exp (bl / 2^64) ≤ x
        set bl := logGuess l * 2 ^ (lmPrec - 40) - 2 ^ (lmPrec - 36)
        have hle : Real.exp ((bl : ℝ) / 2 ^ lmPrec) ≤ x := by
          have : Real.exp ((bl : ℝ) / 2 ^ lmPrec) * 2 ^ lmPrec ≤ x * 2 ^ lmPrec := by
            have : (H₁ : ℝ) ≤ l := by exact_mod_cast c1
            linarith
          exact le_of_mul_le_mul_right this hU
        have := Real.log_le_log (Real.exp_pos _) hle
        rw [Real.log_exp, div_le_iff₀ hU] at this
        exact this
      · set bh := logGuess h * 2 ^ (lmPrec - 40) + 2 ^ (lmPrec - 36)
        have hle : x ≤ Real.exp ((bh : ℝ) / 2 ^ lmPrec) := by
          have : x * 2 ^ lmPrec ≤ Real.exp ((bh : ℝ) / 2 ^ lmPrec) * 2 ^ lmPrec := by
            have : (h : ℝ) ≤ L₂ := by exact_mod_cast c2
            linarith
          exact le_of_mul_le_mul_right this hU
        have := Real.log_le_log hx hle
        rw [Real.log_exp, le_div_iff₀ hU] at this
        exact this
    · exact trivial
  · exact trivial

/-! ## Square roots and quotients -/

theorem encl_rsqrt {a : IV} {x : ℝ} (ha : Encl a x) : Encl (rsqrt a) (1 / Real.sqrt x) := by
  obtain ⟨_ | ⟨l, h⟩⟩ := a
  · exact trivial
  obtain ⟨hx1, hx2⟩ := ha
  have hU := U_pos
  unfold rsqrt
  simp only
  split_ifs with hl0 hr
  · exact trivial
  · exact trivial
  rw [encl_iv]
  have hl : (0 : ℝ) < l := by exact_mod_cast not_le.mp hl0
  have hx : 0 < x := by
    have : 0 < x * 2 ^ lmPrec := lt_of_lt_of_le hl hx1
    exact pos_of_mul_pos_left this hU.le
  have hsx := Real.sqrt_pos.mpr hx
  have hsq := Real.sq_sqrt hx.le
  have hl' : 0 ≤ l := (not_le.mp hl0).le
  have hh' : 0 ≤ h := by
    have : (0 : ℝ) ≤ h := by nlinarith
    exact_mod_cast this
  have cU : ((unit.toNat : ℕ) : ℝ) = 2 ^ lmPrec := by
    rw [← unit_cast, ← Int.cast_natCast, Int.toNat_of_nonneg unit_pos.le]
  have cl' : ((l.toNat : ℕ) : ℝ) = l := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hl']
  have ch' : ((h.toNat : ℕ) : ℝ) = h := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hh']
  set rl := Nat.sqrt (l.toNat * unit.toNat)
  set rh := Nat.sqrt (h.toNat * unit.toNat)
  have hrl : ((rl : ℕ) : ℝ) ^ 2 ≤ l * 2 ^ lmPrec := by
    have := Nat.sqrt_le' (l.toNat * unit.toNat)
    have : ((rl ^ 2 : ℕ) : ℝ) ≤ ((l.toNat * unit.toNat : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    rwa [cl', cU] at this
  have hrh : (h : ℝ) * 2 ^ lmPrec < ((rh + 1 : ℕ) : ℝ) ^ 2 := by
    have := Nat.lt_succ_sqrt' (h.toNat * unit.toNat)
    have : ((h.toNat * unit.toNat : ℕ) : ℝ) < ((rh.succ ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    rw [ch', cU] at this
    push_cast
    exact this
  have hrlpos : (0 : ℝ) < ((rl : ℕ) : ℤ) := by
    have : (0 : ℤ) < ((rl : ℕ) : ℤ) := not_le.mp hr
    exact_mod_cast this
  have hrhpos : (0 : ℝ) < ((rh + 1 : ℕ) : ℤ) := by positivity
  -- rl ≤ √x 2^64 < rh + 1
  have k1 : ((rl : ℕ) : ℝ) ≤ Real.sqrt x * 2 ^ lmPrec := by
    have h0 : (0 : ℝ) ≤ (rl : ℝ) / 2 ^ lmPrec := by positivity
    have : (rl : ℝ) / 2 ^ lmPrec ≤ Real.sqrt x := by
      rw [Real.le_sqrt h0 hx.le, div_pow, div_le_iff₀ (by positivity)]
      nlinarith
    rwa [div_le_iff₀ hU] at this
  have k2 : Real.sqrt x * 2 ^ lmPrec < ((rh + 1 : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) < ((rh + 1 : ℕ) : ℝ) / 2 ^ lmPrec := by positivity
    have : Real.sqrt x < ((rh + 1 : ℕ) : ℝ) / 2 ^ lmPrec := by
      rw [Real.sqrt_lt' h0, div_pow, lt_div_iff₀ (by positivity)]
      nlinarith
    rwa [lt_div_iff₀ hU] at this
  have e : 1 / Real.sqrt x * 2 ^ lmPrec =
      (2 ^ lmPrec * 2 ^ lmPrec) / (Real.sqrt x * 2 ^ lmPrec) := by
    field_simp
  push_cast at hrlpos hrhpos ⊢
  rw [e]
  have hUU : (((unit * unit : ℤ)) : ℝ) = 2 ^ lmPrec * 2 ^ lmPrec := by push_cast [unit_cast]; ring
  constructor
  · calc (((unit * unit) / ((rh + 1 : ℕ) : ℤ) : ℤ) : ℝ)
        ≤ ((unit * unit : ℤ) : ℝ) / (((rh + 1 : ℕ) : ℤ) : ℝ) :=
          ediv_le_div (by exact_mod_cast hrhpos)
      _ ≤ _ := by
          rw [hUU]
          push_cast
          push_cast at k2
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) k2.le
  · calc (2 ^ lmPrec * 2 ^ lmPrec) / (Real.sqrt x * 2 ^ lmPrec)
        ≤ ((unit * unit : ℤ) : ℝ) / (((rl : ℕ) : ℤ) : ℝ) := by
          rw [hUU]
          push_cast
          exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hrlpos) k1
      _ ≤ _ := div_le_ceilDiv (by exact_mod_cast hrlpos)

theorem encl_div {a b : IV} {x y : ℝ} (ha : Encl a x) (hb : Encl b y) :
    Encl (div a b) (x / y) := by
  obtain ⟨_ | ⟨l₁, h₁⟩⟩ := a <;> obtain ⟨_ | ⟨l₂, h₂⟩⟩ := b <;> try exact trivial
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hU := U_pos
  unfold div
  simp only
  split_ifs with hl0
  · exact trivial
  rw [encl_iv]
  have hl2 : (0 : ℝ) < l₂ := by exact_mod_cast not_le.mp hl0
  have hl2' : (0 : ℤ) < l₂ := not_le.mp hl0
  have hY : 0 < y * 2 ^ lmPrec := lt_of_lt_of_le hl2 hb1
  have hh2 : (0 : ℝ) < h₂ := lt_of_lt_of_le hY hb2
  have hh2' : (0 : ℤ) < h₂ := by exact_mod_cast hh2
  have hy : 0 < y := pos_of_mul_pos_left hY hU.le
  -- 1 / Y lies between 1 / h₂ and 1 / l₂
  have i1 : 1 / (h₂ : ℝ) ≤ 1 / (y * 2 ^ lmPrec) := one_div_le_one_div_of_le hY hb2
  have i2 : 1 / (y * 2 ^ lmPrec) ≤ 1 / (l₂ : ℝ) := one_div_le_one_div_of_le hl2 hb1
  have hc := corners ha1 ha2 i1 i2
  have e : x / y * 2 ^ lmPrec = x * 2 ^ lmPrec * (1 / (y * 2 ^ lmPrec)) * 2 ^ lmPrec := by
    field_simp
  rw [e]
  have q : ∀ (p : ℤ) (d : ℤ), (0 : ℤ) < d →
      (((p * unit / d : ℤ)) : ℝ) ≤ (p : ℝ) * (1 / (d : ℝ)) * 2 ^ lmPrec ∧
        (p : ℝ) * (1 / (d : ℝ)) * 2 ^ lmPrec ≤ ((ceilDiv (p * unit) d : ℤ) : ℝ) := by
    intro p d hd
    have hp : (p : ℝ) * (1 / (d : ℝ)) * 2 ^ lmPrec = ((p * unit : ℤ) : ℝ) / (d : ℝ) := by
      push_cast [unit_cast]; ring
    rw [hp]
    exact ⟨ediv_le_div hd, div_le_ceilDiv hd⟩
  obtain ⟨q1, q1'⟩ := q l₁ h₂ hh2'
  obtain ⟨q2, q2'⟩ := q l₁ l₂ hl2'
  obtain ⟨q3, q3'⟩ := q h₁ h₂ hh2'
  obtain ⟨q4, q4'⟩ := q h₁ l₂ hl2'
  push_cast
  constructor
  · calc min (min ((l₁ * unit / h₂ : ℤ) : ℝ) ((l₁ * unit / l₂ : ℤ) : ℝ))
          (min ((h₁ * unit / h₂ : ℤ) : ℝ) ((h₁ * unit / l₂ : ℤ) : ℝ))
        ≤ min (min ((l₁ : ℝ) * (1 / (h₂ : ℝ)) * 2 ^ lmPrec)
            ((l₁ : ℝ) * (1 / (l₂ : ℝ)) * 2 ^ lmPrec))
            (min ((h₁ : ℝ) * (1 / (h₂ : ℝ)) * 2 ^ lmPrec)
              ((h₁ : ℝ) * (1 / (l₂ : ℝ)) * 2 ^ lmPrec)) :=
          min_le_min (min_le_min q1 q2) (min_le_min q3 q4)
      _ = min (min ((l₁ : ℝ) * (1 / (h₂ : ℝ))) ((l₁ : ℝ) * (1 / (l₂ : ℝ))))
            (min ((h₁ : ℝ) * (1 / (h₂ : ℝ))) ((h₁ : ℝ) * (1 / (l₂ : ℝ)))) * 2 ^ lmPrec := by
          rw [min_mul_of_nonneg _ _ hU.le, min_mul_of_nonneg _ _ hU.le,
            min_mul_of_nonneg _ _ hU.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc.1 hU.le
  · calc x * 2 ^ lmPrec * (1 / (y * 2 ^ lmPrec)) * 2 ^ lmPrec
        ≤ max (max ((l₁ : ℝ) * (1 / (h₂ : ℝ))) ((l₁ : ℝ) * (1 / (l₂ : ℝ))))
            (max ((h₁ : ℝ) * (1 / (h₂ : ℝ))) ((h₁ : ℝ) * (1 / (l₂ : ℝ)))) * 2 ^ lmPrec :=
          mul_le_mul_of_nonneg_right hc.2 hU.le
      _ = max (max ((l₁ : ℝ) * (1 / (h₂ : ℝ)) * 2 ^ lmPrec)
            ((l₁ : ℝ) * (1 / (l₂ : ℝ)) * 2 ^ lmPrec))
            (max ((h₁ : ℝ) * (1 / (h₂ : ℝ)) * 2 ^ lmPrec)
              ((h₁ : ℝ) * (1 / (l₂ : ℝ)) * 2 ^ lmPrec)) := by
          rw [max_mul_of_nonneg _ _ hU.le, max_mul_of_nonneg _ _ hU.le,
            max_mul_of_nonneg _ _ hU.le]
      _ ≤ _ := max_le_max (max_le_max q1' q2') (max_le_max q3' q4')

/-! ## tanh and the constant of GELU -/

theorem tanh_eq_one_sub (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, two_mul,
    Real.exp_add]
  have h := Real.exp_pos x
  field_simp
  ring

theorem tanhLo_le (a : ℤ) : (tanhLo a : ℝ) ≤ Real.tanh (a / 2 ^ lmPrec) * 2 ^ lmPrec := by
  have hU := U_pos
  have hlow : -(2 : ℝ) ^ lmPrec ≤ Real.tanh (a / 2 ^ lmPrec) * 2 ^ lmPrec := by
    have := Real.neg_one_lt_tanh ((a : ℝ) / 2 ^ lmPrec)
    nlinarith
  unfold tanhLo
  split
  · rename_i L H he
    split_ifs with hL
    · have s := (expAt_spec he).1
      have harg : ((2 * a : ℤ) : ℝ) / 2 ^ lmPrec = 2 * ((a : ℝ) / 2 ^ lmPrec) := by
        push_cast; ring
      rw [harg] at s
      set e := Real.exp (2 * ((a : ℝ) / 2 ^ lmPrec))
      have he0 : 0 < e := Real.exp_pos _
      have hL' : (0 : ℝ) ≤ L := by exact_mod_cast hL
      have hLU : (0 : ℝ) < L + 2 ^ lmPrec := by linarith
      rw [tanh_eq_one_sub]
      have c := div_le_ceilDiv (a := 2 * unit * unit) (b := L + unit) (by
        have := unit_pos; omega)
      push_cast [unit_cast] at c ⊢
      have k : 2 * 2 ^ lmPrec / (e + 1) ≤ 2 * 2 ^ lmPrec * 2 ^ lmPrec / (L + 2 ^ lmPrec) := by
        rw [div_le_div_iff₀ (by linarith) hLU]
        nlinarith
      have : (1 - 2 / (e + 1)) * 2 ^ lmPrec = 2 ^ lmPrec - 2 * 2 ^ lmPrec / (e + 1) := by
        field_simp
      rw [this]
      linarith
    · push_cast [unit_cast]
      exact hlow
  · push_cast [unit_cast]
    exact hlow

theorem le_tanhHi (a : ℤ) : Real.tanh (a / 2 ^ lmPrec) * 2 ^ lmPrec ≤ (tanhHi a : ℝ) := by
  have hU := U_pos
  have hup : Real.tanh (a / 2 ^ lmPrec) * 2 ^ lmPrec ≤ (2 : ℝ) ^ lmPrec := by
    have := Real.tanh_lt_one ((a : ℝ) / 2 ^ lmPrec)
    nlinarith
  unfold tanhHi
  split
  · rename_i L H he
    split_ifs with hH
    · have s := (expAt_spec he).2
      have harg : ((2 * a : ℤ) : ℝ) / 2 ^ lmPrec = 2 * ((a : ℝ) / 2 ^ lmPrec) := by
        push_cast; ring
      rw [harg] at s
      set e := Real.exp (2 * ((a : ℝ) / 2 ^ lmPrec))
      have he0 : 0 < e := Real.exp_pos _
      have hH' : (0 : ℝ) ≤ H := by exact_mod_cast hH
      have hHU : (0 : ℝ) < H + 2 ^ lmPrec := by linarith
      rw [tanh_eq_one_sub]
      have c := ediv_le_div (a := 2 * unit * unit) (b := H + unit) (by
        have := unit_pos; omega)
      push_cast [unit_cast] at c ⊢
      have k : 2 * 2 ^ lmPrec * 2 ^ lmPrec / (H + 2 ^ lmPrec) ≤ 2 * 2 ^ lmPrec / (e + 1) := by
        rw [div_le_div_iff₀ hHU (by linarith)]
        nlinarith
      have : (1 - 2 / (e + 1)) * 2 ^ lmPrec = 2 ^ lmPrec - 2 * 2 ^ lmPrec / (e + 1) := by
        field_simp
      rw [this]
      linarith
    · push_cast [unit_cast]
      exact hup
  · push_cast [unit_cast]
    exact hup

theorem tanh_mono {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rw [tanh_eq_one_sub, tanh_eq_one_sub]
  have := Real.exp_le_exp.mpr (by linarith : 2 * x ≤ 2 * y)
  have hx := Real.exp_pos (2 * x)
  have : 2 / (Real.exp (2 * y) + 1) ≤ 2 / (Real.exp (2 * x) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  linarith

theorem encl_tanh {a : IV} {x : ℝ} (ha : Encl a x) : Encl (tanh a) (Real.tanh x) := by
  obtain ⟨_ | ⟨l, h⟩⟩ := a
  · exact trivial
  obtain ⟨hx1, hx2⟩ := ha
  have hU := U_pos
  have hl : (l : ℝ) / 2 ^ lmPrec ≤ x := by rw [div_le_iff₀ hU]; exact hx1
  have hh : x ≤ (h : ℝ) / 2 ^ lmPrec := by rw [le_div_iff₀ hU]; exact hx2
  change Encl (iv (tanhLo l) (tanhHi h)) (Real.tanh x)
  rw [encl_iv]
  constructor
  · exact (tanhLo_le l).trans (mul_le_mul_of_nonneg_right (tanh_mono hl) hU.le)
  · exact (mul_le_mul_of_nonneg_right (tanh_mono hh) hU.le).trans (le_tanhHi h)

theorem encl_geluC : Encl geluC (Real.sqrt (2 / Real.pi)) := by
  change Encl (iv 14718372293494604904 14718372293494604905) _
  rw [encl_iv]
  have hπ1 := Real.pi_gt_d20
  have hπ2 := Real.pi_lt_d20
  have hπ := Real.pi_pos
  have hc0 : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  have hc2 : Real.sqrt (2 / Real.pi) ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
  have hcπ : Real.sqrt (2 / Real.pi) ^ 2 * Real.pi = 2 := by
    rw [hc2]; field_simp
  have hU : (2 : ℝ) ^ lmPrec = 18446744073709551616 := by norm_num [lmPrec]
  rw [hU]
  set c := Real.sqrt (2 / Real.pi)
  constructor
  · push_cast
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (c * 18446744073709551616) ^ 2 < (14718372293494604904 : ℝ) ^ 2 := by
      have : 0 ≤ c * 18446744073709551616 := by positivity
      nlinarith
    have h2 : (14718372293494604904 : ℝ) ^ 2 * 3.14159265358979323847 ≤
        2 * 18446744073709551616 ^ 2 := by norm_num
    nlinarith
  · push_cast
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (14718372293494604905 : ℝ) ^ 2 < (c * 18446744073709551616) ^ 2 := by
      nlinarith
    have h2 : 2 * (18446744073709551616 : ℝ) ^ 2 ≤
        (14718372293494604905 : ℝ) ^ 2 * 3.14159265358979323846 := by norm_num
    nlinarith

end IV

end CompactCheck.LM
