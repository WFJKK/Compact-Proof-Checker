import CompactCheck.ExpSound

/-!
# `exp` at any precision

`Exp.lean` encloses `exp` at `2^-120`. Language models need more (`LM/IV.lean`): rounding errors
grow layer by layer, so deep models need intervals at `2^-256` or finer, and `exp` (in softmax and
`tanh`) has to keep up. `expBoundsPartsP P` is `expBoundsParts` with the precision `P` as a
parameter, the same algorithm (the series at `2^-(P + m + 32)`, then `m` squarings, rounded
outwards), and `expBoundsPartsP_spec` its proof for `P ≤ 4096`, from the same lemmas
(`ExpSound.lean`).
-/

namespace CompactCheck

open Real

/-- `expFinish` at precision `P`. -/
def expFinishP (P : Nat) (neg : Bool) (W m : Nat) (sums : Int × Int) : Int × Int :=
  let start : Int × Int :=
    if neg then (2 ^ (2 * W) / sums.2, ceilDiv (2 ^ (2 * W)) sums.1) else sums
  let r := expSquare W m start
  (r.1 / 2 ^ (W - P), ceilDiv r.2 (2 ^ (W - P)))

/-- `expBoundsParts` at precision `P`: `(L, H)` with `L ≤ exp (±A * 2^e) * 2^P ≤ H`. -/
def expBoundsPartsP (P : Nat) (neg : Bool) (A : Nat) (e : Int) : Option (Int × Int) :=
  if A = 0 then some (2 ^ P, 2 ^ P) else
  if ((A.log2 + 1 : Nat) : Int) + e > maxExpLog2 then (if neg then some (0, 1) else none) else
  let m : Nat := (max 0 (((A.log2 + 1 : Nat) : Int) + e + 8)).toNat
  let W : Nat := P + m + 32
  let y := scaledArg A (e - m + W)
  (expSeries W y.1 y.2 (W + 2) 0 (2 ^ W) (2 ^ W) 0 0).map (expFinishP P neg W m)

/-- Below `-2^12`, `exp x * 2^P ≤ 1` for `P ≤ 4096`. -/
theorem expP_le_of_le_neg {P : ℕ} (hP : P ≤ 4096) {x : ℝ} (hx : x ≤ -4096) :
    exp x * 2 ^ P ≤ 1 := by
  have h1 : (2 : ℝ) ≤ exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have h2 : (2 : ℝ) ^ 4096 ≤ exp 4096 := by
    have : exp 4096 = exp 1 ^ 4096 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [this]
    gcongr
  have h3 : exp x ≤ exp (-4096) := exp_le_exp.mpr hx
  rw [Real.exp_neg] at h3
  have h4 : (2 : ℝ) ^ P ≤ 2 ^ 4096 := pow_le_pow_right₀ (by norm_num) hP
  have hpos := exp_pos 4096
  calc exp x * 2 ^ P ≤ (exp 4096)⁻¹ * 2 ^ 4096 := by
        gcongr
    _ ≤ (exp 4096)⁻¹ * exp 4096 := by gcongr
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- The main case: the sums bound `exp` at the rounded `±y`, and `expFinishP` turns them into
    bounds on `exp x * 2^P`. -/
theorem expFinishP_spec (P : ℕ) (neg : Bool) (A : ℕ) (e : ℤ) (m W : ℕ) (hWdef : W = P + m + 32)
    (hm : ((A.log2 + 1 : ℕ) : ℤ) + e + 8 ≤ m) (sums : ℤ × ℤ)
    (hs : expSeries W (scaledArg A (e - m + W)).1 (scaledArg A (e - m + W)).2 (W + 2) 0
      (2 ^ W) (2 ^ W) 0 0 = some sums) :
    ((expFinishP P neg W m sums).1 : ℝ) ≤
        exp ((if neg then -1 else 1) * (A * (2 : ℝ) ^ e)) * 2 ^ P ∧
      exp ((if neg then -1 else 1) * (A * (2 : ℝ) ^ e)) * 2 ^ P ≤
        (expFinishP P neg W m sums).2 := by
  obtain ⟨hylo0, hyhi0, hylo, hyhi, hy1⟩ := yBounds A e m W (by omega) hm
  have h2W := two_pow_pos W
  have hW2 : (0 : ℤ) < 2 ^ W := by positivity
  obtain ⟨hlo, hhi, hlo1⟩ := expSeries_spec W _ _ hylo0 hyhi0 hy1 (W + 2) 0 (2 ^ W) (2 ^ W)
    0 0 sums.1 sums.2 hs hW2.le (by simp) (by simp) (by simp) (by simp)
  have hlo2 : ((sums.1 : ℤ) : ℝ) ≤ 2 ^ W * exp (A * (2 : ℝ) ^ e / 2 ^ m) :=
    hlo.trans (by gcongr)
  have hhi2 : 2 ^ W * exp (A * (2 : ℝ) ^ e / 2 ^ m) ≤ ((sums.2 : ℤ) : ℝ) :=
    le_trans (by gcongr) hhi
  have hlopos : (0 : ℝ) < sums.1 := by
    have : (2 : ℤ) ^ W ≤ sums.1 := by simpa using hlo1
    exact_mod_cast lt_of_lt_of_le hW2 this
  have hhipos : (0 : ℝ) < sums.2 := lt_of_lt_of_le (by positivity) hhi2
  -- bounds on exp (±y) at 2^-W
  have hstart : ∀ start : ℤ × ℤ,
      start = (if neg then (2 ^ (2 * W) / sums.2, ceilDiv (2 ^ (2 * W)) sums.1) else sums) →
      0 ≤ start.1 ∧
        (start.1 : ℝ) ≤ 2 ^ W * exp ((if neg then -1 else 1) * (A * (2 : ℝ) ^ e / 2 ^ m)) ∧
        2 ^ W * exp ((if neg then -1 else 1) * (A * (2 : ℝ) ^ e / 2 ^ m)) ≤ start.2 := by
    intro start hst
    subst hst
    set y : ℝ := A * (2 : ℝ) ^ e / 2 ^ m
    cases neg with
    | true =>
      simp only [↓reduceIte, neg_one_mul, Real.exp_neg]
      have h1 : (0 : ℤ) < sums.2 := by exact_mod_cast hhipos
      have h2 : (0 : ℤ) < sums.1 := by exact_mod_cast hlopos
      have hey := exp_pos y
      have hsq : (2 : ℝ) ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [two_mul, pow_add]
      refine ⟨Int.ediv_nonneg (by positivity) h1.le, ?_, ?_⟩
      · calc (((2 ^ (2 * W) / sums.2 : ℤ)) : ℝ) ≤ (((2 : ℤ) ^ (2 * W) : ℤ) : ℝ) / sums.2 :=
            ediv_le_div h1
          _ ≤ 2 ^ W * 2 ^ W / (2 ^ W * exp y) := by
            push_cast
            rw [hsq]
            gcongr
          _ = 2 ^ W * (exp y)⁻¹ := by field_simp
      · have e1 : 2 ^ W * (exp y)⁻¹ = 2 ^ W * 2 ^ W / (2 ^ W * exp y) := by field_simp
        rw [e1]
        calc 2 ^ W * 2 ^ W / (2 ^ W * exp y) ≤ (((2 : ℤ) ^ (2 * W) : ℤ) : ℝ) / sums.1 := by
              push_cast
              rw [hsq]
              gcongr
          _ ≤ _ := div_le_ceilDiv h2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      exact ⟨by exact_mod_cast hlopos.le, hlo2, hhi2⟩
  obtain ⟨hr0, hrlo, hrhi⟩ := hstart _ rfl
  have hsqr := expSquare_spec W m _ _ _ hr0 hrlo hrhi
  -- z * 2^m = x
  have hzx : (if neg then -1 else 1) * (A * (2 : ℝ) ^ e / 2 ^ m) * 2 ^ m =
      (if neg then -1 else 1) * (A * (2 : ℝ) ^ e) := by
    field_simp
  rw [hzx] at hsqr
  obtain ⟨-, hrlo', hrhi'⟩ := hsqr
  set x : ℝ := (if neg then -1 else 1) * (A * (2 : ℝ) ^ e)
  have hd : (0 : ℤ) < 2 ^ (W - P) := by positivity
  have hWP : (2 : ℝ) ^ W = 2 ^ P * 2 ^ (W - P) := by
    rw [← pow_add]
    congr 1
    omega
  have h2d : (0 : ℝ) < 2 ^ (W - P) := two_pow_pos _
  unfold expFinishP
  dsimp only
  set r := expSquare W m
    (if neg then (2 ^ (2 * W) / sums.2, ceilDiv (2 ^ (2 * W)) sums.1) else sums)
  constructor
  · calc (((r.1 / 2 ^ (W - P) : ℤ)) : ℝ) ≤ ((r.1 : ℤ) : ℝ) / (((2 : ℤ) ^ (W - P) : ℤ) : ℝ) :=
        ediv_le_div hd
      _ ≤ 2 ^ W * exp x / 2 ^ (W - P) := by
        push_cast
        gcongr
      _ = exp x * 2 ^ P := by
        rw [hWP]
        field_simp
  · have e1 : exp x * 2 ^ P = 2 ^ W * exp x / 2 ^ (W - P) := by
      rw [hWP]
      field_simp
    rw [e1]
    calc 2 ^ W * exp x / 2 ^ (W - P) ≤ ((r.2 : ℤ) : ℝ) / (((2 : ℤ) ^ (W - P) : ℤ) : ℝ) := by
          push_cast
          gcongr
      _ ≤ _ := div_le_ceilDiv hd

theorem expBoundsPartsP_spec {P : ℕ} (hP : P ≤ 4096) {neg : Bool} {A : ℕ} {e : ℤ} {L H : ℤ}
    (h : expBoundsPartsP P neg A e = some (L, H)) :
    (L : ℝ) ≤ exp ((if neg then -1 else 1) * (A * (2 : ℝ) ^ e)) * 2 ^ P ∧
      exp ((if neg then -1 else 1) * (A * (2 : ℝ) ^ e)) * 2 ^ P ≤ H := by
  unfold expBoundsPartsP at h
  by_cases hA : A = 0
  · simp only [hA, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [hA]
  simp only [hA, ↓reduceIte] at h
  by_cases hbig : ((A.log2 + 1 : ℕ) : ℤ) + e > maxExpLog2
  · simp only [hbig, ↓reduceIte] at h
    cases neg with
    | false => simp at h
    | true =>
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [↓reduceIte, Int.cast_zero, Int.cast_one]
      refine ⟨by positivity, expP_le_of_le_neg hP ?_⟩
      -- |x| ≥ 2^(bl - 1 + e) ≥ 2^12
      have hA1 : (2 : ℝ) ^ A.log2 ≤ A := by exact_mod_cast Nat.log2_self_le hA
      have : (4096 : ℝ) ≤ A * (2 : ℝ) ^ e := by
        calc (4096 : ℝ) = 2 ^ (12 : ℤ) := by norm_num
          _ ≤ 2 ^ ((A.log2 : ℤ) + e) := by
            apply zpow_le_zpow_right₀ (by norm_num)
            simp only [maxExpLog2] at hbig
            push_cast at hbig
            omega
          _ = 2 ^ A.log2 * (2 : ℝ) ^ e := by
            rw [zpow_add₀ (by norm_num)]
            norm_cast
          _ ≤ A * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right hA1 (two_zpow_pos e).le
      linarith
  simp only [hbig, ↓reduceIte] at h
  obtain ⟨sums, hs, hLH⟩ := Option.map_eq_some_iff.mp h
  have := expFinishP_spec P neg A e _ _ rfl (by omega) sums hs
  rw [hLH] at this
  exact this


end CompactCheck
