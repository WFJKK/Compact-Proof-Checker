import CompactCheck.LM.Check

/-!
# Packed weights, for large models

A matrix of a large model is kept packed (`PMat`): its entries `ints[k] * 2^exp` in row-major
order, one integer each, with one exponent for the whole matrix (a float32 matrix is such a
matrix exactly). Its product with a vector of intervals (`IV.packedMulVec`) walks each row once,
adds the corner products exactly and rounds once; no rational and no interval is made for a
weight. `packed_respects`: the product and the rows enclose those of the matrix's rows over the
reals (`PMat.toRows`), so the whole forward pass does (`LM/Rel.lean`). A claim about a packed
model is the claim of `LM/Spec.lean` about `PParams.toQ P`, its weights as rationals.

Two kinds of parallel work, the same values as without (`packedMulVec_eq`, `ivTotalLossPar_eq`):
the sequences of a dataset, one task each, or the rows of every product with a matrix whose `par`
flag is set, in pieces of 256. Nesting them is avoided.
-/

namespace CompactCheck.LM

open List (Forall₂)

/-- A packed matrix: `rows × cols` entries, entry `(i, j)` being `ints[i * cols + j] * 2^exp`. -/
structure PMat where
  rows : Nat
  cols : Nat
  ints : Array Int
  exp : Int
  /-- Compute the rows of a product in parallel; changes no value. -/
  par : Bool := false

namespace PMat

/-- Entry `k`, in row-major order, as a rational. -/
def entry (W : PMat) (k : Nat) : ℚ := (W.ints.getD k 0 : ℚ) * (2 : ℚ) ^ W.exp

/-- The `n` entries from position `k` on. -/
def seg (W : PMat) (k n : Nat) : List ℚ := (List.range n).map fun t => W.entry (k + t)

/-- The rows, as lists of rationals. -/
def toRows (W : PMat) : List (List ℚ) :=
  (List.range W.rows).map fun i => W.seg (i * W.cols) W.cols

end PMat

/-- A list in pieces of `n + 1` (the last may be shorter), with `k` steps at most. -/
def piecesAux {α : Type} (n : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, a :: l => (a :: l).take (n + 1) :: piecesAux n k ((a :: l).drop (n + 1))

/-- A list in pieces of `n + 1` (the last may be shorter). -/
def pieces {α : Type} (n : Nat) (l : List α) : List (List α) := piecesAux n l.length l

theorem flatten_piecesAux {α : Type} (n : Nat) :
    ∀ (k : Nat) (l : List α), l.length ≤ k → (piecesAux n k l).flatten = l
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rfl
  | k + 1, [], _ => rfl
  | k + 1, a :: l, h => by
    simp only [piecesAux, List.flatten_cons]
    rw [flatten_piecesAux n k _ (by simp at h ⊢; omega), List.take_append_drop]

theorem flatten_pieces {α : Type} (n : Nat) (l : List α) : (pieces n l).flatten = l :=
  flatten_piecesAux n _ l le_rfl

namespace IV

variable {F : Nat}

/-- The corner sums of `n` packed entries from position `k` on against `x`: `Σ mⱼ lⱼ` and
    `Σ mⱼ hⱼ`, the ends swapped where the integer `mⱼ` is negative, exactly. -/
def packedAcc (ints : Array Int) : List (IV F) → Nat → Nat → Int → Int → Option (Int × Int)
  | [], _, _, sl, sh => some (sl, sh)
  | _ :: _, _, 0, sl, sh => some (sl, sh)
  | a :: xs, k, n + 1, sl, sh =>
    match a.val with
    | none => none
    | some (l, h) =>
      let m := ints.getD k 0
      if 0 ≤ m then packedAcc ints xs (k + 1) n (sl + m * l) (sh + m * h)
      else packedAcc ints xs (k + 1) n (sl + m * h) (sh + m * l)

/-- `⌊s 2^e⌋`. -/
def shiftFl (e s : Int) : Int := if 0 ≤ e then s * 2 ^ e.toNat else s / 2 ^ (-e).toNat

/-- `⌈s 2^e⌉`. -/
def shiftCl (e s : Int) : Int := if 0 ≤ e then s * 2 ^ e.toNat else ceilDiv s (2 ^ (-e).toNat)

/-- Row `i` of a packed matrix times `x`. -/
def packedRow (W : PMat) (x : List (IV F)) (i : Nat) : IV F :=
  match packedAcc W.ints x (i * W.cols) W.cols 0 0 with
  | some (sl, sh) => iv (shiftFl W.exp sl) (shiftCl W.exp sh)
  | none => top

/-- A packed matrix times `x`, in pieces of 256 rows run in parallel when `W.par` is set. -/
def packedMulVec (W : PMat) (x : List (IV F)) : List (IV F) :=
  if W.par then
    (((pieces 255 (List.range W.rows)).map fun c =>
      Task.spawn fun _ => c.map (packedRow W x)).map Task.get).flatten
  else (List.range W.rows).map (packedRow W x)

/-- Row `i` of a packed matrix, as intervals. -/
def packedGetRow (W : PMat) (i : Nat) : List (IV F) :=
  if i < W.rows then (W.seg (i * W.cols) W.cols).map ofRat else []

end IV

instance (F : Nat) : LMMat (IV F) PMat := ⟨IV.packedMulVec, IV.packedGetRow⟩

/-! ## The packed product encloses the real one -/

/-- The real matrix of a packed one: its rows over the reals. -/
def PRel (W : PMat) (WR : List (List ℝ)) : Prop :=
  WR = W.toRows.map (·.map fun q : ℚ => (q : ℝ))

theorem sum_zipWith_mul_map_const {ι : Type} (c : ℝ) (g : ι → ℝ) :
    ∀ (l : List ι) (x : List ℝ),
      (List.zipWith (· * ·) (l.map fun t => c * g t) x).sum =
        c * (List.zipWith (· * ·) (l.map g) x).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, y :: x => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    rw [sum_zipWith_mul_map_const c g l x]
    ring

namespace IV

variable {F : Nat}

theorem packedAcc_spec (ints : Array Int) : ∀ {xs : List (IV F)} {xr : List ℝ} {k n : ℕ}
    {sl sh L H : ℤ}, Forall₂ Encl xs xr → packedAcc ints xs k n sl sh = some (L, H) →
    (L : ℝ) ≤ sl + (List.zipWith (· * ·)
        ((List.range n).map fun t => ((ints.getD (k + t) 0 : ℤ) : ℝ)) xr).sum * 2 ^ F ∧
      (sh : ℝ) + (List.zipWith (· * ·)
        ((List.range n).map fun t => ((ints.getD (k + t) 0 : ℤ) : ℝ)) xr).sum * 2 ^ F ≤ H := by
  intro xs xr k n sl sh L H hx h
  induction hx generalizing k n sl sh with
  | nil =>
    simp only [packedAcc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | @cons a x as xr' hax _ ih =>
    cases n with
    | zero =>
      simp only [packedAcc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | succ n =>
      obtain ⟨_ | ⟨l, u⟩⟩ := a
      · simp [packedAcc] at h
      obtain ⟨h1, h2⟩ := hax
      have hr : (List.range (n + 1)).map (fun t => ((ints.getD (k + t) 0 : ℤ) : ℝ)) =
          ((ints.getD k 0 : ℤ) : ℝ) ::
            (List.range n).map (fun t => ((ints.getD (k + 1 + t) 0 : ℤ) : ℝ)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons (by simp) (List.map_congr_left fun t _ => ?_)
        have e : k + (t + 1) = k + 1 + t := by omega
        simp only [Function.comp_apply, Nat.succ_eq_add_one, e]
      rw [hr]
      simp only [List.zipWith_cons_cons, List.sum_cons]
      simp only [packedAcc] at h
      set m := ints.getD k 0
      have hU := (U_pos (F := F))
      split_ifs at h with hm
      · have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
        obtain ⟨i1, i2⟩ := ih h
        push_cast at i1 i2
        constructor
        · nlinarith [mul_le_mul_of_nonneg_left h1 hm']
        · nlinarith [mul_le_mul_of_nonneg_left h2 hm']
      · have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hm))
        obtain ⟨i1, i2⟩ := ih h
        push_cast at i1 i2
        constructor
        · nlinarith [mul_le_mul_of_nonpos_left h2 hm']
        · nlinarith [mul_le_mul_of_nonpos_left h1 hm']

theorem shiftFl_le (e s : ℤ) (v : ℝ) (h : (s : ℝ) ≤ v) : (shiftFl e s : ℝ) ≤ (2 : ℝ) ^ e * v := by
  unfold shiftFl
  split_ifs with he
  · have : (2 : ℝ) ^ e = 2 ^ e.toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg he]
    push_cast
    rw [this]
    nlinarith [pow_pos (two_pos (α := ℝ)) e.toNat]
  · have hd : (0 : ℤ) < 2 ^ (-e).toNat := by positivity
    have := ediv_le_div (a := s) hd
    have e2 : (2 : ℝ) ^ e = 1 / 2 ^ (-e).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, one_div, inv_inv]
    push_cast at this
    rw [e2]
    calc ((s / 2 ^ (-e).toNat : ℤ) : ℝ) ≤ (s : ℝ) / 2 ^ (-e).toNat := this
      _ ≤ v / 2 ^ (-e).toNat := by gcongr
      _ = 1 / 2 ^ (-e).toNat * v := by ring

theorem le_shiftCl (e s : ℤ) (v : ℝ) (h : v ≤ (s : ℝ)) : (2 : ℝ) ^ e * v ≤ (shiftCl e s : ℝ) := by
  unfold shiftCl
  split_ifs with he
  · have : (2 : ℝ) ^ e = 2 ^ e.toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg he]
    push_cast
    rw [this]
    nlinarith [pow_pos (two_pos (α := ℝ)) e.toNat]
  · have hd : (0 : ℤ) < 2 ^ (-e).toNat := by positivity
    have := div_le_ceilDiv (a := s) hd
    have e2 : (2 : ℝ) ^ e = 1 / 2 ^ (-e).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, one_div, inv_inv]
    push_cast at this
    rw [e2]
    calc 1 / 2 ^ (-e).toNat * v = v / 2 ^ (-e).toNat := by ring
      _ ≤ (s : ℝ) / 2 ^ (-e).toNat := by gcongr
      _ ≤ _ := this

theorem encl_packedRow (W : PMat) {x : List (IV F)} {xr : List ℝ} (hx : Forall₂ Encl x xr)
    (i : ℕ) : Encl (packedRow W x i)
      (List.zipWith (· * ·) ((W.seg (i * W.cols) W.cols).map fun q : ℚ => (q : ℝ)) xr).sum := by
  unfold packedRow
  rcases h : packedAcc W.ints x (i * W.cols) W.cols 0 0 with _ | ⟨L, H⟩
  · exact trivial
  obtain ⟨h1, h2⟩ := packedAcc_spec W.ints hx h
  simp only [Int.cast_zero, zero_add] at h1 h2
  have hseg : (W.seg (i * W.cols) W.cols).map (fun q : ℚ => (q : ℝ)) =
      (List.range W.cols).map fun t =>
        (2 : ℝ) ^ W.exp * ((W.ints.getD (i * W.cols + t) 0 : ℤ) : ℝ) := by
    simp only [PMat.seg, PMat.entry, List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [hseg, sum_zipWith_mul_map_const]
  set S := (List.zipWith (· * ·) ((List.range W.cols).map fun t =>
    ((W.ints.getD (i * W.cols + t) 0 : ℤ) : ℝ)) xr).sum
  rw [encl_iv]
  have hU := (U_pos (F := F))
  constructor
  · have := shiftFl_le W.exp L (S * 2 ^ F) h1
    calc (shiftFl W.exp L : ℝ) ≤ (2 : ℝ) ^ W.exp * (S * 2 ^ F) := this
      _ = (2 : ℝ) ^ W.exp * S * 2 ^ F := by ring
  · have := le_shiftCl W.exp H (S * 2 ^ F) h2
    calc (2 : ℝ) ^ W.exp * S * 2 ^ F = (2 : ℝ) ^ W.exp * (S * 2 ^ F) := by ring
      _ ≤ _ := this

theorem getD_map_range {β : Type} (n i : ℕ) (g : ℕ → List β) :
    ((List.range n).map g).getD i [] = if i < n then g i else [] := by
  split_ifs with hi
  · simp [List.getD_eq_getElem?_getD, hi]
  · simp [List.getD_eq_getElem?_getD, hi]

theorem packedMulVec_eq (W : PMat) (x : List (IV F)) :
    packedMulVec W x = (List.range W.rows).map (packedRow W x) := by
  unfold packedMulVec
  split_ifs
  · simp only [List.map_map]
    change ((pieces 255 (List.range W.rows)).map fun c => c.map (packedRow W x)).flatten = _
    rw [← List.map_flatten, flatten_pieces]
  · rfl

/-- Packed matrices enclose their rows over the reals. -/
theorem packed_respects :
    MatRespects (α := IV F) (β := ℝ) (M := PMat) (N := List (List ℝ)) Encl PRel where
  mulVec := by
    intro W WR x xr hW hx
    subst hW
    change Forall₂ Encl (packedMulVec W x)
      ((W.toRows.map (·.map fun q : ℚ => (q : ℝ))).map fun r => LMNum.dot r xr)
    rw [packedMulVec_eq]
    simp only [PMat.toRows, List.map_map]
    apply forall₂_map_same
    intro i _
    exact encl_packedRow W hx i
  row := by
    intro W WR i hW
    subst hW
    change Forall₂ Encl (packedGetRow W i) ((W.toRows.map (·.map fun q : ℚ => (q : ℝ))).getD i [])
    simp only [PMat.toRows, List.map_map, packedGetRow]
    rw [getD_map_range]
    split_ifs
    · exact forall₂_map_of (fun q => encl_ofRat q) _
    · exact .nil

end IV

/-! ## Packed models -/

/-- A model with packed matrices; vectors stay lists of rationals. -/
abbrev PParams := Params ℚ PMat

/-- The weights of a packed model as rationals, each matrix the list of its rows: what a claim is
    about. -/
def PParams.toQ (P : PParams) : QParams := P.map id PMat.toRows

/-- The weights as intervals at precision `F`; the matrices stay packed. -/
def ivPParams (F : Nat) (P : PParams) : Params (IV F) PMat := P.map IV.ofRat id

theorem Block.map_map {α β γ M N K : Type} (f : α → β) (g : M → N) (f' : β → γ) (g' : N → K)
    (b : Block α M) : (b.map f g).map f' g' = b.map (f' ∘ f) (g' ∘ g) := by
  cases b
  simp [Block.map, List.map_map]

theorem Params.map_map {α β γ M N K : Type} (f : α → β) (g : M → N) (f' : β → γ) (g' : N → K)
    (P : Params α M) : (P.map f g).map f' g' = P.map (f' ∘ f) (g' ∘ g) := by
  cases P
  simp [Params.map, List.map_map, Function.comp_def, Block.map_map]

theorem paramsRel_packed (F : Nat) (P : PParams) :
    ParamsRel Encl PRel (ivPParams F P) (realParams P.toQ) := by
  have e : realParams P.toQ = P.map (fun q : ℚ => (q : ℝ))
      (fun W => W.toRows.map (fun r => r.map fun q : ℚ => (q : ℝ))) := by
    unfold realParams PParams.toQ
    rw [Params.map_map]
    rfl
  rw [e]
  exact paramsRel_map (MR := PRel) (fm := id)
    (gm := fun W : PMat => W.toRows.map (fun r : List ℚ => r.map fun q : ℚ => (q : ℝ)))
    (fun q => IV.encl_ofRat q)
    (fun _ => rfl) P

/-- GPT-2's shapes, read from a packed model's sizes: `WellFormed` of its rational weights
    (`pWellFormed_toQ`). -/
def Block.PWellFormed (d : ℕ) (b : Block ℚ PMat) : Prop :=
  b.ln1g.length = d ∧ b.ln1b.length = d ∧ b.attnW.rows = 3 * d ∧ b.attnW.cols = d ∧
    b.attnB.length = 3 * d ∧ b.projW.rows = d ∧ b.projW.cols = d ∧ b.projB.length = d ∧
    b.ln2g.length = d ∧ b.ln2b.length = d ∧ b.fcW.rows = b.fcB.length ∧ b.fcW.cols = d ∧
    b.mprojW.rows = d ∧ b.mprojW.cols = b.fcB.length ∧ b.mprojB.length = d

instance (d : ℕ) (b : Block ℚ PMat) : Decidable (b.PWellFormed d) := by
  unfold Block.PWellFormed; infer_instance

def PWellFormed (cfg : Config) (P : PParams) (data : List (List ℕ)) : Prop :=
  0 < cfg.heads ∧ cfg.dModel % cfg.heads = 0 ∧ 0 < cfg.eps ∧ 0 < cfg.attnDiv ∧
    0 < P.wte.rows ∧ P.wte.cols = cfg.dModel ∧ P.wpe.cols = cfg.dModel ∧
    (∀ blk ∈ P.blocks, blk.PWellFormed cfg.dModel) ∧
    P.lnfG.length = cfg.dModel ∧ P.lnfB.length = cfg.dModel ∧
    ∀ s ∈ data, 2 ≤ s.length ∧ s.length ≤ P.wpe.rows ∧ ∀ tok ∈ s, tok < P.wte.rows

instance (cfg : Config) (P : PParams) (data : List (List ℕ)) :
    Decidable (PWellFormed cfg P data) := by
  unfold PWellFormed; infer_instance

theorem isMatrix_toRows (W : PMat) : IsMatrix W.toRows W.rows W.cols := by
  refine ⟨by simp [PMat.toRows], ?_⟩
  intro r hr
  simp only [PMat.toRows, List.mem_map, List.mem_range] at hr
  obtain ⟨i, _, rfl⟩ := hr
  simp [PMat.seg]

theorem rows_length (W : PMat) : W.toRows.length = W.rows := by simp [PMat.toRows]

theorem pWellFormed_toQ {cfg : Config} {P : PParams} {data : List (List ℕ)}
    (h : PWellFormed cfg P data) : WellFormed cfg P.toQ data := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have mat : ∀ (W : PMat) (m n : ℕ), W.rows = m → W.cols = n → IsMatrix W.toRows m n := by
    intro W m n hm hn
    subst hm hn
    exact isMatrix_toRows W
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [PParams.toQ, Params.map, rows_length] using h5
  · simp only [PParams.toQ, Params.map]
    exact mat _ _ _ (rows_length _).symm h6
  · simp only [PParams.toQ, Params.map]
    exact mat _ _ _ (rows_length _).symm h7
  · intro blk hb
    simp only [PParams.toQ, Params.map, List.mem_map] at hb
    obtain ⟨b, hbm, rfl⟩ := hb
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := h8 b hbm
    simp only [Block.WellFormed, Block.map, List.map_id]
    refine ⟨b1, b2, mat _ _ _ b3 b4, b5, mat _ _ _ b6 b7, b8, b9, b10, mat _ _ _ b11 b12,
      mat _ _ _ b13 b14, b15⟩
  · simpa [PParams.toQ, Params.map] using h9
  · simpa [PParams.toQ, Params.map] using h10
  · intro s hs
    obtain ⟨s1, s2, s3⟩ := h11 s hs
    simp only [PParams.toQ, Params.map, rows_length]
    exact ⟨s1, s2, s3⟩

/-- The total loss over intervals at precision `F`; with `par`, each sequence in a task of its
    own. -/
def ivTotalLossPar (F : Nat) (par : Bool) (cfg : Config) (P : PParams) (data : List (List ℕ)) :
    IV F :=
  let PI := ivPParams F P
  if par then vsum ((data.map fun s => Task.spawn fun _ => seqLoss cfg PI s).map Task.get)
  else totalLoss cfg PI data

theorem ivTotalLossPar_eq (F : Nat) (par : Bool) (cfg : Config) (P : PParams)
    (data : List (List ℕ)) :
    ivTotalLossPar F par cfg P data = totalLoss cfg (ivPParams F P) data := by
  unfold ivTotalLossPar
  split_ifs
  · simp only [totalLoss, List.map_map]
    rfl
  · rfl

/-- Bounds `(lo, hi)` on the total loss of a packed model, at precision `F`, the sequences in
    parallel (unless the matrices compute their rows in parallel instead). -/
def lossBoundsPacked (F : Nat) (cfg : Config) (P : PParams) (data : List (List ℕ)) :
    Option (ℚ × ℚ) :=
  if PWellFormed cfg P data then
    match (ivTotalLossPar F (!P.wte.par) cfg P data).val with
    | some (l, h) => some ((l : ℚ) / 2 ^ F, (h : ℚ) / 2 ^ F)
    | none => none
  else none

theorem lossBoundsPacked_sound {F : Nat} {cfg : Config} {P : PParams} {data : List (List ℕ)}
    {lo hi : ℚ} (h : lossBoundsPacked F cfg P data = some (lo, hi)) :
    WellFormed cfg P.toQ data ∧ (lo : ℝ) ≤ realTotalLoss cfg P.toQ data ∧
      realTotalLoss cfg P.toQ data ≤ hi := by
  unfold lossBoundsPacked at h
  split_ifs at h with hw
  have he : Encl (ivTotalLossPar F (!P.wte.par) cfg P data) (realTotalLoss cfg P.toQ data) := by
    rw [ivTotalLossPar_eq]
    exact totalLoss_rel respects_encl IV.packed_respects cfg (paramsRel_packed F P) data
  revert he h
  generalize ivTotalLossPar F (!P.wte.par) cfg P data = r
  obtain ⟨_ | ⟨l, u⟩⟩ := r
  · intro h; simp at h
  intro h he
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨h1, h2⟩ := he
  have hU := (IV.U_pos (F := F))
  refine ⟨pWellFormed_toQ hw, ?_, ?_⟩
  · push_cast
    rw [div_le_iff₀ hU]
    exact h1
  · push_cast
    rw [le_div_iff₀ hU]
    exact h2

end CompactCheck.LM
