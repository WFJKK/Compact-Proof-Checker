import Mathlib.Data.List.Forall2
import CompactCheck.LM.Model

/-!
# The forward pass carries a relation between two number types

`Respects R`: the relation `R` between two number types is carried by every operation of `LMNum`
(related arguments give related results). Then it is carried by the whole forward pass and its loss
(`totalLoss_rel`): related weights give related losses, for any representation of the matrices
whose products and rows carry the relation (`MatRespects`). Used with intervals and the reals
(`LM/Check.lean`), this says the interval forward pass encloses the real one, because the model is
written once (`LM/Model.lean`) and the two are the same code over two number types.
-/

namespace CompactCheck.LM

open List (Forall₂)

/-- `R` is carried by every operation. -/
structure Respects {α β : Type} [LMNum α] [LMNum β] (R : α → β → Prop) : Prop where
  zero : R LMNum.zero LMNum.zero
  add : ∀ {a b c d}, R a b → R c d → R (LMNum.add a c) (LMNum.add b d)
  mul : ∀ {a b c d}, R a b → R c d → R (LMNum.mul a c) (LMNum.mul b d)
  neg : ∀ {a b}, R a b → R (LMNum.neg a) (LMNum.neg b)
  ofRat : ∀ q, R (LMNum.ofRat q) (LMNum.ofRat q)
  dot : ∀ {x y u v}, Forall₂ R x u → Forall₂ R y v → R (LMNum.dot x y) (LMNum.dot u v)
  larger : ∀ {a b c d}, R a b → R c d → R (LMNum.larger a c) (LMNum.larger b d)
  exp : ∀ {a b}, R a b → R (LMNum.exp a) (LMNum.exp b)
  log : ∀ {a b}, R a b → R (LMNum.log a) (LMNum.log b)
  rsqrt : ∀ {a b}, R a b → R (LMNum.rsqrt a) (LMNum.rsqrt b)
  div : ∀ {a b c d}, R a b → R c d → R (LMNum.div a c) (LMNum.div b d)
  tanh : ∀ {a b}, R a b → R (LMNum.tanh a) (LMNum.tanh b)

/-! ## Lists -/

section lists

variable {γ₁ γ₂ δ₁ δ₂ ε₁ ε₂ ι : Type}

theorem forall₂_map_map {P : γ₁ → γ₂ → Prop} {S : δ₁ → δ₂ → Prop} {f : γ₁ → δ₁} {g : γ₂ → δ₂}
    (hf : ∀ {a b}, P a b → S (f a) (g b)) :
    ∀ {xs ys}, Forall₂ P xs ys → Forall₂ S (xs.map f) (ys.map g) := by
  intro xs ys h
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hf hab) ih

theorem forall₂_map_same {S : δ₁ → δ₂ → Prop} (l : List ι) {f : ι → δ₁} {g : ι → δ₂}
    (h : ∀ i ∈ l, S (f i) (g i)) : Forall₂ S (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    exact .cons (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem forall₂_zipWith {P : γ₁ → γ₂ → Prop} {Q : δ₁ → δ₂ → Prop} {S : ε₁ → ε₂ → Prop}
    {f : γ₁ → δ₁ → ε₁} {g : γ₂ → δ₂ → ε₂} (hf : ∀ {a b c d}, P a b → Q c d → S (f a c) (g b d)) :
    ∀ {xs ys us vs}, Forall₂ P xs ys → Forall₂ Q us vs →
      Forall₂ S (List.zipWith f xs us) (List.zipWith g ys vs) := by
  intro xs ys us vs h1 h2
  induction h1 generalizing us vs with
  | nil => simp
  | cons hab _ ih =>
    cases h2 with
    | nil => simp
    | cons hcd h2' =>
      simp only [List.zipWith_cons_cons]
      exact .cons (hf hab hcd) (ih h2')

theorem forall₂_foldl {P : γ₁ → γ₂ → Prop} {S : δ₁ → δ₂ → Prop} {f : δ₁ → γ₁ → δ₁}
    {g : δ₂ → γ₂ → δ₂} (hf : ∀ {a b c d}, S a b → P c d → S (f a c) (g b d)) :
    ∀ {xs ys a b}, Forall₂ P xs ys → S a b → S (xs.foldl f a) (ys.foldl g b) := by
  intro xs ys a b h hab
  induction h generalizing a b with
  | nil => exact hab
  | cons hcd _ ih => exact ih (hf hab hcd)

theorem forall₂_getD {P : γ₁ → γ₂ → Prop} :
    ∀ {xs ys} (i : ℕ) {d e}, Forall₂ P xs ys → P d e → P (xs.getD i d) (ys.getD i e) := by
  intro xs ys i d e h hde
  induction h generalizing i with
  | nil => simpa using hde
  | cons hab _ ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

theorem forall₂_flatMap_same {S : δ₁ → δ₂ → Prop} (l : List ι) {f : ι → List δ₁}
    {g : ι → List δ₂} (h : ∀ i ∈ l, Forall₂ S (f i) (g i)) :
    Forall₂ S (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact List.rel_append (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

end lists

/-! ## The model -/

section model

variable {α β M N : Type} [LMNum α] [LMNum β] [LMMat α M] [LMMat β N] {R : α → β → Prop}
  (hR : Respects R)

/-- `MR` relates matrices so that related vectors give related products, and rows are related. -/
structure MatRespects (R : α → β → Prop) (MR : M → N → Prop) : Prop where
  mulVec : ∀ {W W' x x'}, MR W W' → Forall₂ R x x' →
    Forall₂ R (LMMat.mulVec W x) (LMMat.mulVec W' x')
  row : ∀ {W W'} (i : ℕ), MR W W' → Forall₂ R (LMMat.row W i) (LMMat.row W' i)

/-- Related weights of a block, field by field. -/
structure BlockRel (R : α → β → Prop) (MR : M → N → Prop) (b : Block α M) (b' : Block β N) :
    Prop where
  ln1g : Forall₂ R b.ln1g b'.ln1g
  ln1b : Forall₂ R b.ln1b b'.ln1b
  attnW : MR b.attnW b'.attnW
  attnB : Forall₂ R b.attnB b'.attnB
  projW : MR b.projW b'.projW
  projB : Forall₂ R b.projB b'.projB
  ln2g : Forall₂ R b.ln2g b'.ln2g
  ln2b : Forall₂ R b.ln2b b'.ln2b
  fcW : MR b.fcW b'.fcW
  fcB : Forall₂ R b.fcB b'.fcB
  mprojW : MR b.mprojW b'.mprojW
  mprojB : Forall₂ R b.mprojB b'.mprojB

/-- Related weights, field by field. -/
structure ParamsRel (R : α → β → Prop) (MR : M → N → Prop) (P : Params α M) (P' : Params β N) :
    Prop where
  wte : MR P.wte P'.wte
  wpe : MR P.wpe P'.wpe
  blocks : Forall₂ (BlockRel R MR) P.blocks P'.blocks
  lnfG : Forall₂ R P.lnfG P'.lnfG
  lnfB : Forall₂ R P.lnfB P'.lnfB

include hR

omit [LMMat α M] [LMMat β N] in
/-- Matrices as lists of rows carry the relation. -/
theorem listMat_respects : MatRespects (M := List (List α)) (N := List (List β)) R
    (Forall₂ (Forall₂ R)) where
  mulVec hW hx := forall₂_map_map (fun hr => hR.dot hr hx) hW
  row i hW := forall₂_getD i hW .nil

theorem vsum_rel {xs : List α} {ys : List β} (h : Forall₂ R xs ys) : R (vsum xs) (vsum ys) :=
  forall₂_foldl (f := LMNum.add) (g := LMNum.add) (fun h1 h2 => hR.add h1 h2) h hR.zero

theorem vadd_rel {x u : List α} {y v : List β} (h1 : Forall₂ R x y) (h2 : Forall₂ R u v) :
    Forall₂ R (vadd x u) (vadd y v) :=
  forall₂_zipWith (f := LMNum.add) (g := LMNum.add) (fun h1 h2 => hR.add h1 h2) h1 h2

theorem linear_rel {MR : M → N → Prop} (hM : MatRespects R MR) {W : M} {W' : N} {b x : List α}
    {b' x' : List β} (hW : MR W W') (hb : Forall₂ R b b') (hx : Forall₂ R x x') :
    Forall₂ R (linear W b x) (linear W' b' x') :=
  vadd_rel hR (hM.mulVec hW hx) hb

theorem vmax_rel {z : List α} {z' : List β} (h : Forall₂ R z z') : R (vmax z) (vmax z') := by
  cases h with
  | nil => exact hR.zero
  | cons hab hrest =>
    exact forall₂_foldl (f := LMNum.larger) (g := LMNum.larger) (fun h1 h2 => hR.larger h1 h2)
      hrest hab

theorem layerNorm_rel (eps : Rat) {g b x : List α} {g' b' x' : List β} (hg : Forall₂ R g g')
    (hb : Forall₂ R b b') (hx : Forall₂ R x x') :
    Forall₂ R (layerNorm eps g b x) (layerNorm eps g' b' x') := by
  unfold layerNorm
  simp only
  rw [hx.length_eq]
  have hμ := hR.mul (hR.ofRat (1 / (x'.length : Rat))) (vsum_rel hR hx)
  have hd := forall₂_map_map (fun h => hR.add h (hR.neg hμ)) hx
  have hr := hR.rsqrt
    (hR.add (hR.mul (hR.ofRat (1 / (x'.length : Rat))) (hR.dot hd hd)) (hR.ofRat eps))
  apply vadd_rel hR _ hb
  apply forall₂_zipWith _ hd hg
  intro _ _ _ _ h1 h2
  exact hR.mul (hR.mul h1 hr) h2

theorem gelu_rel (cfg : Config) {x : α} {x' : β} (h : R x x') : R (gelu cfg x) (gelu cfg x') := by
  unfold gelu
  exact hR.mul (hR.mul (hR.ofRat _) h) (hR.add (hR.ofRat _) (hR.tanh (hR.mul (hR.ofRat _)
    (hR.add h (hR.mul (hR.ofRat _) (hR.mul h (hR.mul h h)))))))

theorem softmax_rel {z : List α} {z' : List β} (h : Forall₂ R z z') :
    Forall₂ R (softmax z) (softmax z') := by
  unfold softmax
  simp only
  have he := forall₂_map_map (fun h => hR.exp (hR.add h (hR.neg (vmax_rel hR ‹_›)))) h
  exact forall₂_map_map (fun h' => hR.div h' (vsum_rel hR he)) he

omit [LMNum α] [LMNum β] [LMMat α M] [LMMat β N] hR in
theorem slice_rel {x : List α} {x' : List β} (h : Forall₂ R x x') (s n : ℕ) :
    Forall₂ R (slice x s n) (slice x' s n) :=
  List.forall₂_take n (List.forall₂_drop s h)

omit [LMMat α M] [LMMat β N] hR in
theorem column_rel' {vs : List (List α)} {vs' : List (List β)} (hz : R LMNum.zero LMNum.zero)
    (h : Forall₂ (Forall₂ R) vs vs') (j : ℕ) : Forall₂ R (column vs j) (column vs' j) :=
  forall₂_map_map (fun hv => forall₂_getD j hv hz) h

theorem attention_rel {MR : M → N → Prop} (hM : MatRespects R MR) (cfg : Config) {blk : Block α M}
    {blk' : Block β N} (hb : BlockRel R MR blk blk')
    {xs : List (List α)} {xs' : List (List β)} (hx : Forall₂ (Forall₂ R) xs xs') :
    Forall₂ (Forall₂ R) (attention cfg blk xs) (attention cfg blk' xs') := by
  unfold attention
  simp only
  have hq := forall₂_map_map (f := linear blk.attnW blk.attnB) (g := linear blk'.attnW blk'.attnB)
    (fun h => linear_rel hR hM hb.attnW hb.attnB h) hx
  rw [hq.length_eq]
  apply forall₂_map_same
  intro t _
  apply linear_rel hR hM hb.projW hb.projB
  apply forall₂_flatMap_same
  intro h _
  apply forall₂_map_same
  intro j _
  apply hR.dot
  · apply softmax_rel hR
    apply forall₂_map_map _ (List.forall₂_take _ hq)
    intro r r' hr
    exact hR.mul (hR.dot (slice_rel (forall₂_getD t hq .nil) _ _) (slice_rel hr _ _))
      (hR.ofRat _)
  · apply column_rel' hR.zero
    exact forall₂_map_map (fun hr => slice_rel hr _ _) (List.forall₂_take _ hq)

theorem mlp_rel {MR : M → N → Prop} (hM : MatRespects R MR) (cfg : Config) {blk : Block α M}
    {blk' : Block β N} (hb : BlockRel R MR blk blk') {x : List α} {x' : List β}
    (hx : Forall₂ R x x') : Forall₂ R (mlp cfg blk x) (mlp cfg blk' x') :=
  linear_rel hR hM hb.mprojW hb.mprojB
    (forall₂_map_map (f := gelu cfg) (g := gelu cfg) (fun h => gelu_rel hR cfg h)
      (linear_rel hR hM hb.fcW hb.fcB hx))

theorem block_rel {MR : M → N → Prop} (hM : MatRespects R MR) (cfg : Config) {xs : List (List α)}
    {xs' : List (List β)} (hx : Forall₂ (Forall₂ R) xs xs') {blk : Block α M} {blk' : Block β N}
    (hb : BlockRel R MR blk blk') :
    Forall₂ (Forall₂ R) (block cfg xs blk) (block cfg xs' blk') := by
  unfold block
  simp only
  have ha := attention_rel hR hM cfg hb
    (forall₂_map_map (fun h => layerNorm_rel hR cfg.eps hb.ln1g hb.ln1b h) hx)
  have hy := forall₂_zipWith (f := vadd) (g := vadd) (fun h1 h2 => vadd_rel hR h1 h2) hx ha
  exact forall₂_zipWith (f := vadd) (g := vadd) (fun h1 h2 => vadd_rel hR h1 h2) hy
    (forall₂_map_map (fun h => mlp_rel hR hM cfg hb (layerNorm_rel hR cfg.eps hb.ln2g hb.ln2b h))
      hy)

theorem logits_rel {MR : M → N → Prop} (hM : MatRespects R MR) (cfg : Config) {P : Params α M}
    {P' : Params β N} (hP : ParamsRel R MR P P') (toks : List ℕ) :
    Forall₂ (Forall₂ R) (logits cfg P toks) (logits cfg P' toks) := by
  unfold logits
  simp only
  have h0 : Forall₂ (Forall₂ R)
      ((List.range toks.length).map fun t =>
        vadd (LMMat.row P.wte (toks.getD t 0)) (LMMat.row P.wpe t))
      ((List.range toks.length).map fun t =>
        vadd (LMMat.row P'.wte (toks.getD t 0)) (LMMat.row P'.wpe t)) :=
    forall₂_map_same _ fun t _ => vadd_rel hR (hM.row _ hP.wte) (hM.row _ hP.wpe)
  have hs := forall₂_foldl (P := BlockRel R MR) (S := Forall₂ (Forall₂ R)) (f := block cfg)
    (g := block cfg) (fun h1 h2 => block_rel hR hM cfg h1 h2) hP.blocks h0
  apply forall₂_map_map _ hs
  intro _ _ h
  exact hM.mulVec hP.wte (layerNorm_rel hR cfg.eps hP.lnfG hP.lnfB h)

theorem tokenLoss_rel {z : List α} {z' : List β} (h : Forall₂ R z z') (y : ℕ) :
    R (tokenLoss z y) (tokenLoss z' y) := by
  unfold tokenLoss
  simp only
  have hm := vmax_rel hR h
  have he : Forall₂ R (z.map fun zi => LMNum.exp (LMNum.add zi (LMNum.neg (vmax z))))
      (z'.map fun zi => LMNum.exp (LMNum.add zi (LMNum.neg (vmax z')))) := by
    apply forall₂_map_map _ h
    intro _ _ h'
    exact hR.exp (hR.add h' (hR.neg hm))
  exact hR.add (hR.add (hR.log (vsum_rel hR he)) hm) (hR.neg (forall₂_getD y h hR.zero))

theorem seqLoss_rel {MR : M → N → Prop} (hM : MatRespects R MR) (cfg : Config) {P : Params α M}
    {P' : Params β N} (hP : ParamsRel R MR P P') (toks : List ℕ) :
    R (seqLoss cfg P toks) (seqLoss cfg P' toks) := by
  unfold seqLoss
  simp only
  have hz := logits_rel hR hM cfg hP toks
  exact vsum_rel hR (forall₂_map_same _ fun t _ => tokenLoss_rel hR (forall₂_getD t hz .nil) _)

theorem totalLoss_rel {MR : M → N → Prop} (hM : MatRespects R MR) (cfg : Config) {P : Params α M}
    {P' : Params β N} (hP : ParamsRel R MR P P') (data : List (List ℕ)) :
    R (totalLoss cfg P data) (totalLoss cfg P' data) := by
  unfold totalLoss
  exact vsum_rel hR (forall₂_map_same _ fun s _ => seqLoss_rel hR hM cfg hP s)

end model

/-! ## Weights mapped from the same numbers -/

section maps

variable {γ G α β M N : Type} {R : α → β → Prop} {MR : M → N → Prop} {f : γ → α} {g : γ → β}
  {fm : G → M} {gm : G → N}

theorem forall₂_map_of (h : ∀ q, R (f q) (g q)) (l : List γ) : Forall₂ R (l.map f) (l.map g) :=
  forall₂_map_same l fun q _ => h q

theorem blockRel_map (h : ∀ q, R (f q) (g q)) (hm : ∀ W, MR (fm W) (gm W)) (b : Block γ G) :
    BlockRel R MR (b.map f fm) (b.map g gm) :=
  ⟨forall₂_map_of h _, forall₂_map_of h _, hm _, forall₂_map_of h _, hm _, forall₂_map_of h _,
    forall₂_map_of h _, forall₂_map_of h _, hm _, forall₂_map_of h _, hm _, forall₂_map_of h _⟩

theorem paramsRel_map (h : ∀ q, R (f q) (g q)) (hm : ∀ W, MR (fm W) (gm W)) (P : Params γ G) :
    ParamsRel R MR (P.map f fm) (P.map g gm) :=
  ⟨hm _, hm _, forall₂_map_same _ fun b _ => blockRel_map h hm b, forall₂_map_of h _,
    forall₂_map_of h _⟩

/-- Lists of rows mapped entry by entry. -/
theorem forall₂_rows_of (h : ∀ q, R (f q) (g q)) (W : List (List γ)) :
    Forall₂ (Forall₂ R) (W.map (·.map f)) (W.map (·.map g)) :=
  forall₂_map_same W fun r _ => forall₂_map_of h r

end maps

end CompactCheck.LM
