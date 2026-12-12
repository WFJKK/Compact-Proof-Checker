import CompactCheck.LM.Claim

/-!
# The counted language for language models

A proof about a language model's loss is a checker and a theorem that it is sound (`LM/Claim.lean`).
Here the checker is counted, as a network's is (`CountedOps.lean`): it is a function of an
interpreter,

    abbrev LMChecker := (I : LMInterp) → I.M I.N

and has to typecheck for every `I`. Its numbers (`I.N`), matrices (`I.Mat`) and monad (`I.M`) are
abstract, so the checker's own code never looks inside a number: it computes on the weights only
through the interpreter's operations, each charged, and nothing it learns about the weights decides
what it does next. Lists, `Nat` indices, the settings and the token sequences are ordinary Lean,
free, as are the shapes of the matrices and the number of layers: they are public. The bill the
interpreter keeps is the whole cost of the computation on the weights, whatever the checker does.

`countInterp F P` is the interpreter the service runs: numbers are intervals at precision `F`
(`LM/IV.lean`), matrices are packed (`LM/Packed.lean`), the monad is `Billed` (a value and its
bill).
Its charges:

* `ofRat` (a number of the proof), `add`, `mul`, `neg`, `larger`, `hull`: 1 each;
* `exp`, `log`, `rsqrt` (`1 / √x`), `div`, `tanh`: 3 each, as an exponential is charged for
  networks;
* on vectors of length `n`: `dot`, `vsum`, `vmax`, `vadd`, `vmul`, `vshift` (each entry plus a
  number), `vscale` (each entry times a number): `n` each; `vexp`: `3 n`;
* `mulVec W x`: one per multiply-add, `rows × cols`;
* reading the weights (`params`, `row`), `zero`, the shapes, `parMap`: free. Reading the weights is
  charged once per proof, one per parameter (`paramCount`, E), as for networks.

A proof's length is its bill plus E. Brute force (`bruteC`) is the model's forward pass written in
this language, and its length (`bruteLengthC`) is measured the same way: its bill on any weights of
the model's shapes, which `shapeInterp` computes without the arithmetic. A checker never branches on
a number, so its bill depends on the shapes only.

The claim is `LMSoundC D cfg data`: for every precision `F` and every weights `P` of the protected
settings' shapes, the upper end of the interval `D` computes is at least the real loss. The service
checks the theorem in the kernel and runs `D` compiled on the weights it reads
(`lmTarget_of_runC`).
-/

namespace CompactCheck.LM

/-! ## The monad of a counted run -/

/-- A value and the bill for computing it. -/
structure Billed (α : Type) where
  val : α
  bill : Nat

namespace Billed

instance instMonad : Monad Billed where
  pure a := ⟨a, 0⟩
  bind m f := let r := f m.val; ⟨r.val, m.bill + r.bill⟩

@[simp] theorem val_pure {α : Type} (a : α) : (pure a : Billed α).val = a := rfl

@[simp] theorem val_bind {α β : Type} (m : Billed α) (f : α → Billed β) :
    (m >>= f).val = (f m.val).val := rfl

@[simp] theorem val_map {α β : Type} (f : α → β) (m : Billed α) :
    (f <$> m).val = f m.val := rfl

end Billed

/-! ## Loops with actions, for any monad -/

section combinators

variable {M : Type → Type} [Monad M] {α β γ : Type}

/-- `List.map` with an action. -/
def mapC (f : α → M β) : List α → M (List β)
  | [] => pure []
  | a :: l => do
    let b ← f a
    let bs ← mapC f l
    pure (b :: bs)

/-- `List.foldl` with an action. -/
def foldlC (f : β → α → M β) : β → List α → M β
  | b, [] => pure b
  | b, a :: l => do foldlC f (← f b a) l

/-- `List.zipWith` with an action. -/
def zipWithC (f : α → β → M γ) : List α → List β → M (List γ)
  | a :: l, b :: r => do
    let c ← f a b
    let cs ← zipWithC f l r
    pure (c :: cs)
  | _, _ => pure []

/-- `List.flatMap` with an action. -/
def flatMapC (f : α → M (List β)) : List α → M (List β)
  | [] => pure []
  | a :: l => do
    let b ← f a
    let bs ← flatMapC f l
    pure (b ++ bs)

end combinators

section billedLoops

variable {α β γ : Type}

@[simp] theorem val_mapC (f : α → Billed β) (l : List α) :
    (mapC f l).val = l.map fun a => (f a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [mapC, ih]

@[simp] theorem val_foldlC (f : β → α → Billed β) (b : β) (l : List α) :
    (foldlC f b l).val = l.foldl (fun acc a => (f acc a).val) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [foldlC, ih]

@[simp] theorem val_zipWithC (f : α → β → Billed γ) (l : List α) (r : List β) :
    (zipWithC f l r).val = List.zipWith (fun a b => (f a b).val) l r := by
  induction l generalizing r with
  | nil => cases r <;> rfl
  | cons a l ih =>
    cases r with
    | nil => rfl
    | cons b r => simp [zipWithC, ih]

@[simp] theorem val_flatMapC (f : α → Billed (List β)) (l : List α) :
    (flatMapC f l).val = l.flatMap fun a => (f a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [flatMapC, ih]

end billedLoops

/-! ## The hull of two intervals -/

namespace IV

variable {F : ℕ}

/-- The smallest interval holding both. -/
def hull (a b : IV F) : IV F :=
  match a.val, b.val with
  | some (l₁, h₁), some (l₂, h₂) => iv (min l₁ l₂) (max h₁ h₂)
  | _, _ => top

theorem encl_hull_left {a b : IV F} {x : ℝ} (h : Encl a x) : Encl (hull a b) x := by
  obtain ⟨_ | ⟨l₁, h₁⟩⟩ := a
  · exact trivial
  obtain ⟨_ | ⟨l₂, h₂⟩⟩ := b
  · exact trivial
  obtain ⟨h1, h2⟩ := h
  change ((min l₁ l₂ : ℤ) : ℝ) ≤ x * 2 ^ F ∧ x * 2 ^ F ≤ ((max h₁ h₂ : ℤ) : ℝ)
  push_cast
  exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _)⟩

theorem encl_hull_right {a b : IV F} {x : ℝ} (h : Encl b x) : Encl (hull a b) x := by
  obtain ⟨_ | ⟨l₁, h₁⟩⟩ := a
  · exact trivial
  obtain ⟨_ | ⟨l₂, h₂⟩⟩ := b
  · exact trivial
  obtain ⟨h1, h2⟩ := h
  change ((min l₁ l₂ : ℤ) : ℝ) ≤ x * 2 ^ F ∧ x * 2 ^ F ≤ ((max h₁ h₂ : ℤ) : ℝ)
  push_cast
  exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_right _ _)⟩

/-- Anything times zero holds zero: for a checker that wants a number to count only through whether
    it is known (a product with zero is zero, or nothing known). -/
theorem encl_mul_zero (a : IV F) : Encl (mul a (iv 0 0)) 0 := by
  obtain ⟨_ | ⟨l, h⟩⟩ := a
  · exact trivial
  · change Encl (iv (fl F (prodRange l h 0 0).1) (cl F (prodRange l h 0 0).2)) 0
    have e : prodRange l h 0 0 = (0, 0) := by
      unfold prodRange
      split_ifs <;> simp
    rw [e, encl_iv]
    simp [fl, cl, ceilDiv]

/-- The upper end of an interval, as a rational; none for nothing known. -/
def upper (a : IV F) : Option ℚ := a.val.map fun p => (p.2 : ℚ) / 2 ^ F

theorem le_of_upper {a : IV F} {x : ℝ} {b : ℚ} (h : Encl a x) (hb : a.upper = some b) :
    x ≤ b := by
  unfold upper at hb
  rcases ha : a.val with _ | ⟨l, u⟩
  · simp [ha] at hb
  simp only [ha, Option.map_some, Option.some.injEq] at hb
  subst hb
  simp only [Encl, ha] at h
  have hU := (U_pos (F := F))
  push_cast
  rw [le_div_iff₀ hU]
  exact h.2

end IV

/-! ## The interface -/

/-- An interpreter of the counted language for language models. A checker is a function of one of
    these: it can use the operations below and ordinary Lean on lists, `Nat` indices, the settings
    and the token sequences, and nothing else about `N`, `Mat` or `M`. The charges named are those
    of `countInterp`. -/
structure LMInterp : Type 1 where
  /-- A number of the model, or computed from its weights. -/
  N : Type
  /-- A matrix of the model. -/
  Mat : Type
  /-- The monad of the computation. -/
  M : Type → Type
  monad : Monad M
  /-- Zero, free. -/
  zero : N
  /-- A rational number of the proof: 1. -/
  ofRat : Rat → M N
  /-- Arithmetic: 1 each. `hull a b` holds both (over intervals, the smallest interval that
      does). -/
  add : N → N → M N
  mul : N → N → M N
  neg : N → M N
  larger : N → N → M N
  hull : N → N → M N
  /-- 3 each. `rsqrt x` is `1 / √x`. -/
  exp : N → M N
  log : N → M N
  rsqrt : N → M N
  div : N → N → M N
  tanh : N → M N
  /-- Vectors of length `n`: `n` each (`dot` and the entrywise ones over the common length), `vexp`
      `3 n`. `vshift x c` adds `c` to each entry, `vscale x c` multiplies each by `c`. -/
  dot : List N → List N → M N
  vsum : List N → M N
  vmax : List N → M N
  vadd : List N → List N → M (List N)
  vmul : List N → List N → M (List N)
  vshift : List N → N → M (List N)
  vscale : List N → N → M (List N)
  vexp : List N → M (List N)
  /-- `W x`: one per multiply-add, `rows × cols`. -/
  mulVec : Mat → List N → M (List N)
  /-- Row `i` of a matrix (empty if there is none), free: reading the weights is charged once. -/
  row : Mat → Nat → List N
  /-- The shape of a matrix, free. -/
  rows : Mat → Nat
  cols : Mat → Nat
  /-- `mapC`, its runs in parallel where the interpreter can: free, and billed as `mapC`. -/
  parMap : {α β : Type} → (α → M β) → List α → M (List β)
  /-- The weights, free (charged once per proof, one per parameter). -/
  params : Params N Mat

instance LMInterp.instMonadM (I : LMInterp) : Monad I.M := I.monad

/-- A checker: a number computed from the weights through any interpreter. Over intervals, its upper
    end is the bound claimed on the total loss. -/
abbrev LMChecker := (I : LMInterp) → I.M I.N

/-! ## The interpreter the service runs -/

/-- Intervals at precision `F`, packed matrices, the weights `P`, and the bill. -/
abbrev countInterp (F : ℕ) (P : PParams) : LMInterp where
  N := IV F
  Mat := PMat
  M := Billed
  monad := Billed.instMonad
  zero := (LMNum.zero : IV F)
  ofRat q := ⟨LMNum.ofRat q, 1⟩
  add a b := ⟨LMNum.add a b, 1⟩
  mul a b := ⟨LMNum.mul a b, 1⟩
  neg a := ⟨LMNum.neg a, 1⟩
  larger a b := ⟨LMNum.larger a b, 1⟩
  hull a b := ⟨IV.hull a b, 1⟩
  exp a := ⟨LMNum.exp a, 3⟩
  log a := ⟨LMNum.log a, 3⟩
  rsqrt a := ⟨LMNum.rsqrt a, 3⟩
  div a b := ⟨LMNum.div a b, 3⟩
  tanh a := ⟨LMNum.tanh a, 3⟩
  dot x y := ⟨LMNum.dot x y, min x.length y.length⟩
  vsum x := ⟨vsum x, x.length⟩
  vmax x := ⟨vmax x, x.length⟩
  vadd x y := ⟨vadd x y, min x.length y.length⟩
  vmul x y := ⟨List.zipWith LMNum.mul x y, min x.length y.length⟩
  vshift x c := ⟨x.map fun a => LMNum.add a c, x.length⟩
  vscale x c := ⟨x.map fun a => LMNum.mul a c, x.length⟩
  vexp x := ⟨x.map LMNum.exp, 3 * x.length⟩
  mulVec W x := ⟨LMMat.mulVec W x, W.rows * min W.cols x.length⟩
  row W i := LMMat.row W i
  rows W := W.rows
  cols W := W.cols
  parMap f l :=
    let rs := (l.map fun a => Task.spawn fun _ => f a).map Task.get
    ⟨rs.map Billed.val, (rs.map Billed.bill).sum⟩
  params := ivPParams F P

/-- A checker's run on the weights `P` at precision `F`: its interval and its bill. -/
def runC (D : LMChecker) (F : ℕ) (P : PParams) : Billed (IV F) := D (countInterp F P)

theorem countInterp_parMap_val {F : ℕ} {P : PParams} {α β : Type}
    (f : α → Billed β) (l : List α) :
    ((countInterp F P).parMap f l).val = l.map fun a => (f a).val := by
  simp only [List.map_map]
  rfl

/-- The bill of a run on any weights of `P`'s shapes, without the arithmetic: numbers carry
    nothing, matrices their shapes. -/
def shapeInterp (P : PParams) : LMInterp where
  N := Unit
  Mat := Nat × Nat
  M := Billed
  monad := Billed.instMonad
  zero := ()
  ofRat _ := ⟨(), 1⟩
  add _ _ := ⟨(), 1⟩
  mul _ _ := ⟨(), 1⟩
  neg _ := ⟨(), 1⟩
  larger _ _ := ⟨(), 1⟩
  hull _ _ := ⟨(), 1⟩
  exp _ := ⟨(), 3⟩
  log _ := ⟨(), 3⟩
  rsqrt _ := ⟨(), 3⟩
  div _ _ := ⟨(), 3⟩
  tanh _ := ⟨(), 3⟩
  dot x y := ⟨(), min x.length y.length⟩
  vsum x := ⟨(), x.length⟩
  vmax x := ⟨(), x.length⟩
  vadd x y := ⟨List.replicate (min x.length y.length) (), min x.length y.length⟩
  vmul x y := ⟨List.replicate (min x.length y.length) (), min x.length y.length⟩
  vshift x _ := ⟨List.replicate x.length (), x.length⟩
  vscale x _ := ⟨List.replicate x.length (), x.length⟩
  vexp x := ⟨List.replicate x.length (), 3 * x.length⟩
  mulVec W x := ⟨List.replicate W.1 (), W.1 * min W.2 x.length⟩
  row W i := if i < W.1 then List.replicate W.2 () else []
  rows W := W.1
  cols W := W.2
  parMap f l := mapC f l
  params := P.map (fun _ => ()) fun W => (W.rows, W.cols)

/-! ## Brute force in the counted language

The model's forward pass (`LM/Model.lean`) written for any interpreter: the same computation, with
its constants made once (GELU's four, attention's divisor per layer) and its loops over long vectors
as vector operations. Over `countInterp` its value is the forward pass over intervals
(`bruteC_val`),
so its soundness is brute force's (`bruteC_sound`). -/

section mirror

variable (I : LMInterp)

/-- `W x + b`. -/
def linearC (W : I.Mat) (b x : List I.N) : I.M (List I.N) := do
  I.vadd (← I.mulVec W x) b

def layerNormC (eps : Rat) (g b x : List I.N) : I.M (List I.N) := do
  let n ← I.ofRat (1 / (x.length : Rat))
  let μ ← I.mul n (← I.vsum x)
  let d ← I.vshift x (← I.neg μ)
  let v ← I.mul n (← I.dot d d)
  let r ← I.rsqrt (← I.add v (← I.ofRat eps))
  I.vadd (← I.vmul (← I.vscale d r) g) b

/-- GELU's constants: `1/2`, `1`, `√(2/π)` and `0.044715` as the settings hold them. -/
structure GeluK (N : Type) where
  half : N
  one : N
  c : N
  a : N

def geluK (cfg : Config) : I.M (GeluK I.N) := do
  pure ⟨← I.ofRat (1 / 2), ← I.ofRat 1, ← I.ofRat cfg.geluC, ← I.ofRat cfg.geluA⟩

def geluC (k : GeluK I.N) (x : I.N) : I.M I.N := do
  let x3 ← I.mul x (← I.mul x x)
  let u ← I.add x (← I.mul k.a x3)
  let t ← I.tanh (← I.mul k.c u)
  I.mul (← I.mul k.half x) (← I.add k.one t)

def softmaxC (z : List I.N) : I.M (List I.N) := do
  let m ← I.vmax z
  let e ← I.vexp (← I.vshift z (← I.neg m))
  let s ← I.vsum e
  mapC (fun ei => I.div ei s) e

/-- Entry `j` of every vector. -/
def columnC (vs : List (List I.N)) (j : Nat) : List I.N := vs.map fun v => v.getD j I.zero

def attentionC (cfg : Config) (blk : Block I.N I.Mat) (xs : List (List I.N)) :
    I.M (List (List I.N)) := do
  let dh := cfg.dModel / cfg.heads
  let qkv ← mapC (linearC I blk.attnW blk.attnB) xs
  let c ← I.ofRat (1 / cfg.attnDiv)
  mapC (fun t => do
    let seen := qkv.take (t + 1)
    let row := qkv.getD t []
    let heads ← flatMapC (fun h => do
      let q := slice row (h * dh) dh
      let scores ← mapC (fun r => do
        I.mul (← I.dot q (slice r (cfg.dModel + h * dh) dh)) c) seen
      let p ← softmaxC I scores
      let vs := seen.map fun r => slice r (2 * cfg.dModel + h * dh) dh
      mapC (fun j => I.dot p (columnC I vs j)) (List.range dh)) (List.range cfg.heads)
    linearC I blk.projW blk.projB heads) (List.range qkv.length)

def mlpC (k : GeluK I.N) (blk : Block I.N I.Mat) (x : List I.N) : I.M (List I.N) := do
  let h ← linearC I blk.fcW blk.fcB x
  linearC I blk.mprojW blk.mprojB (← mapC (geluC I k) h)

def blockC (cfg : Config) (k : GeluK I.N) (xs : List (List I.N)) (blk : Block I.N I.Mat) :
    I.M (List (List I.N)) := do
  let a ← attentionC I cfg blk (← mapC (layerNormC I cfg.eps blk.ln1g blk.ln1b) xs)
  let ys ← zipWithC I.vadd xs a
  let m ← mapC (fun y => do mlpC I k blk (← layerNormC I cfg.eps blk.ln2g blk.ln2b y)) ys
  zipWithC I.vadd ys m

def logitsC (cfg : Config) (k : GeluK I.N) (toks : List Nat) : I.M (List (List I.N)) := do
  let P := I.params
  let x0 ← mapC (fun t => I.vadd (I.row P.wte (toks.getD t 0)) (I.row P.wpe t))
    (List.range toks.length)
  let xs ← foldlC (blockC I cfg k) x0 P.blocks
  mapC (fun x => do I.mulVec P.wte (← layerNormC I cfg.eps P.lnfG P.lnfB x)) xs

def tokenLossC (z : List I.N) (y : Nat) : I.M I.N := do
  let m ← I.vmax z
  let e ← I.vexp (← I.vshift z (← I.neg m))
  let l ← I.log (← I.vsum e)
  I.add (← I.add l m) (← I.neg (z.getD y I.zero))

def seqLossC (cfg : Config) (k : GeluK I.N) (toks : List Nat) : I.M I.N := do
  let z ← logitsC I cfg k toks
  I.vsum (← mapC (fun t => tokenLossC I (z.getD t []) (toks.getD (t + 1) 0))
    (List.range (toks.length - 1)))

end mirror

/-- Brute force: the total loss, each sequence's in parallel where the interpreter can. -/
def bruteC (cfg : Config) (data : List (List Nat)) : LMChecker := fun I => do
  let k ← geluK I cfg
  I.vsum (← I.parMap (seqLossC I cfg k) data)

/-! ## Over intervals, brute force is the forward pass -/

section values

variable {F : ℕ} {P : PParams}

local notation "I₀" => countInterp F P

theorem linearC_val (W : PMat) (b x : List (IV F)) :
    (linearC I₀ W b x).val = linear W b x := rfl

theorem layerNormC_val (eps : Rat) (g b x : List (IV F)) :
    (layerNormC I₀ eps g b x).val = layerNorm eps g b x := by
  simp only [layerNormC, layerNorm, Billed.val_bind, List.zipWith_map_left]

/-- GELU's constants over intervals. -/
def geluKIV (cfg : Config) : GeluK (IV F) :=
  ⟨LMNum.ofRat (1 / 2), LMNum.ofRat 1, LMNum.ofRat cfg.geluC, LMNum.ofRat cfg.geluA⟩

theorem geluK_val (cfg : Config) : (geluK I₀ cfg).val = geluKIV cfg := rfl

theorem geluC_val (cfg : Config) (x : IV F) : (geluC I₀ (geluKIV cfg) x).val = gelu cfg x := rfl

theorem softmaxC_val (z : List (IV F)) : (softmaxC I₀ z).val = softmax z := by
  simp only [softmaxC, softmax, Billed.val_bind, val_mapC, List.map_map]
  rfl

theorem columnC_eq (vs : List (List (IV F))) (j : Nat) : columnC I₀ vs j = column vs j := rfl

theorem attentionC_val (cfg : Config) (blk : Block (IV F) PMat) (xs : List (List (IV F))) :
    (attentionC I₀ cfg blk xs).val = attention cfg blk xs := by
  simp only [attentionC, attention, Billed.val_bind, val_mapC, val_flatMapC, softmaxC_val,
    linearC_val, columnC_eq, List.length_map]

theorem mlpC_val (cfg : Config) (blk : Block (IV F) PMat) (x : List (IV F)) :
    (mlpC I₀ (geluKIV cfg) blk x).val = mlp cfg blk x := by
  simp only [mlpC, mlp, Billed.val_bind, val_mapC, linearC_val, geluC_val]

theorem blockC_val (cfg : Config) (xs : List (List (IV F))) (blk : Block (IV F) PMat) :
    (blockC I₀ cfg (geluKIV cfg) xs blk).val = block cfg xs blk := by
  simp only [blockC, block, Billed.val_bind, val_mapC, val_zipWithC, layerNormC_val,
    attentionC_val, mlpC_val]

theorem logitsC_val (cfg : Config) (toks : List Nat) :
    (logitsC I₀ cfg (geluKIV cfg) toks).val = logits cfg (ivPParams F P) toks := by
  simp only [logitsC, logits, Billed.val_bind, val_mapC, val_foldlC, blockC_val, layerNormC_val]

theorem tokenLossC_val (z : List (IV F)) (y : Nat) : (tokenLossC I₀ z y).val = tokenLoss z y := by
  simp only [tokenLossC, tokenLoss, Billed.val_bind, List.map_map]
  rfl

theorem seqLossC_val (cfg : Config) (toks : List Nat) :
    (seqLossC I₀ cfg (geluKIV cfg) toks).val = seqLoss cfg (ivPParams F P) toks := by
  simp only [seqLossC, seqLoss, Billed.val_bind, val_mapC, logitsC_val, tokenLossC_val]

theorem bruteC_val (cfg : Config) (data : List (List Nat)) :
    (runC (bruteC cfg data) F P).val = totalLoss cfg (ivPParams F P) data := by
  simp only [runC, bruteC, Billed.val_bind, geluK_val, List.map_map, totalLoss]
  congr 1
  apply List.map_congr_left
  intro s _
  exact seqLossC_val cfg s

end values

/-! ## The claim -/

/-- A counted checker is sound if, at every precision and on every weights of the settings' shapes,
    the upper end of what it computes is at least the real total loss. -/
def LMSoundC (D : LMChecker) (cfg : Config) (data : List (List ℕ)) : Prop :=
  ∀ (F : ℕ) (P : PParams) (b : ℚ), PWellFormed cfg P data →
    (runC D F P).val.upper = some b → realTotalLoss cfg P.toQ data ≤ b

/-- A sound checker's run on the actual weights proves the claim about them. -/
theorem lmTarget_of_runC {D : LMChecker} {cfg : Config} {data : List (List ℕ)} {F : ℕ}
    {P : PParams} {b : ℚ} (hs : LMSoundC D cfg data) (hw : PWellFormed cfg P data)
    (hr : (runC D F P).val.upper = some b) : LMTarget cfg data b P :=
  ⟨pWellFormed_toQ hw, hs F P b hw hr⟩

/-- Over intervals, the forward pass encloses the real loss (`LM/Rel.lean`, `LM/Packed.lean`). -/
theorem encl_totalLoss (F : ℕ) (cfg : Config) (P : PParams) (data : List (List ℕ)) :
    Encl (totalLoss cfg (ivPParams F P) data) (realTotalLoss cfg P.toQ data) :=
  totalLoss_rel respects_encl IV.packed_respects cfg (paramsRel_packed F P) data

theorem bruteC_sound (cfg : Config) (data : List (List ℕ)) :
    LMSoundC (bruteC cfg data) cfg data := by
  intro F P b _ hb
  rw [bruteC_val] at hb
  exact IV.le_of_upper (encl_totalLoss F cfg P data) hb

/-! ## Length -/

/-- Brute force's bill on weights of `P`'s shapes. -/
def bruteBill (cfg : Config) (data : List (List ℕ)) (P : PParams) : ℕ :=
  (bruteC cfg data (shapeInterp P)).bill

/-- Brute force's length: reading the weights (`paramCount`) and its bill. -/
def bruteLengthC (cfg : Config) (data : List (List ℕ)) (P : PParams) : ℕ :=
  paramCount P + bruteBill cfg data P

end CompactCheck.LM
