/-!
# A GPT-2 language model, for any number type

The forward pass of a GPT-2 model and its next-token loss, written once for any number type with the
operations of `LMNum`. Over the real numbers, with the real `exp`, `log`, `√` and `tanh` and the
weights read exactly, it is the spec (`LM/Spec.lean`). Over intervals (`LM/IV.lean`) every
operation encloses the real result, and so does the whole forward pass (`LM/Rel.lean`).

The model is GPT-2's (Radford et al. 2019; Hugging Face's `GPT2LMHeadModel` in evaluation mode):

* the input at position `t` is the embedding of its token plus the embedding of `t`;
* each block adds causal multi-head attention of the LayerNorm of its input, then a two-layer
  MLP with GPT-2's GELU of the LayerNorm of that;
* the logits are the final LayerNorm times the token embeddings (the unembedding is tied);
* the loss at position `t` is `-log softmax(logits_t)[token_{t+1}]`, in nats.

Vectors are lists. A matrix is anything with a product with a vector and a lookup of a row
(`LMMat`): for the spec the list of its rows (`listMat`), with the rows as the outputs of
`x ↦ W x + b` (the exporter transposes GPT-2's `Conv1D` weights, which are stored input by
output); for the checker of large models packed integers (`LM/Packed.lean`). Shapes are not checked
here: `WellFormed` in `LM/Spec.lean` says which shapes a model and a dataset must have.

The numbers in GPT-2's code are rationals of the settings, as the floats the code holds: the
LayerNorm `ε`, the attention divisor `√(d_head)`, and GELU's `√(2/π)` and `0.044715`.

This file uses only core Lean.
-/

namespace CompactCheck.LM

/-- The operations the model uses. -/
class LMNum (α : Type) where
  zero : α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  /-- A rational number: a weight, or a constant of the model. -/
  ofRat : Rat → α
  /-- `Σᵢ xᵢ yᵢ` over the common length of the two lists. -/
  dot : List α → List α → α
  /-- The larger of two numbers. -/
  larger : α → α → α
  exp : α → α
  log : α → α
  /-- `1 / √x`. -/
  rsqrt : α → α
  div : α → α → α
  tanh : α → α

/-- What the model needs of a matrix: its product with a vector, the rows being the outputs, and
    its row `i` (empty if there is none). -/
class LMMat (α : Type) (M : Type) where
  mulVec : M → List α → List α
  row : M → Nat → List α

/-- The model's settings that are not in the shapes of its weights. -/
structure Config where
  /-- The number of attention heads; each has `dModel / heads` dimensions. -/
  heads : Nat
  /-- The width of the residual stream. -/
  dModel : Nat
  /-- The `ε` of every LayerNorm, as the float the model's code holds. -/
  eps : Rat
  /-- Attention scores are divided by this, `√(dModel / heads)` in GPT-2, as the model's code holds
      it. -/
  attnDiv : Rat
  /-- GELU's `√(2/π)`, as the float the model's code holds. -/
  geluC : Rat
  /-- GELU's `0.044715`, as the float the model's code holds. -/
  geluA : Rat
deriving Repr

/-- The weights of one block: two LayerNorms (gain and bias), the attention's joint map to queries,
    keys and values and its output map, and the MLP's two maps. -/
structure Block (α M : Type) where
  ln1g : List α
  ln1b : List α
  /-- `3 dModel` rows: the queries, then the keys, then the values, each head's after the one
      before. -/
  attnW : M
  attnB : List α
  projW : M
  projB : List α
  ln2g : List α
  ln2b : List α
  fcW : M
  fcB : List α
  mprojW : M
  mprojB : List α

/-- All the weights: token embeddings (one row per token, also the unembedding), position
    embeddings (one row per position), the blocks in order, and the final LayerNorm. -/
structure Params (α M : Type) where
  wte : M
  wpe : M
  blocks : List (Block α M)
  lnfG : List α
  lnfB : List α

/-- The same weights with `f` applied to each number of a vector and `g` to each matrix. -/
def Block.map {α β M N : Type} (f : α → β) (g : M → N) (b : Block α M) : Block β N :=
  ⟨b.ln1g.map f, b.ln1b.map f, g b.attnW, b.attnB.map f, g b.projW, b.projB.map f, b.ln2g.map f,
    b.ln2b.map f, g b.fcW, b.fcB.map f, g b.mprojW, b.mprojB.map f⟩

/-- The same weights with `f` applied to each number of a vector and `g` to each matrix. -/
def Params.map {α β M N : Type} (f : α → β) (g : M → N) (p : Params α M) : Params β N :=
  ⟨g p.wte, g p.wpe, p.blocks.map (Block.map f g), p.lnfG.map f, p.lnfB.map f⟩

section model

variable {α : Type} [LMNum α]

open LMNum

/-- A matrix as the list of its rows. -/
instance listMat : LMMat α (List (List α)) where
  mulVec W x := W.map fun r => dot r x
  row W i := W.getD i []

variable {M : Type} [LMMat α M]

/-- `Σᵢ xᵢ`. -/
def vsum (xs : List α) : α := xs.foldl add zero

/-- Entrywise sum. -/
def vadd (x y : List α) : List α := List.zipWith add x y

/-- `W x + b`. -/
def linear (W : M) (b x : List α) : List α := vadd (LMMat.mulVec W x) b

/-- The largest entry (`zero` for no entries). -/
def vmax : List α → α
  | [] => zero
  | a :: rest => rest.foldl larger a

/-- LayerNorm with gain `g` and bias `b`: `(x - μ) / √(σ² + ε) * g + b`, with `μ` the mean of `x`
    and `σ²` the mean of `(x - μ)²`. -/
def layerNorm (eps : Rat) (g b x : List α) : List α :=
  let n := ofRat (1 / (x.length : Rat))
  let μ := mul n (vsum x)
  let d := x.map fun xi => add xi (neg μ)
  let v := mul n (dot d d)
  let r := rsqrt (add v (ofRat eps))
  vadd (List.zipWith (fun di gi => mul (mul di r) gi) d g) b

/-- GPT-2's GELU: `x / 2 * (1 + tanh (c (x + a x³)))`, with `c = √(2/π)` and `a = 0.044715` as the
    model's code holds them. -/
def gelu (cfg : Config) (x : α) : α :=
  mul (mul (ofRat (1 / 2)) x)
    (add (ofRat 1) (tanh (mul (ofRat cfg.geluC) (add x (mul (ofRat cfg.geluA) (mul x (mul x x)))))))

/-- Softmax: `exp (zᵢ - m) / Σⱼ exp (zⱼ - m)` with `m` the largest entry, which is
    `exp zᵢ / Σⱼ exp zⱼ` over the reals. -/
def softmax (z : List α) : List α :=
  let m := vmax z
  let e := z.map fun zi => exp (add zi (neg m))
  let s := vsum e
  e.map fun ei => div ei s

/-- Entries `start, ..., start + len - 1`. -/
def slice (x : List α) (start len : Nat) : List α := (x.drop start).take len

/-- Entry `j` of every vector. -/
def column (vs : List (List α)) (j : Nat) : List α := vs.map fun v => v.getD j zero

/-- Causal multi-head attention on the sequence `xs` (one vector per position, already through
    the block's first LayerNorm), with its output map. Position `t` attends to positions
    `0, ..., t`: head `h`'s query at `t` is entries `h dₕ, ..., (h + 1) dₕ - 1` of the joint map at
    `t`, its keys and values are the same entries of the next two thirds at every position up to
    `t`, and its scores are the query's products with the keys divided by `attnDiv`. Each head
    outputs the softmax-weighted sum of its values; the heads' outputs are concatenated in order
    and go through the output map. -/
def attention (cfg : Config) (blk : Block α M) (xs : List (List α)) : List (List α) :=
  let dh := cfg.dModel / cfg.heads
  let qkv := xs.map (linear blk.attnW blk.attnB)
  let c := ofRat (1 / cfg.attnDiv)
  (List.range qkv.length).map fun t =>
    let seen := qkv.take (t + 1)
    let row := qkv.getD t []
    let heads := (List.range cfg.heads).flatMap fun h =>
      let q := slice row (h * dh) dh
      let scores := seen.map fun r => mul (dot q (slice r (cfg.dModel + h * dh) dh)) c
      let p := softmax scores
      let vs := seen.map fun r => slice r (2 * cfg.dModel + h * dh) dh
      (List.range dh).map fun j => dot p (column vs j)
    linear blk.projW blk.projB heads

/-- The MLP: GELU between the two linear maps. -/
def mlp (cfg : Config) (blk : Block α M) (x : List α) : List α :=
  linear blk.mprojW blk.mprojB ((linear blk.fcW blk.fcB x).map (gelu cfg))

/-- One block on the whole sequence: `x + attention (LN₁ x)`, then `y + mlp (LN₂ y)` at each
    position. -/
def block (cfg : Config) (xs : List (List α)) (blk : Block α M) : List (List α) :=
  let a := attention cfg blk (xs.map (layerNorm cfg.eps blk.ln1g blk.ln1b))
  let ys := List.zipWith vadd xs a
  List.zipWith vadd ys (ys.map fun y => mlp cfg blk (layerNorm cfg.eps blk.ln2g blk.ln2b y))

/-- The logits at every position of the token sequence `toks`. -/
def logits (cfg : Config) (P : Params α M) (toks : List Nat) : List (List α) :=
  let x0 := (List.range toks.length).map fun t =>
    vadd (LMMat.row P.wte (toks.getD t 0)) (LMMat.row P.wpe t)
  let xs := P.blocks.foldl (block cfg) x0
  xs.map fun x => LMMat.mulVec P.wte (layerNorm cfg.eps P.lnfG P.lnfB x)

/-- The loss of logits `z` on the label `y`: `-log softmax(z)[y] = log Σᵢ exp (zᵢ - m) + m - z_y`,
    with `m` the largest logit. -/
def tokenLoss (z : List α) (y : Nat) : α :=
  let m := vmax z
  add (add (log (vsum (z.map fun zi => exp (add zi (neg m))))) m) (neg (z.getD y zero))

/-- The sum of the next-token losses on a sequence: at each position but the last, the loss of
    its logits on the next token. -/
def seqLoss (cfg : Config) (P : Params α M) (toks : List Nat) : α :=
  let z := logits cfg P toks
  vsum ((List.range (toks.length - 1)).map fun t => tokenLoss (z.getD t []) (toks.getD (t + 1) 0))

/-- The sum of the next-token losses over a dataset of sequences. -/
def totalLoss (cfg : Config) (P : Params α M) (data : List (List Nat)) : α :=
  vsum (data.map (seqLoss cfg P))

end model

end CompactCheck.LM
