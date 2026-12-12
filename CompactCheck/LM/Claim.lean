import CompactCheck.LM.Packed

/-!
# Claims about a language model's loss, for the open lane

What a proof about a language model proves, in the form the open lane uses for networks (its
policy v15: the soundness theorem in the kernel, the run on the weights by compiled code), so that
the weights never have to be a Lean module:

* `LMTarget cfg data b P`: the claim, `WellFormed ∧ realTotalLoss ≤ b`, about the weights `P`.
* `LMSound D cfg data`: a checker `D` is sound if, for every weights `P`, a bound it returns is a
  claim. This is the statement the kernel checks; it never mentions the actual weights.
* `lmTarget_of_run`: a sound checker that returns `b` on the actual weights proves the claim
  about them. The service evaluates `D` on the weights it reads, compiled, as it does for
  networks.

`bruteLM` is brute force, `lossBoundsPacked`, with its soundness (`bruteLM_sound`). A compact
proof is another checker with its own soundness theorem, scored by its bound (lower is better)
and its length against brute force's (`bruteLength`).

## Length

As for networks (cost-v4): reading the weights costs one per parameter (`paramCount`), and
computing with them one per multiply-add, comparison or other arithmetic operation, 3 per `exp`.
`bruteLength` counts a forward pass per sequence that way: per token and layer, the two
LayerNorms (`8d` each), the joint map to queries, keys and values (`3d² + 3d`), each head's
scores, softmax and values on the positions so far (`t (2 d_h + 5)` at position `t`), the output
map (`d² + d`), the MLP (`2 d m + m + d`, and `8m` for GELU), and the two residual sums (`2d`); then
the final LayerNorm (`8d`), the logits (`V d`) and the loss (`5V`).
-/

namespace CompactCheck.LM

/-- The claim about weights `P`: GPT-2's shapes, and a total loss of at most `b`. -/
def LMTarget (cfg : Config) (data : List (List ℕ)) (b : ℚ) (P : PParams) : Prop :=
  WellFormed cfg P.toQ data ∧ realTotalLoss cfg P.toQ data ≤ b

/-- A checker is sound if every bound it returns, on any weights, is a claim about them. -/
def LMSound (D : PParams → Option ℚ) (cfg : Config) (data : List (List ℕ)) : Prop :=
  ∀ (P : PParams) (b : ℚ), D P = some b → LMTarget cfg data b P

/-- A sound checker's run on the actual weights proves the claim about them. -/
theorem lmTarget_of_run {D : PParams → Option ℚ} {cfg : Config} {data : List (List ℕ)}
    {P : PParams} {b : ℚ} (hs : LMSound D cfg data) (hr : D P = some b) : LMTarget cfg data b P :=
  hs P b hr

/-- Brute force at precision `F`: the upper bound of `lossBoundsPacked`. -/
def bruteLM (F : ℕ) (cfg : Config) (data : List (List ℕ)) (P : PParams) : Option ℚ :=
  (lossBoundsPacked F cfg P data).map Prod.snd

theorem bruteLM_sound (F : ℕ) (cfg : Config) (data : List (List ℕ)) :
    LMSound (bruteLM F cfg data) cfg data := by
  intro P b h
  unfold bruteLM at h
  obtain ⟨⟨lo, hi⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
  simp only at h2
  subst h2
  obtain ⟨hw, -, hhi⟩ := lossBoundsPacked_sound h1
  exact ⟨hw, hhi⟩

/-- The number of parameters: what reading the weights costs. -/
def paramCount (P : PParams) : ℕ :=
  let m (W : PMat) := W.rows * W.cols
  m P.wte + m P.wpe + P.lnfG.length + P.lnfB.length +
    (P.blocks.map fun b => b.ln1g.length + b.ln1b.length + m b.attnW + b.attnB.length +
      m b.projW + b.projB.length + b.ln2g.length + b.ln2b.length + m b.fcW + b.fcB.length +
      m b.mprojW + b.mprojB.length).sum

/-- The operations of one forward pass over a sequence of `T` tokens, with the loss. -/
def forwardOps (cfg : Config) (P : PParams) (T : ℕ) : ℕ :=
  let d := cfg.dModel
  let dh := d / cfg.heads
  let V := P.wte.rows
  let attn := cfg.heads * (2 * dh + 5) * (T * (T + 1) / 2)
  let perLayer (b : Block ℚ PMat) :=
    let m := b.fcB.length
    T * (8 * d + 3 * d * d + 3 * d + d * d + d + 8 * d + 2 * d * m + m + d + 8 * m + 2 * d) + attn
  (P.blocks.map perLayer).sum + T * (8 * d + V * d + 5 * V)

/-- Brute force's length: reading the weights, and a forward pass per sequence. -/
def bruteLength (cfg : Config) (P : PParams) (data : List (List ℕ)) : ℕ :=
  paramCount P + (data.map fun s => forwardOps cfg P s.length).sum

end CompactCheck.LM
