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
and its length against brute force's. The open lane uses the counted form of this
(`LMSoundC`, `LM/Counted.lean`), where a proof's length is its own bill; `LMSound` is what a run
of brute force outside the counted language (`lmcheck`) proves.

## Length

Reading the weights costs one per parameter (`paramCount`), as for networks. The rest of a proof's
length is its bill in the counted language (`LM/Counted.lean`), where brute force's is measured too.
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

end CompactCheck.LM
