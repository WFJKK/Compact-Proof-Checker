import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CompactCheck.LM.Model

/-!
# The spec of a language model's loss

This is the file a reader has to trust for language models, with `LM/Model.lean`, which it uses
over the real numbers. A claim about a model and a dataset is

    WellFormed cfg P data ∧ realTotalLoss cfg P data ≤ B

for a rational `B`: the weights and the dataset have GPT-2's shapes, and the sum of the
next-token losses (in nats) over every predicted token of the dataset, computed over the reals
with the exact weights, is at most `B`. The mean loss per token is then at most `B / tokens`.

The weights are the model's float weights, which are rational numbers, read as real numbers; so
are the numbers in the model's code, which it holds as floats: `eps`, `attnDiv`, and GELU's `geluC`
(`math.sqrt(2 / math.pi)`) and `geluA` (`0.044715`). A matrix is the list of its rows.
-/

namespace CompactCheck.LM

/-- The weights as rational numbers, each matrix the list of its rows. -/
abbrev QParams := Params ℚ (List (List ℚ))

noncomputable section

/-- The real numbers with the real operations. -/
instance realLM : LMNum ℝ where
  zero := 0
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  ofRat q := q
  dot x y := (List.zipWith (· * ·) x y).sum
  larger := max
  exp := Real.exp
  log := Real.log
  rsqrt v := 1 / Real.sqrt v
  div := (· / ·)
  tanh := Real.tanh

/-- The weights as real numbers. -/
def realParams (P : QParams) : Params ℝ (List (List ℝ)) :=
  P.map (fun q : ℚ => (q : ℝ)) fun W => W.map (·.map fun q : ℚ => (q : ℝ))

/-- The sum of the next-token losses over the dataset, over the reals. -/
def realTotalLoss (cfg : Config) (P : QParams) (data : List (List ℕ)) : ℝ :=
  totalLoss cfg (realParams P) data

end

/-- `m` rows of `n` entries each. -/
def IsMatrix {α : Type} (W : List (List α)) (m n : ℕ) : Prop :=
  W.length = m ∧ ∀ r ∈ W, r.length = n

instance {α : Type} (W : List (List α)) (m n : ℕ) : Decidable (IsMatrix W m n) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A block of width `d` with an MLP of width `blk.fcB.length`. -/
def Block.WellFormed {α : Type} (d : ℕ) (blk : Block α (List (List α))) : Prop :=
  blk.ln1g.length = d ∧ blk.ln1b.length = d ∧ IsMatrix blk.attnW (3 * d) d ∧
    blk.attnB.length = 3 * d ∧ IsMatrix blk.projW d d ∧ blk.projB.length = d ∧
    blk.ln2g.length = d ∧ blk.ln2b.length = d ∧ IsMatrix blk.fcW blk.fcB.length d ∧
    IsMatrix blk.mprojW d blk.fcB.length ∧ blk.mprojB.length = d

instance {α : Type} (d : ℕ) (blk : Block α (List (List α))) : Decidable (blk.WellFormed d) := by
  unfold Block.WellFormed; infer_instance

/-- GPT-2's shapes: `heads` divides the width `d`, `ε > 0`, `attnDiv > 0`; `wte` has a row of `d`
    entries for each of the `V ≥ 1` tokens and `wpe` one for each of the `C` positions; every
    block is well formed; and every sequence of the dataset has between 2 and `C` tokens, each
    less than `V`. -/
def WellFormed (cfg : Config) (P : QParams) (data : List (List ℕ)) : Prop :=
  0 < cfg.heads ∧ cfg.dModel % cfg.heads = 0 ∧ 0 < cfg.eps ∧ 0 < cfg.attnDiv ∧
    0 < P.wte.length ∧ IsMatrix P.wte P.wte.length cfg.dModel ∧
    IsMatrix P.wpe P.wpe.length cfg.dModel ∧ (∀ blk ∈ P.blocks, blk.WellFormed cfg.dModel) ∧
    P.lnfG.length = cfg.dModel ∧ P.lnfB.length = cfg.dModel ∧
    ∀ s ∈ data, 2 ≤ s.length ∧ s.length ≤ P.wpe.length ∧ ∀ tok ∈ s, tok < P.wte.length

instance (cfg : Config) (P : QParams) (data : List (List ℕ)) :
    Decidable (WellFormed cfg P data) := by
  unfold WellFormed; infer_instance

/-- The number of predicted tokens: one less than each sequence's length. -/
def predicted (data : List (List ℕ)) : ℕ := (data.map fun s => s.length - 1).sum

end CompactCheck.LM
