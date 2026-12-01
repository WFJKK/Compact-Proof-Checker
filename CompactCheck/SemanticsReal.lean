import CompactCheck.Semantics

/-!
# Networks on real inputs: what the network computes

A network of the kind `Network.lean` describes reads one-hot tokens. A network on real numbers has the same
graph with another input: the input operation gives the numbers themselves, a tensor of shape
`[1, positions, 1]`. `semGraphIn` is that reading of a graph, written once for any number type like the rest
of the semantics; `SpecReal.lean` uses it with the real numbers. Part of the spec.

This file uses only core Lean.
-/

namespace CompactCheck

section ops

variable {α : Type} [Zero α] [One α] [Add α] [Mul α] [Neg α] [ExpDiv α] [Max α]

/-- One operation of a network on real inputs: the input operation gives the tensor `inp`; every other
    operation is `semOp`'s, which does not look at the tokens. -/
def semOpIn (g : Graph) (w : Weights α) (inp : Tensor α) (vals : Array (Tensor α)) :
    Op → Option (Tensor α)
  | .input => some inp
  | op => semOp g w [] vals op

/-- Run the operations in order, appending each result. -/
def semOpsIn (g : Graph) (w : Weights α) (inp : Tensor α) :
    List Op → Array (Tensor α) → Option (Array (Tensor α))
  | [], vals => some vals
  | op :: ops, vals =>
    match semOpIn g w inp vals op with
    | some v => semOpsIn g w inp ops (vals.push v)
    | none => none

/-- The network's output when its input operation gives `inp`. -/
def semGraphIn (g : Graph) (w : Weights α) (inp : Tensor α) : Option (Tensor α) :=
  match semOpsIn g w inp g.nodes #[] with
  | some vals => vals[g.output]?
  | none => none

end ops

/-- The real input as the network reads it: one number per position, shape `[1, positions, 1]`. -/
def numbersTensor {α : Type} (x : Array α) : Tensor α := ⟨[1, x.size, 1], x⟩

end CompactCheck
