import CompactCheck.Spec
import CompactCheck.SemanticsReal
import CompactCheck.TaskReal

/-!
# The spec for real inputs: what "correct" means

As `Correct` of `Spec.lean`, for a network that reads real numbers. `SpecReal.lean` has the probability of
being correct. Part of the spec.
-/

namespace CompactCheck

noncomputable section

/-- The network answers the real input `x` correctly: `x` has one number per position, the network's output
    on it is a vector of `n` logits (shape `[1, n]`), the label is one of the `n` outputs, and the label's
    logit is strictly larger than every other logit. A tie counts as wrong. -/
def CorrectAt (g : Graph) (w : Weights ℚ) (task : RTask) (x : List ℝ) : Prop :=
  x.length = task.positions ∧
  ∃ out : Tensor ℝ, semGraphIn g (realWeights w) (numbersTensor x.toArray) = some out ∧
    out.shape = [1, out.data.size] ∧ task.label x < out.data.size ∧
    ∀ j < out.data.size, j ≠ task.label x → out.get j < out.get (task.label x)

end

end CompactCheck
