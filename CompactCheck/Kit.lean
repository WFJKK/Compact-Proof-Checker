import CompactCheck.Kit.Logic
import CompactCheck.Kit.Counting
import CompactCheck.Kit.Example
import CompactCheck.Kit.Graph
import CompactCheck.Kit.GraphExample
import CompactCheck.Kit.Real

/-!
# The checker kit

What a soundness proof of a checker needs before it can say anything about a network, proved once:
what each counted operation returns and charges, rules for `do` blocks, `if` and `for` loops
(`Kit/Logic.lean`), and the step from a checker's count to a count of inputs (`Kit/Counting.lean`);
what each operation of a graph computes, written as functions of multi-indices, and right answers
from the logits (`Kit/Graph.lean`); and the endings of a proof on real inputs through the
probability of a set of inputs instead of a count of cells (`Kit/Real.lean`). `Kit/Example.lean`
and `Kit/GraphExample.lean` show them at work. Theorems only: nothing here changes what a checker
may call or what it is charged.
-/
