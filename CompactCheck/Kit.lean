import CompactCheck.Kit.Logic
import CompactCheck.Kit.Counting
import CompactCheck.Kit.Example

/-!
# The checker kit

What a soundness proof of a checker needs before it can say anything about a network, proved once:
what each counted operation returns and charges, rules for `do` blocks, `if` and `for` loops
(`Kit/Logic.lean`), and the step from a checker's count to a count of inputs (`Kit/Counting.lean`).
`Kit/Example.lean` shows them at work. Theorems only: nothing here changes what a checker may call
or what it is charged.
-/
