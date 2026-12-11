import CompactCheck.Kit.Counting

/-!
# The checker kit at work: two loops and their proofs

Two small checkers, each with a `for` loop, and what the kit proves of them. They show the steps;
a checker's own code may not name these definitions (they are not on the allowlist), so a checker
writes its loops itself and proves them the same way.

1. `sumFirst`: the sum of the first `n` entries of a weight. Its result is the sum (`sumFirst_sat`),
   and its bill is one per entry (`sumFirst_bill`).
2. `countAccepted`: how many elements of a list a test accepts. When every element the test accepts
   has a property, the count is at most the number of elements with it (`countAccepted_le`), which
   is how a soundness theorem bounds a checker's count by `numCorrect` or `numCellsRight`.

Each proof unfolds the checker, removes the `have`s of `do` notation with `dsimp only`, and follows
the checker with `refine`: `Sat.bind` for each step, `Sat.forIn_list` with an invariant for the
loop.
-/

namespace CompactCheck.Kit.Example

open CompactCheck CompactCheck.Kit

/-- The sum of the first `n` entries of the weight `name`. -/
def sumFirst (I : Interp) (name : String) (n : Nat) : I.M I.V := do
  let mut acc := I.zero
  for i in List.range n do
    let v ← I.weight name i
    acc ← I.add "sum" acc v
  return acc

theorem sumFirst_sat {env : Env} {name : String} {t : Tensor ℚ}
    (ht : List.lookup name env.weights = some t) (n : Nat) :
    Sat env (sumFirst Interp.counting name n) fun r => r.val = ((List.range n).map t.get).sum := by
  unfold sumFirst
  dsimp only
  refine Sat.bind (Sat.forIn_list (fun pre (acc : Q) => acc.val = (pre.map t.get).sum) ?_ ?_) ?_
  · simp
  · intro pre i _ acc _ hacc
    refine Sat.bind (sat_weight ht i) fun v hv => ?_
    refine Sat.bind (sat_add "sum" acc v) fun s hs => ?_
    apply Sat.pure
    simp [hs, hacc, hv]
  · intro r hr
    exact Sat.pure hr

theorem sumFirst_bill {env : Env} (name : String) (n : Nat) :
    Bill env (sumFirst Interp.counting name n) (n * 1 + 0) := by
  unfold sumFirst
  dsimp only
  refine Bill.bind ?_ fun r => Bill.pure _
  have h := Bill.forIn_list (env := env) (xs := List.range n) (init := (Interp.counting.zero : Q))
    (k := 1) (f := fun i r => do
      let v ← Interp.counting.weight name i
      let acc ← Interp.counting.add "sum" r v
      pure (ForInStep.yield acc)) fun i s => by
    have := Bill.bind (bill_weight (env := env) name i) fun v =>
      Bill.bind (bill_add (env := env) "sum" s v) fun a => Bill.pure (ForInStep.yield a)
    simpa using this
  simpa using h

/-- How many elements of `xs` the test accepts. -/
def countAccepted (I : Interp) (test : Input → I.M I.B) (xs : List Input) : I.M I.N := do
  let mut n := I.nzero
  for x in xs do
    let ok ← test x
    n := I.nadd n (I.countB ok)
  return n

/-- The count of accepted elements is at most the number of elements with a property that every
    accepted element has. -/
theorem countAccepted_le {env : Env} {test : Input → CostM Bool} {P : Input → Bool}
    (xs : List Input) (htest : ∀ x ∈ xs, Sat env (test x) fun ok => ok = true → P x = true) :
    Sat env (countAccepted Interp.counting test xs) fun n => n ≤ xs.countP P := by
  unfold countAccepted
  dsimp only
  refine Sat.bind (Sat.forIn_list (fun pre (n : Nat) => n ≤ pre.countP P) ?_ ?_) ?_
  · simp
  · intro pre x post n hxs hn
    have hx : x ∈ xs := by
      rw [hxs]
      simp
    refine Sat.bind (htest x hx) fun ok hok => ?_
    apply Sat.pure
    rw [List.countP_append, List.countP_singleton]
    cases ok
    · simp only [Bool.cond_false]
      change n + 0 ≤ _
      omega
    · simp only [Bool.cond_true, hok rfl, ite_true]
      change n + 1 ≤ _
      omega
  · intro r hr
    exact Sat.pure hr

end CompactCheck.Kit.Example
