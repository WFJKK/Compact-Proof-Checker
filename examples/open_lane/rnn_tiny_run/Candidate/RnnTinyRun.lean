import Protected.N_rnn2nd_tiny_v4_s0
import CompactCheck.Soundness
import CompactCheck.CountedOps
import CompactCheck.CountedGeneralSound

/-!
# A scored open-lane proof on a recurrent network with ReLU whose run the service makes: brute force through `gsingle`

The checker and the soundness theorem of `attn_max2_tiny_run`, on another architecture (policy v16): a
recurrent network with one layer of 4 units, a ReLU and no biases, reading 3 tokens of 4 values each
(`tests/rnn2nd_tiny` of the pipeline, 64 inputs; which output is correct is the task's label function to say,
`task.label`). The checker runs the
counted single rule for general networks (`I.gsingle`: the general checker's exact forward pass, charged as
cost-v3 charges a single leaf, a ReLU one per entry) on every input and counts the passes. There is no instance
theorem and no claimed count: the manifest says `"run": "compiled"`, the kernel checks `D_sound`, and the
service runs the compiled `D` on the network for the count and the bill. Neither the checker nor its proof
says anything about the architecture: they are the attention example's, word for word.
-/

namespace Candidate.RnnTinyRun

open CompactCheck Protected.N_rnn2nd_tiny_v4_s0

/-! ## General layer -/

/-- The single rule on each input of `xs`, counting the passes; each call is billed. -/
def countSingles (I : Interp) (g : Graph) (task : Task) : List Input → I.M I.N
  | [] => pure I.nzero
  | x :: xs => do
    let ok ← I.gsingle g task x
    let n ← countSingles I g task xs
    pure (I.nadd (I.countB ok) n)

/-- The checker: every input of the task's space. -/
def D : Checker := fun I => countSingles I graph task (allInputs task.space)

open Classical in
/-- `countSingles` never counts more than the inputs that are correct, for any weights and bill. -/
theorem countSingles_le (env : Env) : ∀ (xs : List Input) (c : Cost) (n : Nat) (c' : Cost),
    (countSingles Interp.counting graph task xs).run env c = some (n, c') →
    n ≤ xs.countP (fun x => decide (Correct graph env.weights task x))
  | [], c, n, c', h => by
    simp only [countSingles, CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | x :: xs, c, n, c', h => by
    simp only [countSingles, CostM.run_bind] at h
    split at h
    · rename_i ok c1 hs
      split at h
      · rename_i m c2 hm
        have ih := countSingles_le env xs c1 m c2 hm
        rw [List.countP_cons]
        simp only [CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
        cases ok with
        | false => simp only [Bool.cond_false, Nat.add_eq] at h; omega
        | true =>
          have hc : Correct graph env.weights task x := CostM.gsingle_correct hs
          simp only [Bool.cond_true, Nat.add_eq] at h
          simp only [hc, decide_true, ite_true]
          omega
      · cases h
    · cases h

theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCorrect graph w task := by
  intro w c n cost h
  unfold numCorrect
  exact countSingles_le ⟨w, c⟩ (allInputs task.space) [] n cost h

end Candidate.RnnTinyRun
