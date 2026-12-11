import CompactCheck.Kit.Graph

/-!
# The checker kit at work: the closed form of a small graph

A graph on real inputs with two positions: `h = relu (x[:, 0] * a)` and `out = h @ U.T`, with a
weight `a` of shape `[2]` and `U` of shape `[3, 2]`. `example_output` derives its output as an
`ofFn` of shape `[1, 3]`, one operation at a time: each step is the kit's lemma for that operation,
then `ofFn_congr` to write the entries in closed form.
-/

namespace CompactCheck.Kit.GraphExample

open CompactCheck CompactCheck.Kit

/-- The graph: input, `x[:, 0]`, the weight `a`, their product, ReLU, the weight `U`, its
    transpose, and the product of the two. -/
def g : Graph :=
  ⟨2, 1, [.input, .index 0 [.all, .one 0], .param "a", .binary .mul 1 2, .relu 3, .param "U",
    .transpose 5, .matmul 4 6], 7⟩

theorem example_output (x : Array ℝ) (hx : x.size = 2) (A Um : List Nat → ℝ) (W : Weights ℝ)
    (hA : List.lookup "a" W = some (Tensor.ofFn [2] A))
    (hU : List.lookup "U" W = some (Tensor.ofFn [3, 2] Um)) :
    semGraphIn g W (numbersTensor x) = some (Tensor.ofFn [1, 3] fun i =>
      ((List.range 2).map fun t => max (x.getD 0 0 * A [t]) 0 * Um [i.getD 1 0, t]).sum) := by
  set X : Tensor ℝ := numbersTensor x with hX
  have hX' : X = Tensor.ofFn [1, 2, 1] fun i => x.getD (i.getD 1 0) 0 := by
    rw [hX, numbersTensor_eq_ofFn, hx]
  -- `x[:, 0]`: shape `[1, 1]`, entry `x 0`
  set X0 : Tensor ℝ := Tensor.ofFn [1, 1] fun _ => x.getD 0 0 with hX0
  have h1 : indexOp X [.all, .one 0] = some X0 := by
    rw [hX', indexOp_ofFn _ (by decide) (by decide)]
    have hs : (List.zipWith IndexItem.dims (List.take [IndexItem.all, .one 0].length [1, 2, 1])
        [.all, .one 0]).flatten ++ List.drop [IndexItem.all, .one 0].length [1, 2, 1] = [1, 1] := by
      decide
    rewrite [hs, hX0]
    refine congrArg some (ofFn_congr fun i hi => ?_)
    match i, hi with
    | [a, b], _ => simp [sourceIndex]
  -- `x[:, 0] * a`: shape `[1, 2]`
  set M : Tensor ℝ := Tensor.ofFn [1, 2] fun i => x.getD 0 0 * A [i.getD 1 0] with hM
  have h2 : broadcastOp BinOp.mul.apply X0 (Tensor.ofFn [2] A) = some M := by
    rewrite [hX0, broadcastOp_ofFn _ _ _ (by decide : broadcastShape [1, 1] [2] = some [1, 2]), hM]
    refine congrArg some (ofFn_congr fun i hi => ?_)
    match i, hi with
    | [a, b], _ => simp [broadcastIndex, BinOp.apply]
  -- `relu`
  set H : Tensor ℝ := Tensor.ofFn [1, 2] fun i => max (x.getD 0 0 * A [i.getD 1 0]) 0 with hH
  have h3 : M.map (fun v => max v 0) = H := by
    rw [hM, map_ofFn]
  -- `U.T` and the product
  have h4 : transposeOp (Tensor.ofFn [3, 2] Um) =
      some (Tensor.ofFn [2, 3] fun i => Um [i.getD 1 0, i.getD 0 0]) := transposeOp_ofFn 3 2 Um
  have h5 : matmulOp H (Tensor.ofFn [2, 3] fun i => Um [i.getD 1 0, i.getD 0 0]) =
      some (Tensor.ofFn [1, 3] fun i =>
        ((List.range 2).map fun t => max (x.getD 0 0 * A [t]) 0 * Um [i.getD 1 0, t]).sum) := by
    rw [hH, matmulOp_ofFn_two]
    simp
  -- the run, one operation at a time
  rw [semGraphIn_eq (res := #[X, X0, Tensor.ofFn [2] A, M, H, Tensor.ofFn [3, 2] Um,
      Tensor.ofFn [2, 3] fun i => Um [i.getD 1 0, i.getD 0 0],
      Tensor.ofFn [1, 3] fun i =>
        ((List.range 2).map fun t => max (x.getD 0 0 * A [t]) 0 * Um [i.getD 1 0, t]).sum])]
  · rfl
  simp only [g]
  -- the operations after the input are not the input
  have ni : ∀ {o : Op}, (∃ a, o = .param a) ∨ (∃ a b, o = .index a b) ∨
      (∃ f a b, o = .binary f a b) ∨ (∃ a, o = .relu a) ∨ (∃ a, o = .transpose a) ∨
      (∃ a b, o = .matmul a b) → o ≠ .input := by
    rintro o (⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) h <;>
      cases h
  rw [semOpsIn_cons semOpIn_input,
    semOpsIn_cons (by
      rw [semOpIn_eq (ni (Or.inr (Or.inl ⟨_, _, rfl⟩))), semOp_index (ta := X) (by rfl)]; exact h1),
    semOpsIn_cons (by rw [semOpIn_eq (ni (Or.inl ⟨_, rfl⟩)), semOp_param]; exact hA),
    semOpsIn_cons (by
      rw [semOpIn_eq (ni (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩)))),
        semOp_binary (ta := X0) (tb := Tensor.ofFn [2] A) (by rfl) (by rfl)]; exact h2),
    semOpsIn_cons (by
      rw [semOpIn_eq (ni (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))),
        semOp_relu (ta := M) (by rfl), h3]),
    semOpsIn_cons (by rw [semOpIn_eq (ni (Or.inl ⟨_, rfl⟩)), semOp_param]; exact hU),
    semOpsIn_cons (by
      rw [semOpIn_eq (ni (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))),
        semOp_transpose (ta := Tensor.ofFn [3, 2] Um) (by rfl)]; exact h4),
    semOpsIn_cons (by
      rw [semOpIn_eq (ni (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))))),
        semOp_matmul (ta := H) (tb := Tensor.ofFn [2, 3] fun i => Um [i.getD 1 0, i.getD 0 0])
          (by rfl) (by rfl)]; exact h5),
    semOpsIn_nil]
  rfl

end CompactCheck.Kit.GraphExample
