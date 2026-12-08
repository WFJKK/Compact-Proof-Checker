import CompactCheck.Spec
import CompactCheck.Soundness

/-!
# Wrong inputs: what a proof of an upper bound on accuracy says (8 December 2026)

`Spec.lean` says what it is for the network to answer an input correctly, and a scored proof gives a number
`n` with `n ≤ numCorrect graph weights task`: a lower bound on the accuracy. This file says the other side.
An input is answered wrongly when the network's output is a vector of logits, the label is one of them, and
some other logit equals or exceeds the label's (a tie counts as wrong, as in `Correct`). A proof of wrong
inputs gives a number `n` with `n ≤ numWrong graph weights task`.

No input is both (`not_correct_of_wrong`), so the two counts never add up to more than all inputs
(`numCorrect_add_numWrong_le`): with `C ≤ numCorrect` and `W ≤ numWrong` of `T` inputs, the accuracy lies
between `C / T` and `1 - W / T`. That is also why a proof of wrong inputs needs no word about which inputs a
proof of correct ones covered: an input it proves wrong is one no sound proof certified.
-/

namespace CompactCheck

noncomputable section

/-- The network answers `x` wrongly: its output is a vector of `n` logits (shape `[1, n]`), the label is one
    of the `n` outputs, and some other logit equals or exceeds the label's. A tie counts as wrong. -/
def Wrong (g : Graph) (w : Weights ℚ) (task : Task) (x : Input) : Prop :=
  ∃ out : Tensor ℝ, realOutput g w x = some out ∧ out.shape = [1, out.data.size] ∧
    task.label x < out.data.size ∧
    ∃ j < out.data.size, j ≠ task.label x ∧ out.get (task.label x) ≤ out.get j

open Classical in
/-- The number of inputs the network answers wrongly. -/
def numWrong (g : Graph) (w : Weights ℚ) (task : Task) : Nat :=
  (allInputs task.space).countP fun x => decide (Wrong g w task x)

/-- How a wrong answer is shown: the output, its shape, and one other logit that is not below the label's. -/
theorem wrong_of_output {g : Graph} {w : Weights ℚ} {task : Task} {x : Input} {out : Tensor ℝ} {j : Nat}
    (ho : realOutput g w x = some out) (hs : out.shape = [1, out.data.size]) (hl : task.label x < out.data.size)
    (hj : j < out.data.size) (hne : j ≠ task.label x) (hle : out.get (task.label x) ≤ out.get j) :
    Wrong g w task x :=
  ⟨out, ho, hs, hl, j, hj, hne, hle⟩

/-- No input is answered both correctly and wrongly. -/
theorem not_correct_of_wrong {g : Graph} {w : Weights ℚ} {task : Task} {x : Input}
    (h : Wrong g w task x) : ¬ Correct g w task x := by
  rintro ⟨out, ho, -, -, hc⟩
  obtain ⟨out', ho', -, -, j, hj, hne, hle⟩ := h
  have e : out = out' := Option.some.inj (ho.symm.trans ho')
  subst e
  exact absurd (hc j hj hne) (not_lt.mpr hle)

/-- The exact test read the other way: where entry `l` exists and is not strictly the largest, some other
    entry is at least as large. -/
theorem exists_ge_of_not_strictMaxAt (v : Vec) (l : Nat) (hl : l < v.length) (h : strictMaxAt v l = false) :
    ∃ j < v.length, j ≠ l ∧ vecGet v l ≤ vecGet v j := by
  simp only [strictMaxAt, hl, decide_true, Bool.true_and] at h
  simp only [allPosExcept, marginsAt, List.length_map] at h
  rw [List.all_eq_false] at h
  obtain ⟨⟨j, a⟩, hmem, hnot⟩ := h
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at hnot
  obtain ⟨hne, hle⟩ := hnot
  rw [List.mem_iff_getElem] at hmem
  obtain ⟨i, hi, hget⟩ := hmem
  simp only [List.length_zip, List.length_range, List.length_map, Nat.min_self] at hi
  simp only [List.getElem_zip, List.getElem_range, List.getElem_map, Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl⟩ := hget
  refine ⟨i, hi, hne, ?_⟩
  have hi' : vecGet v i = v[i] := by
    simp [vecGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hi']
  linarith

/-- An entry of a tensor's data, read as a list. -/
private theorem vecGet_data (t : Tensor ℚ) (i : Nat) : vecGet t.data.toList i = t.get i := by
  simp [vecGet, Tensor.get, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

/-- The checker's exact test, read the other way (the single rule is `singleOk`, `Check.lean`): an input whose
    exact output is a vector of logits with the label among them, and which that test does not accept, is
    answered wrongly. What is left to whoever uses it is that the exact forward pass succeeds on the input. -/
theorem wrong_of_singleOk_false {g : Graph} {w : Weights ℚ} {task : Task} {x : Input} {out : Tensor ℚ}
    (ho : evalGraph g w x = some out) (hs : out.shape = [1, out.data.size])
    (hl : task.label x < out.data.size) (h : singleOk g w task x = false) : Wrong g w task x := by
  unfold singleOk at h
  rw [ho] at h
  simp only [hs, beq_self_eq_true, Bool.true_and] at h
  obtain ⟨j, hj, hne, hle⟩ := exists_ge_of_not_strictMaxAt out.data.toList (task.label x) (by simpa using hl) h
  simp only [Array.length_toList] at hj
  refine ⟨out.map (fun q : ℚ => (q : ℝ)), realOutput_of_evalGraph ho, ?_, ?_, j, ?_, hne, ?_⟩
  · simpa [Tensor.map] using hs
  · simpa using hl
  · simpa using hj
  · rw [Tensor.get_map_cast, Tensor.get_map_cast]
    rw [vecGet_data, vecGet_data] at hle
    exact_mod_cast hle

/-- A count of correct inputs and a count of wrong inputs never add up to more than all inputs. -/
theorem numCorrect_add_numWrong_le (g : Graph) (w : Weights ℚ) (task : Task) :
    numCorrect g w task + numWrong g w task ≤ (allInputs task.space).length := by
  classical
  unfold numCorrect numWrong
  have hle : (allInputs task.space).countP (fun x => decide (Wrong g w task x)) ≤
      (allInputs task.space).countP (fun x => !decide (Correct g w task x)) := by
    apply List.countP_mono_left
    intro x _ hx
    have hw : Wrong g w task x := of_decide_eq_true hx
    simp [not_correct_of_wrong hw]
  have hsum := List.length_eq_countP_add_countP (fun x => decide (Correct g w task x))
    (l := allInputs task.space)
  simp only [Bool.not_eq_true, Bool.decide_eq_false] at hsum
  omega

/-- The same, as bounds: a lower bound on the correct inputs and one on the wrong inputs leave the accuracy
    between them. -/
theorem certified_add_wrong_le {g : Graph} {w : Weights ℚ} {task : Task} {C W : Nat}
    (hC : C ≤ numCorrect g w task) (hW : W ≤ numWrong g w task) : C + W ≤ (allInputs task.space).length :=
  le_trans (Nat.add_le_add hC hW) (numCorrect_add_numWrong_le g w task)

end

end CompactCheck
