import CompactCheck.SpecReal

/-!
# Wrong cells: an upper bound on the probability of a correct answer (10 December 2026)

`SpecReal.lean` says what a count of right cells claims: a lower bound on the probability that the network
answers correctly (`CellsBound`). This file says the other side, as `SpecWrong.lean` does for a network on
tokens. The network answers a real input wrongly when its output is a vector of logits, the label is one of
them, and some other logit equals or exceeds the label's (`WrongAt`; a tie counts as wrong, as in
`CorrectAt`). A cell is wrong when the network answers every real input in it wrongly (`CellWrong`), and a
proof with the count `n` of wrong cells claims `WrongCellsBound n`:

    probCorrect ≤ 1 - n / bins ^ positions,

written without a subtraction as `bins ^ positions * probCorrect + n ≤ bins ^ positions`.

What a reader has to trust beyond `SpecReal.lean`: `WrongCellsBound`, which names nothing but `probCorrect`.
`WrongAt`, `CellWrong` and `numCellsWrong` are where a proof ends (`wrongCellsBound_of_le`), as
`numCellsRight` is on the other side; they need no trust, since `wrongCellsBound_numCellsWrong` proves the
claimed bound from them.

A cell that the network's errors cut through is neither right nor wrong at every point, so no proof on either
side counts it, whatever the number of bins. The two counts never overlap: with `C` right and `W` wrong cells
proved, `C + W ≤ bins ^ positions` (`cellsBound_add_wrongCellsBound_le`), and the probability of a correct
answer lies between `C / bins ^ positions` and `1 - W / bins ^ positions`.
-/

namespace CompactCheck

open MeasureTheory CompactCheck.Normal
open scoped ENNReal

noncomputable section

/-- The network answers the real input `x` wrongly: `x` has one number per position, the network's output on
    it is a vector of `n` logits (shape `[1, n]`), the label is one of the `n` outputs, and some other logit
    equals or exceeds the label's. A tie counts as wrong. -/
def WrongAt (g : Graph) (w : Weights ℚ) (task : RTask) (x : List ℝ) : Prop :=
  x.length = task.positions ∧
  ∃ out : Tensor ℝ, semGraphIn g (realWeights w) (numbersTensor x.toArray) = some out ∧
    out.shape = [1, out.data.size] ∧ task.label x < out.data.size ∧
    ∃ j < out.data.size, j ≠ task.label x ∧ out.get (task.label x) ≤ out.get j

/-- Every real input of the cell `c` (one bin per position) is answered wrongly, for every choice of cut
    points within the bounds the weights hold, in increasing order. -/
def CellWrong (g : Graph) (w : Weights ℚ) (task : RTask) (c : Input) : Prop :=
  ∀ lo hi, binTables w = some (lo, hi) →
    ∀ q : ℕ → ℝ, WithinTable task.bins lo hi q → Increasing task.bins q →
      ∀ x : List ℝ, x.length = c.length →
        (∀ p, p < c.length → x.getD p 0 ∈ bin task.bins q (c.getD p 0)) → WrongAt g w task x

open Classical in
/-- The number of cells on which the network answers every real input wrongly. -/
def numCellsWrong (g : Graph) (w : Weights ℚ) (task : RTask) : Nat :=
  (allInputs task.space).countP fun c => decide (CellWrong g w task c)

/-- What a count of `n` wrong cells claims: the probability of a correct answer is at most
    `1 - n / bins ^ positions`. -/
def WrongCellsBound (n : ℕ) (g : Graph) (w : Weights ℚ) (task : RTask) : Prop :=
  (task.bins : ℝ≥0∞) ^ task.positions * probCorrect g w task + n ≤ (task.bins : ℝ≥0∞) ^ task.positions

variable {g : Graph} {w : Weights ℚ} {task : RTask}

/-- No real input is answered both correctly and wrongly. -/
theorem not_correctAt_of_wrongAt {x : List ℝ} (h : WrongAt g w task x) : ¬ CorrectAt g w task x := by
  rintro ⟨-, out, ho, -, -, hc⟩
  obtain ⟨-, out', ho', -, -, j, hj, hne, hle⟩ := h
  have e : out = out' := Option.some.inj (ho.symm.trans ho')
  subst e
  exact absurd (hc j hj hne) (not_lt.mpr hle)

/-- How a wrong answer is shown: the output, its shape, and one other logit that is not below the label's. -/
theorem wrongAt_of_output {x : List ℝ} {out : Tensor ℝ} {j : ℕ} (hlen : x.length = task.positions)
    (ho : semGraphIn g (realWeights w) (numbersTensor x.toArray) = some out)
    (hs : out.shape = [1, out.data.size]) (hl : task.label x < out.data.size)
    (hj : j < out.data.size) (hne : j ≠ task.label x) (hle : out.get (task.label x) ≤ out.get j) :
    WrongAt g w task x :=
  ⟨hlen, out, ho, hs, hl, j, hj, hne, hle⟩

/-- A smaller count claims less. -/
theorem WrongCellsBound.mono {m n : ℕ} (h : WrongCellsBound n g w task) (hmn : m ≤ n) :
    WrongCellsBound m g w task :=
  le_trans (by gcongr) h

/-- **The number of wrong cells bounds the probability of a correct answer from above.** -/
theorem wrongCellsBound_numCellsWrong (hq : QuantileBounds task.bins w) :
    WrongCellsBound (numCellsWrong g w task) g w task := by
  classical
  obtain ⟨lo, hi, ht, hK, hb⟩ := hq
  obtain ⟨q, hqs, hqb⟩ := exists_quantiles hb
  -- the wrong cells, as functions from positions to bins
  set S : Finset (Fin task.positions → Fin task.bins) :=
    Finset.univ.filter fun f => CellWrong g w task (List.ofFn fun i => (f i : ℕ)) with hS
  have hcount : numCellsWrong g w task = S.card := by
    unfold numCellsWrong RTask.space
    rw [hS]
    exact (card_filter_eq_countP (n := task.positions) (K := task.bins) fun c => CellWrong g w task c).symm
  -- for the cut points `q`, the wrong cells hold `S.card / bins ^ positions` of the probability
  set U : Set (Fin task.positions → ℝ) := ⋃ f ∈ S, cell task.bins q f with hU
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion S fun f _ => measurableSet_cell f
  have hμU : stdNormalVec task.positions U = S.card * ((task.bins : ℝ≥0∞)⁻¹) ^ task.positions := by
    rw [hU, measure_biUnion_finset (fun f _ f' _ hne => cell_disjoint hqs hne)
      (fun f _ => measurableSet_cell f)]
    simp [stdNormalVec_cell hK hqs]
  -- and no correctly answered input lies in them
  have hsub : {x : Fin task.positions → ℝ | CorrectAt g w task (List.ofFn x)} ⊆ Uᶜ := by
    intro x hx hxU
    rw [hU, Set.mem_iUnion₂] at hxU
    obtain ⟨f, hf, hxf⟩ := hxU
    have hf' := (Finset.mem_filter.mp hf).2
    have hx' := mem_cell.mp hxf
    refine not_correctAt_of_wrongAt (hf' lo hi ht q hqb hqs.increasing (List.ofFn x) (by simp) ?_) hx
    intro p hp
    simp only [List.length_ofFn] at hp
    have := hx' ⟨p, hp⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hp] using this
  have hsum : probCorrect g w task + stdNormalVec task.positions U ≤ 1 := by
    unfold probCorrect
    calc stdNormalVec task.positions {x | CorrectAt g w task (List.ofFn x)} + stdNormalVec task.positions U
        ≤ stdNormalVec task.positions Uᶜ + stdNormalVec task.positions U := by
          gcongr
      _ = 1 := by rw [add_comm, measure_add_measure_compl hUm, measure_univ]
  have hK0 : (task.bins : ℝ≥0∞) ≠ 0 := by
    have : task.bins ≠ 0 := by omega
    exact_mod_cast this
  have hKt : (task.bins : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcard : (S.card : ℝ≥0∞) = (task.bins : ℝ≥0∞) ^ task.positions * stdNormalVec task.positions U := by
    rw [hμU, mul_left_comm, ← mul_pow, ENNReal.mul_inv_cancel hK0 hKt, one_pow, mul_one]
  unfold WrongCellsBound
  rw [hcount, hcard, ← mul_add]
  calc (task.bins : ℝ≥0∞) ^ task.positions * (probCorrect g w task + stdNormalVec task.positions U)
      ≤ (task.bins : ℝ≥0∞) ^ task.positions * 1 := by gcongr
    _ = (task.bins : ℝ≥0∞) ^ task.positions := mul_one _

/-- What a checker's soundness proof ends with: a count that is at most the number of wrong cells bounds the
    probability of a correct answer from above. -/
theorem wrongCellsBound_of_le {n : ℕ} (hq : QuantileBounds task.bins w)
    (h : n ≤ numCellsWrong g w task) : WrongCellsBound n g w task :=
  (wrongCellsBound_numCellsWrong hq).mono h

/-- A count of right cells and a count of wrong cells never add up to more than all cells: the probability of
    a correct answer lies between `C / bins ^ positions` and `1 - W / bins ^ positions`. -/
theorem cellsBound_add_wrongCellsBound_le {C W : ℕ} (hC : CellsBound C g w task)
    (hW : WrongCellsBound W g w task) : C + W ≤ task.bins ^ task.positions := by
  have h : ((C + W : ℕ) : ℝ≥0∞) ≤ ((task.bins ^ task.positions : ℕ) : ℝ≥0∞) := by
    push_cast
    calc (C : ℝ≥0∞) + W ≤ (task.bins : ℝ≥0∞) ^ task.positions * probCorrect g w task + W := by
          gcongr
          exact hC
      _ ≤ (task.bins : ℝ≥0∞) ^ task.positions := hW
  exact_mod_cast h

end

end CompactCheck
