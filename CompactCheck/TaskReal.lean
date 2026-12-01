import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import CompactCheck.Task
import CompactCheck.TaskRealDef

/-!
# Tasks on real inputs

A task on real inputs says how many numbers an input has and what the correct answer to each input is. The
input space is not listed: the inputs are real numbers, each from the standard normal distribution, and what
a proof bounds is the probability that the network is right (`SpecReal.lean`).

`TaskRealDef.lean` has the task as data and the test for cells with one label. This file has the label on
real numbers, which is part of the spec, and the proof that the cell test is right (`RTask.cellLabel_spec`),
which is not.
-/

namespace CompactCheck

/-! ## The second-largest of real numbers -/

namespace SecondArgmaxReal

/-- Whether the number at position `q` comes before the number at position `p`: it is larger, or it is
    equal and its position is earlier. As `SecondArgmax.ranksAbove`, on real numbers. -/
noncomputable def ranksAbove (x : List ℝ) (q p : ℕ) : Bool :=
  decide (x.getD p 0 < x.getD q 0) || (decide (x.getD q 0 = x.getD p 0) && decide (q < p))

/-- How many positions come before position `p`. -/
noncomputable def rankOf (x : List ℝ) (p : ℕ) : ℕ :=
  ((List.range x.length).filter fun q => ranksAbove x q p).length

end SecondArgmaxReal

/-- The position of the second-largest number, ties broken by position (the earlier position comes first):
    the first position with exactly one position before it; `0` if there is none. As `secondArgmaxLabel`,
    on real numbers. Among independent normal numbers a tie has probability zero. -/
noncomputable def secondArgmaxRealLabel (x : List ℝ) : ℕ :=
  ((List.range x.length).find? fun p => SecondArgmaxReal.rankOf x p == 1).getD 0

namespace SecondArgmaxReal

theorem rankOf_eq_card (x : List ℝ) (p : ℕ) :
    rankOf x p = ((Finset.range x.length).filter fun q => ranksAbove x q p = true).card := by
  simp [rankOf, Finset.card, Finset.filter, Finset.range, Multiset.range]

theorem find?_range_eq (n b : ℕ) (hb : b < n) :
    (List.range n).find? (fun p => decide (p = b)) = some b := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_or_ge b n with h | h
    · rw [ih h]
      rfl
    · have hbn : b = n := by omega
      subst hbn
      have hnone : (List.range b).find? (fun p => decide (p = b)) = none := by
        rw [List.find?_eq_none]
        intro q hq
        have := List.mem_range.mp hq
        simp
        omega
      rw [hnone]
      simp

end SecondArgmaxReal

open SecondArgmaxReal in
/-- If the number at position `a` is above the number at position `b`, and that one above every other
    number, then `b` is the position of the second-largest. -/
theorem secondArgmaxRealLabel_eq {x : List ℝ} {a b : ℕ} (ha : a < x.length) (hb : b < x.length)
    (hab : x.getD b 0 < x.getD a 0)
    (hrest : ∀ p, p < x.length → p ≠ a → p ≠ b → x.getD p 0 < x.getD b 0) :
    secondArgmaxRealLabel x = b := by
  have hne : a ≠ b := by
    rintro rfl
    exact lt_irrefl _ hab
  -- who ranks above whom
  have habove_b : ∀ q, q < x.length → (ranksAbove x q b = true ↔ q = a) := by
    intro q hq
    simp only [ranksAbove, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · by_contra hqa
        by_cases hqb : q = b
        · subst hqb
          exact lt_irrefl _ h
        · exact lt_asymm h (hrest q hq hqa hqb)
      · by_contra hqa
        have hqb : q ≠ b := by omega
        have := hrest q hq hqa hqb
        rw [h1] at this
        exact lt_irrefl _ this
    · rintro rfl
      exact Or.inl hab
  have habove_a : ∀ q, q < x.length → ranksAbove x q a = false := by
    intro q hq
    have hle : x.getD q 0 ≤ x.getD a 0 ∧ (x.getD q 0 = x.getD a 0 → q = a) := by
      by_cases hqa : q = a
      · subst hqa
        exact ⟨le_refl _, fun _ => rfl⟩
      · by_cases hqb : q = b
        · subst hqb
          exact ⟨hab.le, fun h => absurd h hab.ne⟩
        · have h1 := hrest q hq hqa hqb
          exact ⟨(h1.trans hab).le, fun h => absurd h (h1.trans hab).ne⟩
    simp only [ranksAbove, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
    refine ⟨hle.1, ?_⟩
    by_cases heq : x.getD q 0 = x.getD a 0
    · right
      have := hle.2 heq
      omega
    · left
      exact heq
  have habove_p : ∀ p, p < x.length → p ≠ a → p ≠ b →
      ranksAbove x a p = true ∧ ranksAbove x b p = true := by
    intro p hp hpa hpb
    have h1 := hrest p hp hpa hpb
    simp only [ranksAbove, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Or.inl (h1.trans hab), Or.inl h1⟩
  -- the ranks
  have hrank : ∀ p ∈ List.range x.length, (rankOf x p == 1) = decide (p = b) := by
    intro p hp
    have hp' := List.mem_range.mp hp
    rw [rankOf_eq_card]
    by_cases hpb : p = b
    · subst hpb
      have hset : ((Finset.range x.length).filter fun q => ranksAbove x q p = true) = {a} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hq, h⟩
          exact (habove_b q hq).mp h
        · rintro rfl
          exact ⟨ha, (habove_b q ha).mpr rfl⟩
      rw [hset]
      simp
    · by_cases hpa : p = a
      · subst hpa
        have hset : ((Finset.range x.length).filter fun q => ranksAbove x q p = true) = ∅ := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
          intro hq
          rw [habove_a q hq]
          simp
        rw [hset]
        simp [hpb]
      · have hsub : ({a, b} : Finset ℕ) ⊆
            (Finset.range x.length).filter fun q => ranksAbove x q p = true := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          simp only [Finset.mem_filter, Finset.mem_range]
          rcases hq with rfl | rfl
          · exact ⟨ha, (habove_p p hp' hpa hpb).1⟩
          · exact ⟨hb, (habove_p p hp' hpa hpb).2⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at hcard
        have hne1 : ((Finset.range x.length).filter fun q => ranksAbove x q p = true).card ≠ 1 := by
          omega
        simp [hne1, hpb]
  unfold secondArgmaxRealLabel
  rw [SecondArgmax.find?_congr_mem _ hrank, find?_range_eq _ _ hb]
  rfl

/-! ## Cells with one label -/

theorem secondArgmaxCell_spec {c : List Nat} {b : Nat} (h : secondArgmaxCell c = some b) :
    b < c.length ∧ ∃ a, a < c.length ∧ a ≠ b ∧ c.getD b 0 < c.getD a 0 ∧
      ∀ p, p < c.length → p ≠ a → p ≠ b → c.getD p 0 < c.getD b 0 := by
  unfold secondArgmaxCell at h
  obtain ⟨b', hb', hif⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hif with hany
  simp only [Option.some.injEq] at hif
  subst hif
  have hb := List.mem_range.mp hb'
  refine ⟨hb, ?_⟩
  obtain ⟨a, ha, hcond⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at hcond
  obtain ⟨⟨hab, hlt⟩, hall⟩ := hcond
  refine ⟨a, List.mem_range.mp ha, hab, hlt, fun p hp hpa hpb => ?_⟩
  rcases hall p hp with (h1 | h1) | h1
  · exact absurd h1 hpa
  · exact absurd h1 hpb
  · exact h1

/-- The correct answer to a real input. -/
noncomputable def RLabel.eval : RLabel → List ℝ → ℕ
  | .secondArgmax => secondArgmaxRealLabel

/-- The correct answer to a real input. -/
noncomputable def RTask.label (t : RTask) : List ℝ → ℕ := t.kind.eval

/-- The cell test is right: if numbers of a lower bin are smaller than numbers of a higher bin, every input
    whose position `p` holds a number of bin `c[p]` has the label the test gives. Stated for any way of
    saying "the number `v` is of bin `j`" (`inBin`). -/
theorem RTask.cellLabel_spec (t : RTask) (inBin : ℕ → ℝ → Prop)
    (hord : ∀ i j v v', i < j → inBin i v → inBin j v' → v < v') {c : List Nat} {l : ℕ}
    (h : t.cellLabel c = some l) {x : List ℝ} (hlen : x.length = c.length)
    (hx : ∀ p, p < c.length → inBin (c.getD p 0) (x.getD p 0)) : t.label x = l := by
  unfold RTask.cellLabel at h
  split_ifs at h with hc
  unfold RTask.label
  cases hk : t.kind with
  | secondArgmax =>
    rw [hk] at h
    simp only [RLabel.cell] at h
    obtain ⟨hb, a, ha, _, hlt, hall⟩ := secondArgmaxCell_spec h
    simp only [RLabel.eval]
    apply secondArgmaxRealLabel_eq (a := a) (by omega) (by omega)
    · exact hord _ _ _ _ hlt (hx l hb) (hx a ha)
    · intro p hp hpa hpb
      exact hord _ _ _ _ (hall p (by omega) hpa hpb) (hx p (by omega)) (hx l hb)

end CompactCheck
