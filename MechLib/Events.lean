import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm

/-!
# Probabilities of events, bounded through pieces

For any measure: what a proof about the probability of an event can say from pieces it understands.

* Pieces inside the event: disjoint measurable pieces that lie inside `A` add up to at most `μ A`
  (`sum_measure_le_of_subset`). `A` need not be measurable.
* Pieces outside the event: disjoint measurable pieces that miss `A` leave at most the rest:
  `μ A + ∑ μ (P i) ≤ μ univ` (`measure_add_sum_measure_le_of_disjoint`).
* The union bound in the form a proof of correctness uses: if every condition `A j` (`j ∈ s`)
  holding implies `C`, then `μ univ ≤ μ C + ∑ μ (A j)ᶜ` (`measure_univ_le_add_sum_compl`). With
  `A j` "the margin against competitor `j` is positive": the probability of a correct answer is at
  least one minus the sum of the probabilities of the failures.
* Inclusion and exclusion for three sets, for a finite measure
  (`measureReal_union_three`).
* Independent coordinates with one law are exchangeable: the product measure is unchanged by every
  permutation of the coordinates (`map_comp_perm_pi`).
* Exchangeable coordinates without ties: when a probability measure on `Fin n → ℝ` is unchanged by
  every permutation of the coordinates and ties have probability zero, each of the `n!` orderings
  has probability `1 / n!` (`measure_strictMono_comp_perm`).
* Probability by symmetry: if finitely many measurable maps keep the measure and an event, and a
  set `D` is a fundamental domain for them (the sets `{x | f k x ∈ D}` are disjoint and cover
  all inputs but a null set), the event has the number of maps times its probability on `D`
  (`measure_eq_card_mul_measure_inter`). For exchangeable coordinates without ties and an event
  that does not depend on the order of the coordinates, it is `n!` times the probability of its
  part with increasing coordinates (`measure_eq_factorial_mul_measure_inter_strictMono`).
-/

namespace MechLib

open MeasureTheory Set
open scoped ENNReal

section Pieces

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Pieces inside an event. If the measurable pieces `P i` (`i ∈ s`) are pairwise disjoint and each
lies inside `A`, their measures add up to at most `μ A`. `A` need not be measurable. -/
theorem sum_measure_le_of_subset {s : Finset ι} {P : ι → Set α} {A : Set α}
    (hd : (s : Set ι).PairwiseDisjoint P) (hm : ∀ i ∈ s, MeasurableSet (P i))
    (hA : ∀ i ∈ s, P i ⊆ A) : ∑ i ∈ s, μ (P i) ≤ μ A := by
  rw [← measure_biUnion_finset hd hm]
  exact measure_mono (iUnion₂_subset hA)

/-- Pieces outside an event. If the measurable pieces `P i` (`i ∈ s`) are pairwise disjoint and each
misses `A`, then `μ A + ∑ μ (P i) ≤ μ univ`: for a probability measure, `A` has probability at most
one minus the pieces' sum. `A` need not be measurable. -/
theorem measure_add_sum_measure_le_of_disjoint {s : Finset ι} {P : ι → Set α} {A : Set α}
    (hd : (s : Set ι).PairwiseDisjoint P) (hm : ∀ i ∈ s, MeasurableSet (P i))
    (hA : ∀ i ∈ s, Disjoint (P i) A) : μ A + ∑ i ∈ s, μ (P i) ≤ μ univ := by
  rw [← measure_biUnion_finset hd hm]
  have hU : MeasurableSet (⋃ i ∈ s, P i) := Finset.measurableSet_biUnion s hm
  have hdis : Disjoint A (⋃ i ∈ s, P i) :=
    Set.disjoint_iUnion₂_right.2 fun i hi => (hA i hi).symm
  rw [← measure_union hdis hU]
  exact measure_mono (subset_univ _)

/-- The union bound, in the form a proof of correctness uses. If every condition `A j` (`j ∈ s`)
holding implies `C`, then `μ univ ≤ μ C + ∑ j ∈ s, μ (A j)ᶜ`: for a probability measure, `C` has
probability at least one minus the sum of the probabilities that each condition fails. No set needs
to be measurable. -/
theorem measure_univ_le_add_sum_compl (s : Finset ι) {A : ι → Set α} {C : Set α}
    (hC : (⋂ j ∈ s, A j) ⊆ C) : μ univ ≤ μ C + ∑ j ∈ s, μ (A j)ᶜ := by
  have hcover : univ ⊆ C ∪ ⋃ j ∈ s, (A j)ᶜ := by
    intro x _
    by_cases hx : x ∈ C
    · exact Or.inl hx
    · right
      have : x ∉ ⋂ j ∈ s, A j := fun h => hx (hC h)
      simp only [mem_iInter, not_forall] at this
      obtain ⟨j, hj, hxj⟩ := this
      exact mem_biUnion hj hxj
  calc μ univ ≤ μ (C ∪ ⋃ j ∈ s, (A j)ᶜ) := measure_mono hcover
    _ ≤ μ C + μ (⋃ j ∈ s, (A j)ᶜ) := measure_union_le _ _
    _ ≤ μ C + ∑ j ∈ s, μ (A j)ᶜ := by gcongr; exact measure_biUnion_finset_le s _

/-- The union bound for a probability measure, in real numbers: `C` has probability at least
`1 - ∑ j ∈ s, P((A j)ᶜ)` when all of the `A j` together imply `C`. -/
theorem one_sub_sum_le_measureReal [IsProbabilityMeasure μ] (s : Finset ι) {A : ι → Set α}
    {C : Set α} (hC : (⋂ j ∈ s, A j) ⊆ C) : 1 - ∑ j ∈ s, μ.real (A j)ᶜ ≤ μ.real C := by
  have h := measure_univ_le_add_sum_compl (μ := μ) s hC
  rw [measure_univ] at h
  have hsum : ∑ j ∈ s, μ (A j)ᶜ ≠ ∞ := ENNReal.sum_ne_top.2 fun j _ => measure_ne_top μ _
  have hfin : μ C + ∑ j ∈ s, μ (A j)ᶜ ≠ ∞ := ENNReal.add_ne_top.2 ⟨measure_ne_top μ _, hsum⟩
  have h' := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_add (measure_ne_top μ _) hsum,
    ENNReal.toReal_sum fun j _ => measure_ne_top μ _] at h'
  simp only [ENNReal.toReal_one] at h'
  simp only [measureReal_def]
  linarith

/-- Inclusion and exclusion for three sets, for a finite measure (`B` and `C` measurable). -/
theorem measureReal_union_three [IsFiniteMeasure μ] {A B C : Set α}
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    μ.real (A ∪ B ∪ C) = μ.real A + μ.real B + μ.real C - μ.real (A ∩ B) - μ.real (A ∩ C)
      - μ.real (B ∩ C) + μ.real (A ∩ B ∩ C) := by
  have h1 := measureReal_union_add_inter (μ := μ) (s := A ∪ B) hC
  have h2 := measureReal_union_add_inter (μ := μ) (s := A) hB
  have e : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := union_inter_distrib_right A B C
  have h3 := measureReal_union_add_inter (μ := μ) (s := A ∩ C) (hB.inter hC)
  have e2 : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x; simp only [mem_inter_iff]; tauto
  rw [e] at h1
  rw [e2] at h3
  linarith

end Pieces

section Orderings

/-- Independent coordinates with one law are exchangeable: the product of copies of one measure is
unchanged by every permutation of the coordinates. -/
theorem map_comp_perm_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α] {ν : Measure α}
    [SigmaFinite ν] (σ : Equiv.Perm ι) :
    (Measure.pi fun _ : ι => ν).map (fun x => x ∘ σ) = Measure.pi fun _ : ι => ν := by
  have hm : Measurable (fun x : ι → α => x ∘ σ) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun x : ι → α => x ∘ σ) ⁻¹' univ.pi s = univ.pi fun j => s (σ.symm j) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    constructor
    · intro h j
      simpa using h (σ.symm j)
    · intro h i
      simpa using h (σ i)
  rw [e, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun i => ν (s i))

variable {n : ℕ}

/-- The inputs whose coordinates increase in the order `σ`: `x (σ 0) < x (σ 1) < ...`. -/
private theorem measurableSet_strictMono_comp (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {x : Fin n → ℝ | StrictMono (x ∘ σ)} := by
  have e : {x : Fin n → ℝ | StrictMono (x ∘ σ)} =
      ⋂ i : Fin n, ⋂ j : Fin n, {x : Fin n → ℝ | i < j → x (σ i) < x (σ j)} := by
    ext x; simp [StrictMono]
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases h : i < j
  · simp only [h, true_implies]
    exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  · simp [h]

/-- A strictly increasing order of the coordinates is the sorting permutation. -/
private theorem eq_sort_of_strictMono {x : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (h : StrictMono (x ∘ σ)) : σ = Tuple.sort x := by
  rw [Tuple.eq_sort_iff]
  refine ⟨h.monotone, fun i j hij hx => ?_⟩
  exact absurd hx (h hij).ne

/-- Exchangeable coordinates without ties. If a probability measure on `Fin n → ℝ` is unchanged by
every permutation of the coordinates (`μ.map (· ∘ σ) = μ`) and a tie `x i = x j` (`i ≠ j`) has
probability zero, each of the `n!` orderings has probability `1 / n!`: for every permutation `σ`,
the inputs with `x (σ 0) < x (σ 1) < ...` have probability `1 / n!`. Independent coordinates with
one law that has no atoms, such as independent standard normal numbers, are of this kind. -/
theorem measure_strictMono_comp_perm {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (hperm : ∀ σ : Equiv.Perm (Fin n), μ.map (fun x => x ∘ σ) = μ)
    (hties : ∀ i j : Fin n, i ≠ j → μ {x | x i = x j} = 0) (σ : Equiv.Perm (Fin n)) :
    μ {x | StrictMono (x ∘ σ)} = ((n.factorial : ℝ≥0∞))⁻¹ := by
  set S : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun τ => {x | StrictMono (x ∘ τ)} with hSdef
  have hmeas : ∀ τ, MeasurableSet (S τ) := measurableSet_strictMono_comp
  -- every ordering has the probability of the increasing one
  have hcomp : ∀ τ : Equiv.Perm (Fin n), Measurable (fun x : Fin n → ℝ => x ∘ τ) := fun τ =>
    measurable_pi_iff.2 fun i => measurable_pi_apply (τ i)
  have hsame : ∀ τ, μ (S τ) = μ (S 1) := by
    intro τ
    have hpre : S τ = (fun x : Fin n → ℝ => x ∘ τ) ⁻¹' S 1 := by
      ext x; simp [hSdef, Function.comp_def]
    rw [hpre, ← Measure.map_apply (hcomp τ) (hmeas 1), hperm τ]
  -- the orderings are disjoint
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro τ τ' hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    exact (eq_sort_of_strictMono hx).trans (eq_sort_of_strictMono hx').symm
  -- and cover every input without ties, so all inputs but a null set
  have hcover : {x : Fin n → ℝ | Function.Injective x} ⊆ ⋃ τ, S τ := by
    intro x hx
    exact mem_iUnion.2 ⟨Tuple.sort x, (Tuple.monotone_sort x).strictMono_of_injective
      (hx.comp (Tuple.sort x).injective)⟩
  have hnull : μ {x : Fin n → ℝ | Function.Injective x}ᶜ = 0 := by
    have hsub : {x : Fin n → ℝ | Function.Injective x}ᶜ ⊆
        ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {x : Fin n → ℝ | x i = x j} := by
      intro x hx
      simp only [mem_compl_iff, mem_ofPred_eq, Function.Injective, not_forall] at hx
      obtain ⟨i, j, hij, hne⟩ := hx
      exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hne, hij⟩⟩⟩
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun h => ?_
    exact hties i j h
  have hunion : μ (⋃ τ, S τ) = 1 := by
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ = μ ((⋃ τ, S τ) ∪ (⋃ τ, S τ)ᶜ) := by rw [union_compl_self]
      _ ≤ μ (⋃ τ, S τ) + μ (⋃ τ, S τ)ᶜ := measure_union_le _ _
      _ = μ (⋃ τ, S τ) := by
          rw [measure_mono_null (compl_subset_compl.2 hcover) hnull, add_zero]
  rw [measure_iUnion hdisj hmeas, tsum_fintype, Finset.sum_congr rfl fun τ _ => hsame τ,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hunion
  change μ (S σ) = _
  rw [hsame σ]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hunion)

end Orderings

section BySymmetry

variable {n : ℕ}

/-- Probability by symmetry. Let `f k` (`k : κ`, finitely many) be measurable maps that keep the
measure (`μ.map (f k) = μ`) and the set `S` (`f k x ∈ S ↔ x ∈ S`). If the sets `{x | f k x ∈ D}`
are pairwise disjoint and cover all inputs but a null set (`D` is a fundamental domain), then
`μ S = (number of maps) * μ (S ∩ D)`: it is enough to know the event on `D`. -/
theorem measure_eq_card_mul_measure_inter {κ α : Type*} [Fintype κ] [MeasurableSpace α]
    {μ : Measure α} {f : κ → α → α} (hf : ∀ k, Measurable (f k)) (hμ : ∀ k, μ.map (f k) = μ)
    {S D : Set α} (hSm : MeasurableSet S) (hDm : MeasurableSet D)
    (hS : ∀ k x, f k x ∈ S ↔ x ∈ S)
    (hdisj : Pairwise fun k l => Disjoint (f k ⁻¹' D) (f l ⁻¹' D))
    (hcover : μ (⋃ k, f k ⁻¹' D)ᶜ = 0) :
    μ S = Fintype.card κ * μ (S ∩ D) := by
  have hpre : ∀ k, S ∩ f k ⁻¹' D = f k ⁻¹' (S ∩ D) := by
    intro k
    ext x
    simp only [mem_inter_iff, mem_preimage, hS k x]
  have hpiece : ∀ k, μ (S ∩ f k ⁻¹' D) = μ (S ∩ D) := by
    intro k
    rw [hpre k, ← Measure.map_apply (hf k) (hSm.inter hDm), hμ k]
  have hm : ∀ k, MeasurableSet (S ∩ f k ⁻¹' D) := fun k => hSm.inter (hf k hDm)
  have hd : Pairwise (Function.onFun Disjoint fun k => S ∩ f k ⁻¹' D) := by
    intro k l hkl
    exact Disjoint.mono inter_subset_right inter_subset_right (hdisj hkl)
  calc μ S = μ (S ∩ ⋃ k, f k ⁻¹' D) := (measure_inter_conull hcover).symm
    _ = μ (⋃ k, S ∩ f k ⁻¹' D) := by rw [inter_iUnion]
    _ = ∑ k, μ (S ∩ f k ⁻¹' D) := by rw [measure_iUnion hd hm, tsum_fintype]
    _ = Fintype.card κ * μ (S ∩ D) := by
        rw [Finset.sum_congr rfl fun k _ => hpiece k, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]

/-- Sorted inputs are enough. If a measure on `Fin n → ℝ` is unchanged by every permutation of the
coordinates and ties have probability zero, a measurable event `S` that does not depend on the
order of the coordinates (`x ∘ σ ∈ S ↔ x ∈ S`) has `n!` times the probability of its part where the
coordinates increase: `μ S = n! * μ (S ∩ {x | StrictMono x})`. -/
theorem measure_eq_factorial_mul_measure_inter_strictMono {μ : Measure (Fin n → ℝ)}
    (hperm : ∀ σ : Equiv.Perm (Fin n), μ.map (fun x => x ∘ σ) = μ)
    (hties : ∀ i j : Fin n, i ≠ j → μ {x | x i = x j} = 0) {S : Set (Fin n → ℝ)}
    (hSm : MeasurableSet S) (hS : ∀ (σ : Equiv.Perm (Fin n)) x, x ∘ σ ∈ S ↔ x ∈ S) :
    μ S = n.factorial * μ (S ∩ {x | StrictMono x}) := by
  have hcomp : ∀ σ : Equiv.Perm (Fin n), Measurable (fun x : Fin n → ℝ => x ∘ σ) := fun σ =>
    measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  have hD : MeasurableSet {x : Fin n → ℝ | StrictMono x} := by
    have e : {x : Fin n → ℝ | StrictMono x} =
        ⋂ i : Fin n, ⋂ j : Fin n, {x : Fin n → ℝ | i < j → x i < x j} := by
      ext x; simp [StrictMono]
    rw [e]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases h : i < j
    · simp only [h, true_implies]
      exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    · simp [h]
  have h := measure_eq_card_mul_measure_inter (κ := Equiv.Perm (Fin n)) (f := fun σ x => x ∘ σ)
    hcomp hperm hSm hD hS ?_ ?_
  · rw [h, Fintype.card_perm, Fintype.card_fin]
  · intro σ τ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    exact (eq_sort_of_strictMono hx).trans (eq_sort_of_strictMono hx').symm
  · have hsub : (⋃ σ : Equiv.Perm (Fin n), (fun x : Fin n → ℝ => x ∘ σ) ⁻¹' {x | StrictMono x})ᶜ ⊆
        ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {x : Fin n → ℝ | x i = x j} := by
      intro x hx
      by_contra hno
      apply hx
      have hinj : Function.Injective x := by
        intro i j hij
        by_contra hne
        exact hno (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hne, hij⟩⟩⟩)
      exact mem_iUnion.2 ⟨Tuple.sort x, (Tuple.monotone_sort x).strictMono_of_injective
        (hinj.comp (Tuple.sort x).injective)⟩
    refine measure_mono_null hsub ?_
    exact measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun h =>
      hties i j h

end BySymmetry

end MechLib
