import MechLib.IndependentCoordinates
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The top values and the ranks of exchangeable coordinates

`IsTopValues x p`: positions `p 0, …, p (k - 1)` hold the `k` largest coordinates of `x`, in
decreasing order, strictly. `rankAbove x i`: the number of coordinates above `x i` (`0` for the
largest, `(n - 1)/2` for the median of an odd number).

* Exchangeable coordinates without ties (a probability measure unchanged by every permutation of
  the coordinates, ties of probability zero): given positions hold the top `k` in a given order with
  probability `1 / n.descFactorial k` (`measure_isTopValues`; for standard normal numbers
  `stdGaussianPi_isTopValues`): `1/720` for the top three of ten. A given coordinate has a given
  rank with probability `1 / n` (`measure_rankAbove_eq`).
* Independent coordinates with one law `ν`:
  - the top values and the rest (`pi_isTopValues_lintegral`): the probability that the top `k`
    sit at `p` with values in `A` and every other coordinate `q` in `B q` is the integral over
    decreasing `y ∈ A` of `∏ q, ν (B q ∩ {t | t < every y a})`. Given the top values, the other
    coordinates are independent with law `ν` below the smallest of them.
  - one coordinate and those above it (`pi_above_eq_lintegral`), and the coordinate at a given
    rank (`pi_rankAbove_eq_lintegral`):
    `P(x i ∈ A, exactly r above) = C(n-1, r) ∫_A ν(t < ·)ʳ ν(· ≤ t)^(n-1-r) dν(t)`.
* Facts used on the way: relabelling (`isTopValues_comp_perm`, `rankAbove_comp_perm`), uniqueness
  (`IsTopValues.unique`, `rankAbove_injective`) and existence without ties (`exists_isTopValues`,
  `exists_rankAbove_eq`).
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section TopValues

variable {n k : ℕ}

/-- Positions `p 0, …, p (k - 1)` hold the `k` largest coordinates of `x`, in decreasing order,
strictly: `x (p 0) > x (p 1) > …`, and every other coordinate is below all of them. -/
def IsTopValues (x : Fin n → ℝ) (p : Fin k ↪ Fin n) : Prop :=
  StrictAnti (fun a => x (p a)) ∧ ∀ q, q ∉ range p → ∀ a, x q < x (p a)

theorem isTopValues_comp_perm {x : Fin n → ℝ} (τ : Equiv.Perm (Fin n)) {p : Fin k ↪ Fin n} :
    IsTopValues (x ∘ τ) p ↔ IsTopValues x (p.trans τ.toEmbedding) := by
  unfold IsTopValues
  simp only [Function.comp_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  refine and_congr Iff.rfl ⟨fun h q hq a => ?_, fun h q hq a => ?_⟩
  · have hq' : τ.symm q ∉ range p := by
      rintro ⟨b, hb⟩
      apply hq
      exact ⟨b, by simp [hb]⟩
    simpa using h (τ.symm q) hq' a
  · refine h (τ q) ?_ a
    rintro ⟨b, hb⟩
    apply hq
    exact ⟨b, τ.injective (by simpa using hb)⟩

theorem measurableSet_isTopValues (p : Fin k ↪ Fin n) :
    MeasurableSet {x : Fin n → ℝ | IsTopValues x p} := by
  classical
  have e : {x : Fin n → ℝ | IsTopValues x p} =
      (⋂ a : Fin k, ⋂ b : Fin k, {x : Fin n → ℝ | a < b → x (p b) < x (p a)}) ∩
      ⋂ q : Fin n, ⋂ a : Fin k, {x : Fin n → ℝ | q ∉ range p → x q < x (p a)} := by
    ext x
    simp only [IsTopValues, StrictAnti, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun a b hab => h1 hab, fun q a hq => h2 q hq a⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun a b hab => h1 a b hab, fun q hq a => h2 q a hq⟩
  rw [e]
  refine (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_).inter
    (MeasurableSet.iInter fun q => MeasurableSet.iInter fun a => ?_)
  · by_cases h : a < b
    · simp only [h, true_implies]
      exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    · simp [h]
  · by_cases h : q ∈ range p
    · simp [h]
    · simp only [h, not_false_eq_true, true_implies]
      exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

/-- Two embeddings cannot both hold the top values. -/
theorem IsTopValues.unique {x : Fin n → ℝ} {p p' : Fin k ↪ Fin n} (h : IsTopValues x p)
    (h' : IsTopValues x p') : p = p' := by
  classical
  -- the two ranges agree
  have hsub : ∀ {p p' : Fin k ↪ Fin n}, IsTopValues x p → IsTopValues x p' →
      range p ⊆ range p' := by
    intro p p' h h' u hu
    by_contra hu'
    -- the ranges have the same size, so `range p'` has a point outside `range p`
    have hcard : (Finset.univ.map p') ⊆ Finset.univ.map p → False := by
      intro hs
      have hle := Finset.card_le_card hs
      have heq : (Finset.univ.map p') = Finset.univ.map p :=
        Finset.eq_of_subset_of_card_le hs (by simp)
      apply hu'
      obtain ⟨a, rfl⟩ := hu
      have : p a ∈ Finset.univ.map p' := by rw [heq]; simp
      simpa using this
    have : ¬ (Finset.univ.map p') ⊆ Finset.univ.map p := fun hs => hcard hs
    rw [Finset.not_subset] at this
    obtain ⟨v, hv, hvp⟩ := this
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hv hvp
    obtain ⟨b, rfl⟩ := hv
    obtain ⟨a, rfl⟩ := hu
    have h1 := h'.2 (p a) hu' b
    have h2 := h.2 (p' b) (by rintro ⟨c, hc⟩; exact hvp c hc) a
    linarith
  have hr : range p = range p' := (hsub h h').antisymm (hsub h' h)
  have hfun : (fun a => x (p a)) = fun a => x (p' a) := by
    refine (StrictAnti.range_inj_of_wellFoundedGT h.1 h'.1).1 ?_
    rw [show (range fun a => x (p a)) = x '' range p by ext; simp,
      show (range fun a => x (p' a)) = x '' range p' by ext; simp, hr]
  ext a
  have hmem : p' a ∈ range p := hr ▸ ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := hmem
  have : x (p a) = x (p b) := by rw [hb]; exact congrFun hfun a
  have hab : a = b := h.1.injective this
  exact congrArg Fin.val ((congrArg p hab).trans hb)

/-- Coordinates without ties have top values, for every `k ≤ n`. -/
theorem exists_isTopValues {x : Fin n → ℝ} (hx : Function.Injective x) (hk : k ≤ n) :
    ∃ p : Fin k ↪ Fin n, IsTopValues x p := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), StrictMono (x ∘ σ) :=
    ⟨Tuple.sort x, (Tuple.monotone_sort x).strictMono_of_injective
      (hx.comp (Tuple.sort x).injective)⟩
  refine ⟨⟨fun a => σ (Fin.rev (Fin.castLE hk a)), fun a b h => ?_⟩, fun a b hab => ?_,
    fun q hq a => ?_⟩
  · exact Fin.castLE_injective hk (Fin.rev_injective (σ.injective h))
  · change x (σ (Fin.rev (Fin.castLE hk b))) < x (σ (Fin.rev (Fin.castLE hk a)))
    refine hσ (Fin.rev_lt_rev.2 (Fin.lt_def.2 ?_))
    rw [Fin.val_castLE, Fin.val_castLE]
    exact Fin.lt_def.1 hab
  · change x q < x (σ (Fin.rev (Fin.castLE hk a)))
    obtain ⟨m, rfl⟩ : ∃ m, σ m = q := ⟨σ.symm q, σ.apply_symm_apply q⟩
    have hlt : m < Fin.rev (Fin.castLE hk a) := by
      by_contra hle
      push Not at hle
      have hrev : (Fin.rev m).val < k := by
        have h2 := Fin.rev_le_rev.2 hle
        rw [Fin.rev_rev] at h2
        have h3 : (Fin.rev m).val ≤ (Fin.castLE hk a).val := h2
        rw [Fin.val_castLE] at h3
        omega
      apply hq
      refine ⟨⟨(Fin.rev m).val, hrev⟩, ?_⟩
      change σ (Fin.rev (Fin.castLE hk ⟨(Fin.rev m).val, hrev⟩)) = σ m
      have h4 : Fin.castLE hk ⟨(Fin.rev m).val, hrev⟩ = Fin.rev m := Fin.ext (by simp)
      rw [h4, Fin.rev_rev]
    exact hσ hlt

/-- Any embedding of `Fin k` is any other one followed by a permutation. -/
private theorem exists_perm_trans (p p' : Fin k ↪ Fin n) :
    ∃ τ : Equiv.Perm (Fin n), p.trans τ.toEmbedding = p' := by
  classical
  set e : range p ≃ range p' :=
    (Equiv.ofInjective p p.injective).symm.trans (Equiv.ofInjective p' p'.injective)
  refine ⟨e.extendSubtype, ?_⟩
  ext a
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  rw [Equiv.extendSubtype_apply_of_mem e (p a) ⟨a, rfl⟩]
  simp [e]

/-- The top values of exchangeable coordinates without ties. If a probability measure on
`Fin n → ℝ` is unchanged by every permutation of the coordinates and ties have probability zero,
then any `k` given positions, in a given order, hold the `k` largest coordinates in decreasing order
with probability `(n - k)! / n! = 1 / n.descFactorial k`: `1/n` for the largest, `1/(n (n-1))` for
the top two, `1/720` for the top three of ten. -/
theorem measure_isTopValues {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (hperm : ∀ σ : Equiv.Perm (Fin n), μ.map (fun x => x ∘ σ) = μ)
    (hties : ∀ i j : Fin n, i ≠ j → μ {x | x i = x j} = 0) (p : Fin k ↪ Fin n) :
    μ {x | IsTopValues x p} = ((n.descFactorial k : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hk : k ≤ n := by
    simpa using Fintype.card_le_of_embedding p
  set E : (Fin k ↪ Fin n) → Set (Fin n → ℝ) := fun p => {x | IsTopValues x p} with hE
  have hcomp : ∀ τ : Equiv.Perm (Fin n), Measurable (fun x : Fin n → ℝ => x ∘ τ) := fun τ =>
    measurable_pi_iff.2 fun i => measurable_pi_apply (τ i)
  have hsame : ∀ p', μ (E p') = μ (E p) := by
    intro p'
    obtain ⟨τ, hτ⟩ := exists_perm_trans p p'
    have hpre : E p' = (fun x : Fin n → ℝ => x ∘ τ) ⁻¹' E p := by
      ext x
      simp only [hE, mem_preimage, mem_ofPred_eq, isTopValues_comp_perm, hτ]
    rw [hpre, ← Measure.map_apply (hcomp τ) (measurableSet_isTopValues p), hperm τ]
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro p₁ p₂ hne
    exact Set.disjoint_left.2 fun x hx hx' => hne (IsTopValues.unique hx hx')
  have hcover : {x : Fin n → ℝ | Function.Injective x} ⊆ ⋃ p', E p' := by
    intro x hx
    obtain ⟨p', hp'⟩ := exists_isTopValues hx hk
    exact mem_iUnion.2 ⟨p', hp'⟩
  have hnull : μ {x : Fin n → ℝ | Function.Injective x}ᶜ = 0 := by
    have hsub : {x : Fin n → ℝ | Function.Injective x}ᶜ ⊆
        ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {x : Fin n → ℝ | x i = x j} := by
      intro x hx
      simp only [mem_compl_iff, mem_ofPred_eq, Function.Injective, not_forall] at hx
      obtain ⟨i, j, hij, hne⟩ := hx
      exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hne, hij⟩⟩⟩
    exact measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun h => hties i j h)
  have hunion : μ (⋃ p', E p') = 1 := by
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ = μ ((⋃ p', E p') ∪ (⋃ p', E p')ᶜ) := by rw [union_compl_self]
      _ ≤ μ (⋃ p', E p') + μ (⋃ p', E p')ᶜ := measure_union_le _ _
      _ = μ (⋃ p', E p') := by
          rw [measure_mono_null (compl_subset_compl.2 hcover) hnull, add_zero]
  rw [measure_iUnion hdisj (fun p' => measurableSet_isTopValues p'), tsum_fintype,
    Finset.sum_congr rfl fun p' _ => hsame p', Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at hunion
  change μ (E p) = _
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hunion)

/-- Independent standard normal numbers: `k` given positions hold the `k` largest in a given order
with probability `1 / n.descFactorial k`. -/
theorem stdGaussianPi_isTopValues (p : Fin k ↪ Fin n) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) {x | IsTopValues x p} =
      ((n.descFactorial k : ℕ) : ℝ≥0∞)⁻¹ := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measure_isTopValues (fun σ => map_comp_perm_pi σ)
    (fun i j h => pi_tie_null (gaussianReal 0 1) h) p

theorem measurableSet_strictAnti : MeasurableSet {y : Fin k → ℝ | StrictAnti y} := by
  have e : {y : Fin k → ℝ | StrictAnti y} =
      ⋂ a : Fin k, ⋂ b : Fin k, {y : Fin k → ℝ | a < b → y b < y a} := by
    ext y
    simp [StrictAnti]
  rw [e]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  by_cases h : a < b
  · simp only [h, true_implies]
    exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  · simp [h]

/-- The law of the top values of independent coordinates with one law `ν`, and of the rest. The
probability that positions `p 0, …, p (k-1)` hold the `k` largest coordinates in decreasing order,
with these values in `A` and every other coordinate `q` in `B q`, is the integral over decreasing
`y ∈ A` (the top values, with law `ν` each) of `∏ q, ν (B q ∩ {t | t < every y a})`: given the top
values, the other coordinates are independent with law `ν` below the smallest of them. With
`B q = univ` and `ν` the standard normal law, the integrand is `Φ(y (k-1))^(n-k)`. -/
theorem pi_isTopValues_lintegral (ν : Measure ℝ) [SigmaFinite ν] (p : Fin k ↪ Fin n)
    {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) {B : Fin n → Set ℝ}
    (hB : ∀ q, MeasurableSet (B q)) :
    Measure.pi (fun _ : Fin n => ν)
        {x | IsTopValues x p ∧ (fun a => x (p a)) ∈ A ∧ ∀ q, q ∉ range p → x q ∈ B q} =
      ∫⁻ y in A ∩ {y | StrictAnti y}, ∏ q : {q // q ∉ range p},
        ν (B q ∩ {t | ∀ a, t < y a}) ∂(Measure.pi fun _ : Fin k => ν) := by
  classical
  set e : Fin k ≃ range p := Equiv.ofInjective p p.injective with he
  have he' : ∀ a, ((e a : range p) : Fin n) = p a := fun a => rfl
  set g : ((range p) → ℝ) → (Fin k → ℝ) := fun z a => z (e a) with hg
  have hgm : Measurable g := Measurable.of_eval fun a => measurable_pi_apply (e a)
  set A' : Set ((range p) → ℝ) := g ⁻¹' (A ∩ {y | StrictAnti y}) with hA'
  set C : {q // q ∉ range p} → ((range p) → ℝ) → Set ℝ :=
    fun q z => B q ∩ {t | ∀ a, t < z (e a)} with hC
  have hset : {x : Fin n → ℝ | IsTopValues x p ∧ (fun a => x (p a)) ∈ A ∧
      ∀ q, q ∉ range p → x q ∈ B q} =
      {x | (fun i : {i // i ∈ range p} => x i) ∈ A' ∧
        ∀ q : {q // ¬q ∈ range p}, x q ∈ C q (fun i => x i)} := by
    ext x
    simp only [IsTopValues, mem_ofPred_eq, hA', hC, hg, mem_preimage, mem_inter_iff, he',
      Subtype.forall]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h3, h1⟩, fun q hq => ⟨h4 q hq, fun a => h2 q hq a⟩⟩
    · rintro ⟨⟨h3, h1⟩, h4⟩
      exact ⟨⟨h1, fun q hq a => (h4 q hq).2 a⟩, h3, fun q hq => (h4 q hq).1⟩
  have hA'm : MeasurableSet A' := hgm (hA.inter measurableSet_strictAnti)
  have hT : MeasurableSet {z : ((range p) → ℝ) × ({q // ¬q ∈ range p} → ℝ) |
      z.1 ∈ A' ∧ ∀ q, z.2 q ∈ C q z.1} := by
    have e2 : {z : ((range p) → ℝ) × ({q // ¬q ∈ range p} → ℝ) | z.1 ∈ A' ∧ ∀ q, z.2 q ∈ C q z.1} =
        (Prod.fst ⁻¹' A') ∩ ⋂ q : {q // ¬q ∈ range p},
          ({z : ((range p) → ℝ) × ({q // ¬q ∈ range p} → ℝ) | z.2 q ∈ B q} ∩
            ⋂ a, {z : ((range p) → ℝ) × ({q // ¬q ∈ range p} → ℝ) | z.2 q < z.1 (e a)}) := by
      ext z
      simp only [hC, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
    rw [e2]
    refine (measurable_fst hA'm).inter (MeasurableSet.iInter fun q => ?_)
    refine (((measurable_pi_apply q).comp measurable_snd) (hB q)).inter
      (MeasurableSet.iInter fun a => measurableSet_lt ((measurable_pi_apply q).comp measurable_snd)
        ((measurable_pi_apply _).comp measurable_fst))
  rw [hset, pi_setOf_split ν (fun i => i ∈ range p) hA'm hT]
  -- move the integral from the positions in `range p` to `Fin k`
  have hmp := measurePreserving_piCongrLeft (fun _ : range p => ν) e
  have hpre : (MeasurableEquiv.piCongrLeft (fun _ : range p => ℝ) e) ⁻¹' A' =
      A ∩ {y | StrictAnti y} := by
    ext y
    simp only [hA', mem_preimage, hg]
    have : (fun a => (MeasurableEquiv.piCongrLeft (fun _ : range p => ℝ) e) y (e a)) = y := by
      funext a
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e y a
    rw [this]
  rw [← hpre]
  symm
  convert hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun z => ∏ q : {q // q ∉ range p}, ν (C q z)) A' using 3
  · congr!
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e _ _).symm
  · congr!

end TopValues

section Ranks

variable {n : ℕ}

/-- The number of coordinates above `x i`: `0` for the largest, `1` for the second largest,
`(n - 1) / 2` for the median of an odd number of coordinates. -/
noncomputable def rankAbove (x : Fin n → ℝ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => x i < x j).card

theorem rankAbove_comp_perm (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    rankAbove (x ∘ σ) i = rankAbove x (σ i) := by
  unfold rankAbove
  refine Finset.card_bij (fun j _ => σ j) (fun j hj => ?_) (fun a _ b _ h => σ.injective h)
    (fun j hj => ⟨σ.symm j, ?_, by simp⟩)
  · simpa using hj
  · simpa using hj

theorem rankAbove_lt (x : Fin n → ℝ) (i : Fin n) : rankAbove x i < n := by
  unfold rankAbove
  calc (Finset.univ.filter fun j => x i < x j).card ≤ (Finset.univ.erase i).card := by
        refine Finset.card_le_card fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_erase.2 ⟨fun h => by rw [h] at hj; exact lt_irrefl _ hj,
          Finset.mem_univ _⟩
    _ < n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        exact Nat.sub_lt (Fin.pos i) one_pos

/-- Without ties, different coordinates have different ranks. -/
theorem rankAbove_injective {x : Fin n → ℝ} (hx : Function.Injective x) :
    Function.Injective (rankAbove x) := by
  have key : ∀ i i', x i < x i' → rankAbove x i' < rankAbove x i := by
    intro i i' h
    unfold rankAbove
    refine Finset.card_lt_card ⟨fun j hj => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact h.trans hj
    · have : i' ∈ Finset.univ.filter fun j => x i' < x j :=
        hsub (by simp [h])
      simp at this
  intro i i' hr
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hx h)) with h | h
  · exact absurd hr (key i i' h).ne'
  · exact absurd hr (key i' i h).ne

/-- Without ties, every rank below `n` is held by some coordinate. -/
theorem exists_rankAbove_eq {x : Fin n → ℝ} (hx : Function.Injective x) {r : ℕ} (hr : r < n) :
    ∃ i, rankAbove x i = r := by
  set f : Fin n → Fin n := fun i => ⟨rankAbove x i, rankAbove_lt x i⟩
  have hf : Function.Injective f := fun a b h => rankAbove_injective hx (congrArg Fin.val h)
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hf) ⟨r, hr⟩
  exact ⟨i, congrArg Fin.val hi⟩

/-- Exchangeable coordinates without ties: a given coordinate has a given rank (for instance it is
the median, or the second largest) with probability `1 / n`. -/
theorem measure_rankAbove_eq {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (hperm : ∀ σ : Equiv.Perm (Fin n), μ.map (fun x => x ∘ σ) = μ)
    (hties : ∀ i j : Fin n, i ≠ j → μ {x | x i = x j} = 0) (i : Fin n) {r : ℕ} (hr : r < n) :
    μ {x | rankAbove x i = r} = (n : ℝ≥0∞)⁻¹ := by
  classical
  set I : Set (Fin n → ℝ) := {x | Function.Injective x}
  have hnull : μ Iᶜ = 0 := by
    have hsub : Iᶜ ⊆ ⋃ a : Fin n, ⋃ b : Fin n, ⋃ (_ : a ≠ b), {x : Fin n → ℝ | x a = x b} := by
      intro x hx
      simp only [I, mem_compl_iff, mem_ofPred_eq, Function.Injective, not_forall] at hx
      obtain ⟨a, b, hab, hne⟩ := hx
      exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨hne, hab⟩⟩⟩
    exact measure_mono_null hsub (measure_iUnion_null fun a => measure_iUnion_null fun b =>
      measure_iUnion_null fun h => hties a b h)
  have hIm : MeasurableSet I := by
    have e : Iᶜ = ⋃ a : Fin n, ⋃ b : Fin n, ⋃ (_ : a ≠ b), {x : Fin n → ℝ | x a = x b} := by
      ext x
      simp only [I, mem_compl_iff, mem_ofPred_eq, Function.Injective, not_forall, mem_iUnion]
      constructor
      · rintro ⟨a, b, hab, hne⟩
        exact ⟨a, b, hne, hab⟩
      · rintro ⟨a, b, hne, hab⟩
        exact ⟨a, b, hab, hne⟩
    rw [← compl_compl I, e]
    refine (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
      MeasurableSet.iUnion fun _ => ?_).compl
    exact measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)
  set E : Fin n → Set (Fin n → ℝ) := fun j => {x | rankAbove x j = r} with hE
  have hEm : ∀ j, MeasurableSet (E j) := by
    intro j
    have e : E j = ⋃ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = r),
        {x : Fin n → ℝ | ∀ k, x j < x k ↔ k ∈ T} := by
      ext x
      simp only [hE, rankAbove, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, exists_prop]
      constructor
      · intro h
        exact ⟨_, h, fun k => by simp⟩
      · rintro ⟨T, hT, hx⟩
        have : (Finset.univ.filter fun k => x j < x k) = T := by
          ext k
          simp [hx k]
        rw [this, hT]
    rw [e]
    refine Finset.measurableSet_biUnion _ fun T _ => ?_
    have e2 : {x : Fin n → ℝ | ∀ k, x j < x k ↔ k ∈ T} =
        ⋂ k, {x : Fin n → ℝ | x j < x k ↔ k ∈ T} := by
      ext x
      simp
    rw [e2]
    refine MeasurableSet.iInter fun k => ?_
    by_cases hk : k ∈ T
    · simp only [hk, iff_true]
      exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    · simp only [hk, iff_false, not_lt]
      exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  have hcomp : ∀ τ : Equiv.Perm (Fin n), Measurable (fun x : Fin n → ℝ => x ∘ τ) := fun τ =>
    measurable_pi_iff.2 fun i => measurable_pi_apply (τ i)
  have hsame : ∀ j, μ (E j ∩ I) = μ (E i ∩ I) := by
    intro j
    rw [measure_inter_conull' (measure_mono_null (fun x hx => hx.2) hnull),
      measure_inter_conull' (measure_mono_null (fun x hx => hx.2) hnull)]
    set τ := Equiv.swap i j
    have hpre : E j = (fun x : Fin n → ℝ => x ∘ τ) ⁻¹' E i := by
      ext x
      simp only [hE, mem_preimage, mem_ofPred_eq, rankAbove_comp_perm, τ, Equiv.swap_apply_left]
    rw [hpre, ← Measure.map_apply (hcomp τ) (hEm i), hperm τ]
  have hdisj : Pairwise (Function.onFun Disjoint fun j => E j ∩ I) := by
    intro j j' hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    exact rankAbove_injective hx.2 (hx.1.trans hx'.1.symm)
  have hcover : I ⊆ ⋃ j, E j ∩ I := by
    intro x hx
    obtain ⟨j, hj⟩ := exists_rankAbove_eq hx hr
    exact mem_iUnion.2 ⟨j, hj, hx⟩
  have hunion : μ (⋃ j, E j ∩ I) = 1 := by
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = μ I := ((prob_compl_eq_zero_iff hIm).1 hnull).symm
      _ ≤ μ (⋃ j, E j ∩ I) := measure_mono hcover
  rw [measure_iUnion hdisj (fun j => (hEm j).inter hIm), tsum_fintype,
    Finset.sum_congr rfl fun j _ => hsame j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hunion
  rw [show μ {x | rankAbove x i = r} = μ (E i ∩ I) by
    rw [measure_inter_conull' (measure_mono_null (fun x hx => hx.2) hnull)]]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hunion)

/-- The law of one coordinate and of the coordinates above it. For independent coordinates with one
law `ν`: the probability that `x i ∈ A` and that exactly the coordinates in `U` (a set without `i`)
are above `x i` is `∫_A ν(t < ·)^|U| ν(· ≤ t)^(n - 1 - |U|) dν(t)`. -/
theorem pi_above_eq_lintegral (ν : Measure ℝ) [SigmaFinite ν] (i : Fin n) (U : Finset (Fin n))
    (hiU : i ∉ U) {A : Set ℝ} (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin n => ν) {x | x i ∈ A ∧ ∀ j, j ≠ i → (x i < x j ↔ j ∈ U)} =
      ∫⁻ t in A, ν (Ioi t) ^ U.card * ν (Iic t) ^ (n - 1 - U.card) ∂ν := by
  classical
  have : Unique {k : Fin n // k = i} := ⟨⟨⟨i, rfl⟩⟩, fun y => Subtype.ext y.2⟩
  set A' : Set ({k : Fin n // k = i} → ℝ) := {y | y ⟨i, rfl⟩ ∈ A}
  set C : {k : Fin n // ¬k = i} → ({k : Fin n // k = i} → ℝ) → Set ℝ :=
    fun j y => if j.1 ∈ U then Ioi (y ⟨i, rfl⟩) else Iic (y ⟨i, rfl⟩) with hC
  have hset : {x : Fin n → ℝ | x i ∈ A ∧ ∀ j, j ≠ i → (x i < x j ↔ j ∈ U)} =
      {x | (fun k : {k // k = i} => x k) ∈ A' ∧
        ∀ k : {k : Fin n // ¬k = i}, x k ∈ C k (fun k => x k)} := by
    ext x
    simp only [A', hC, mem_ofPred_eq, Subtype.forall]
    constructor
    · rintro ⟨hxA, h⟩
      refine ⟨hxA, fun j hj => ?_⟩
      by_cases hU : j ∈ U
      · simp only [hU, ↓reduceIte]
        exact (h j hj).2 hU
      · simp only [hU, ↓reduceIte]
        exact not_lt.1 fun hlt => hU ((h j hj).1 hlt)
    · rintro ⟨hxA, h⟩
      refine ⟨hxA, fun j hj => ?_⟩
      have hj' := h j hj
      by_cases hU : j ∈ U
      · simp only [hU, ↓reduceIte] at hj'
        exact ⟨fun _ => hU, fun _ => hj'⟩
      · simp only [hU, ↓reduceIte] at hj'
        exact ⟨fun hlt => absurd hlt (not_lt.2 hj'), fun h' => absurd h' hU⟩
  have hA' : MeasurableSet A' := (measurable_pi_apply _) hA
  have hT : MeasurableSet {z : ({k : Fin n // k = i} → ℝ) × ({k : Fin n // ¬k = i} → ℝ) |
      z.1 ∈ A' ∧ ∀ k, z.2 k ∈ C k z.1} := by
    have e : {z : ({k : Fin n // k = i} → ℝ) × ({k : Fin n // ¬k = i} → ℝ) |
        z.1 ∈ A' ∧ ∀ k, z.2 k ∈ C k z.1} =
        (Prod.fst ⁻¹' A') ∩ ⋂ k : {k : Fin n // ¬k = i},
          {z : ({k : Fin n // k = i} → ℝ) × ({k : Fin n // ¬k = i} → ℝ) |
            z.2 k ∈ C k z.1} := by
      ext z
      simp
    rw [e]
    refine (measurable_fst hA').inter (MeasurableSet.iInter fun k => ?_)
    by_cases h : k.1 ∈ U
    · simp only [hC, h, ite_true, mem_Ioi]
      exact measurableSet_lt ((measurable_pi_apply _).comp measurable_fst)
        ((measurable_pi_apply _).comp measurable_snd)
    · simp only [hC, h, ite_false, mem_Iic]
      exact measurableSet_le ((measurable_pi_apply _).comp measurable_snd)
        ((measurable_pi_apply _).comp measurable_fst)
  rw [hset, pi_setOf_split ν _ hA' hT]
  -- the product splits by membership in `U`
  have hprod : ∀ y : {k : Fin n // k = i} → ℝ, ∏ k : {k : Fin n // ¬k = i}, ν (C k y) =
      ν (Ioi (y ⟨i, rfl⟩)) ^ U.card * ν (Iic (y ⟨i, rfl⟩)) ^ (n - 1 - U.card) := by
    intro y
    simp only [hC]
    rw [Finset.prod_congr rfl fun k _ => apply_ite ν _ _ _, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const]
    have h1 : (Finset.univ.filter fun k : {k : Fin n // ¬k = i} => k.1 ∈ U).card = U.card := by
      refine Finset.card_bij (fun k _ => k.1) (fun k hk => by simpa using hk)
        (fun a _ b _ h => Subtype.ext h) (fun j hj => ⟨⟨j, fun h => hiU (h ▸ hj)⟩, ?_, rfl⟩)
      simpa using hj
    have h2 : (Finset.univ.filter fun k : {k : Fin n // ¬k = i} => k.1 ∉ U).card =
        n - 1 - U.card := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset {k : Fin n // ¬k = i})) (fun k => k.1 ∈ U)
      rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_unique, h1] at hsum
      omega
    rw [h1, h2]
  simp only [hprod]
  have he := measurePreserving_funUnique ν {k : Fin n // k = i}
  have hd : (default : {k : Fin n // k = i}) = ⟨i, rfl⟩ := Subsingleton.elim _ _
  have hpre : A' = MeasurableEquiv.funUnique {k : Fin n // k = i} ℝ ⁻¹' A := by
    ext y
    simp only [A', mem_preimage, MeasurableEquiv.funUnique_apply, hd, mem_ofPred_eq]
  rw [hpre]
  convert he.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun t => ν (Ioi t) ^ U.card * ν (Iic t) ^ (n - 1 - U.card)) A using 2
  all_goals first
    | (congr!; done)
    | (funext y; simp only [MeasurableEquiv.funUnique_apply, hd])

/-- The law of the coordinate at a given rank. For independent coordinates with one law `ν`: the
probability that `x i ∈ A` and exactly `r` coordinates are above `x i` is
`C(n-1, r) ∫_A ν(t < ·)^r ν(· ≤ t)^(n-1-r) dν(t)`: for the median of an odd `n = 2m + 1`,
`C(2m, m) ∫_A ν(t < ·)^m ν(· ≤ t)^m dν(t)`. -/
theorem pi_rankAbove_eq_lintegral (ν : Measure ℝ) [SigmaFinite ν] (i : Fin n) (r : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin n => ν) {x | x i ∈ A ∧ rankAbove x i = r} =
      (n - 1).choose r * ∫⁻ t in A, ν (Ioi t) ^ r * ν (Iic t) ^ (n - 1 - r) ∂ν := by
  classical
  set S := Finset.powersetCard r (Finset.univ.erase i)
  have e : {x : Fin n → ℝ | x i ∈ A ∧ rankAbove x i = r} =
      ⋃ U ∈ S, {x : Fin n → ℝ | x i ∈ A ∧ ∀ j, j ≠ i → (x i < x j ↔ j ∈ U)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, S, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hA, hr⟩
      refine ⟨Finset.univ.filter fun j => x i < x j, ⟨fun j hj => ?_, hr⟩, hA, fun j hj => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_erase.2 ⟨fun h => by rw [h] at hj; exact lt_irrefl _ hj,
          Finset.mem_univ _⟩
      · simp
    · rintro ⟨U, ⟨hU, hUr⟩, hA, hx⟩
      refine ⟨hA, ?_⟩
      have : (Finset.univ.filter fun j => x i < x j) = U := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, false_iff]
          intro h
          exact (Finset.mem_erase.1 (hU h)).1 rfl
        · simp [hx j hj]
      unfold rankAbove
      rw [this, hUr]
  have hm : ∀ U : Finset (Fin n), MeasurableSet
      {x : Fin n → ℝ | x i ∈ A ∧ ∀ j, j ≠ i → (x i < x j ↔ j ∈ U)} := by
    intro U
    have e2 : {x : Fin n → ℝ | x i ∈ A ∧ ∀ j, j ≠ i → (x i < x j ↔ j ∈ U)} =
        {x : Fin n → ℝ | x i ∈ A} ∩
          ⋂ j, {x : Fin n → ℝ | j ≠ i → (x i < x j ↔ j ∈ U)} := by
      ext x
      simp
    rw [e2]
    refine ((measurable_pi_apply i) hA).inter (MeasurableSet.iInter fun j => ?_)
    by_cases hj : j = i
    · simp [hj]
    · by_cases hU : j ∈ U
      · simp only [hj, hU, ne_eq, not_false_eq_true, iff_true, true_implies]
        exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
      · simp only [hj, hU, ne_eq, not_false_eq_true, iff_false, not_lt, true_implies]
        exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  have hd : (S : Set (Finset (Fin n))).PairwiseDisjoint
      fun U => {x : Fin n → ℝ | x i ∈ A ∧ ∀ j, j ≠ i → (x i < x j ↔ j ∈ U)} := by
    intro U hU U' hU' hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    have hU1 := (Finset.mem_powersetCard.1 hU).1
    have hU2 := (Finset.mem_powersetCard.1 hU').1
    ext j
    by_cases hj : j = i
    · subst hj
      constructor
      · intro h; exact absurd rfl (Finset.mem_erase.1 (hU1 h)).1
      · intro h; exact absurd rfl (Finset.mem_erase.1 (hU2 h)).1
    · rw [← hx.2 j hj, ← hx'.2 j hj]
  rw [e, measure_biUnion_finset hd fun U _ => hm U]
  have hterm : ∀ U ∈ S, Measure.pi (fun _ : Fin n => ν)
      {x : Fin n → ℝ | x i ∈ A ∧ ∀ j, j ≠ i → (x i < x j ↔ j ∈ U)} =
      ∫⁻ t in A, ν (Ioi t) ^ r * ν (Iic t) ^ (n - 1 - r) ∂ν := by
    intro U hU
    have hiU : i ∉ U := fun h => (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hU).1 h)).1 rfl
    rw [pi_above_eq_lintegral ν i U hiU hA, (Finset.mem_powersetCard.1 hU).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  simp [S, Finset.card_powersetCard, Finset.card_erase_of_mem]

end Ranks

end MechLib
