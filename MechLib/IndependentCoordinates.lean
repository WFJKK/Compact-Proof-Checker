import MechLib.Events
import MechLib.GaussianLinear
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Independent coordinates: conditioning on some, ties, signs, the maximum

Independent coordinates with one law `ν` (the product measure `Measure.pi fun _ => ν`).

* Conditioning on some coordinates: the probability of an event that asks something of the
  coordinates where `p` holds, and puts each other coordinate in a set that may depend on them, is
  the integral over the first of the product of the others' probabilities (`pi_setOf_split`).
* Ties: with a law without atoms, two coordinates are equal with probability zero
  (`pi_tie_null`).
* Signs: when `ν` puts `1/2` on each side of `0`, a given set of coordinates is exactly the
  positive ones with probability `2⁻ⁿ` (`pi_setOf_pos_iff_mem`), and exactly `k` are positive with
  probability `C(n, k) / 2ⁿ` (`pi_setOf_card_pos_eq`).
* The maximum, two ways: `(m + 1) ∫_{t ≤ b} ν(Iio t)ᵐ dν(t) = ν(Iic b)^(m+1)` for a law without
  atoms (`mul_lintegral_Iic_measure_Iio_pow`): the probability that the first of `m + 1` copies is
  the largest and at most `b`, times `m + 1`.
* For the standard normal law: `1/2` on each side of `0` (`gaussianReal_Iic_zero`,
  `gaussianReal_Ioi_zero`), `Φ` as the law of `Iio t` and `Iic t` (`gaussianReal_Iio`,
  `gaussianReal_Iic`); the number of positive coordinates (`stdGaussianPi_card_pos_eq`); at most one
  positive with probability `(n + 1) / 2ⁿ` (`stdGaussianPi_card_pos_le_one`), so the second largest
  of ten is positive with probability `1 - 11/1024`; and `∫_{-∞}^b φ Φᵐ = Φ(b)^(m+1) / (m + 1)`
  (`mul_lintegral_Iic_normalCdf_pow`).

What a proof about a network on independent normal inputs needs to turn a description of a set of
inputs (where the largest values sit, signs, bounds on a few coordinates) into its probability
without a grid of cells.
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section Split

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν]

theorem pi_setOf_split (p : ι → Prop) [DecidablePred p] {A : Set ({i // p i} → α)}
    {C : {i // ¬p i} → ({i // p i} → α) → Set α} (hA : MeasurableSet A)
    (hT : MeasurableSet
      {z : ({i // p i} → α) × ({i // ¬p i} → α) | z.1 ∈ A ∧ ∀ j, z.2 j ∈ C j z.1}) :
    Measure.pi (fun _ : ι => ν)
        {x | (fun i : {i // p i} => x i) ∈ A ∧ ∀ j : {i // ¬p i}, x j ∈ C j (fun i => x i)} =
      ∫⁻ y in A, ∏ j, ν (C j y) ∂(Measure.pi fun _ : {i // p i} => ν) := by
  classical
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ν) p
  set T := {z : ({i // p i} → α) × ({i // ¬p i} → α) | z.1 ∈ A ∧ ∀ j, z.2 j ∈ C j z.1}
  have hpre : {x : ι → α | (fun i : {i // p i} => x i) ∈ A ∧
      ∀ j : {i // ¬p i}, x j ∈ C j (fun i => x i)} =
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p ⁻¹' T := by
    ext x
    rfl
  rw [hpre, he.measure_preimage hT.nullMeasurableSet, Measure.prod_apply hT,
    ← lintegral_indicator hA]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy]
    have hsec : Prod.mk y ⁻¹' T = univ.pi fun j => C j y := by
      ext z
      simp [T, hy]
    rw [hsec, Measure.pi_pi]
  · rw [indicator_of_notMem hy]
    have hsec : Prod.mk y ⁻¹' T = ∅ := by
      ext z
      simp [T, hy]
    rw [hsec, measure_empty]

end Split

section Real

variable {ι : Type*} [Fintype ι] (ν : Measure ℝ) [SigmaFinite ν]

theorem pi_tie_null [NullSingletonClass ν] {i j : ι} (hij : i ≠ j) :
    Measure.pi (fun _ : ι => ν) {x : ι → ℝ | x i = x j} = 0 := by
  classical
  set C : {k // ¬k = j} → ({k // k = j} → ℝ) → Set ℝ :=
    fun k y => if k.1 = i then {y ⟨j, rfl⟩} else univ with hC
  have hset : {x : ι → ℝ | x i = x j} = {x | (fun k : {k // k = j} => x k) ∈ (univ : Set _) ∧
      ∀ k : {k // ¬k = j}, x k ∈ C k (fun k => x k)} := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, true_and, hC]
    constructor
    · intro h k
      split_ifs with hk
      · rw [hk]
        exact h
      · exact mem_univ _
    · intro h
      have := h ⟨i, hij⟩
      simpa using this
  have hT : MeasurableSet {z : ({k // k = j} → ℝ) × ({k // ¬k = j} → ℝ) |
      z.1 ∈ (univ : Set _) ∧ ∀ k, z.2 k ∈ C k z.1} := by
    have e : {z : ({k // k = j} → ℝ) × ({k // ¬k = j} → ℝ) |
        z.1 ∈ (univ : Set _) ∧ ∀ k, z.2 k ∈ C k z.1} =
        {z | z.2 ⟨i, hij⟩ = z.1 ⟨j, rfl⟩} := by
      ext z
      simp only [mem_ofPred_eq, mem_univ, true_and, hC]
      constructor
      · intro h
        simpa using h ⟨i, hij⟩
      · intro h k
        split_ifs with hk
        · have : k = ⟨i, hij⟩ := Subtype.ext hk
          subst this
          simpa using h
        · exact mem_univ _
    rw [e]
    exact measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd)
      ((measurable_pi_apply _).comp measurable_fst)
  rw [hset, pi_setOf_split ν _ MeasurableSet.univ hT]
  refine (lintegral_congr fun y => ?_).trans (lintegral_zero)
  refine Finset.prod_eq_zero (i := ⟨i, hij⟩) (Finset.mem_univ _) ?_
  simp [hC]

theorem pi_setOf_pos_iff_mem (T : Finset ι) (h0 : ν (Ioi 0) = 2⁻¹) (h1 : ν (Iic 0) = 2⁻¹) :
    Measure.pi (fun _ : ι => ν) {x : ι → ℝ | ∀ i, 0 < x i ↔ i ∈ T} = 2⁻¹ ^ Fintype.card ι := by
  classical
  have e : {x : ι → ℝ | ∀ i, 0 < x i ↔ i ∈ T} =
      univ.pi fun i => if i ∈ T then Ioi 0 else Iic 0 := by
    ext x
    simp only [mem_ofPred_eq, mem_univ_pi]
    refine forall_congr' fun i => ?_
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [e, Measure.pi_pi]
  have : ∀ i, ν (if i ∈ T then Ioi 0 else Iic 0) = 2⁻¹ := by
    intro i
    split_ifs
    · exact h0
    · exact h1
  simp only [this, Finset.prod_const, Finset.card_univ]

theorem pi_setOf_card_pos_eq (k : ℕ) (h0 : ν (Ioi 0) = 2⁻¹) (h1 : ν (Iic 0) = 2⁻¹) :
    Measure.pi (fun _ : ι => ν) {x : ι → ℝ | (Finset.univ.filter fun i => 0 < x i).card = k} =
      (Fintype.card ι).choose k * 2⁻¹ ^ Fintype.card ι := by
  classical
  have e : {x : ι → ℝ | (Finset.univ.filter fun i => 0 < x i).card = k} =
      ⋃ T ∈ Finset.powersetCard k (Finset.univ : Finset ι), {x : ι → ℝ | ∀ i, 0 < x i ↔ i ∈ T} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      exists_prop]
    constructor
    · intro h
      exact ⟨_, h, fun i => by simp⟩
    · rintro ⟨T, hT, hx⟩
      have : (Finset.univ.filter fun i => 0 < x i) = T := by
        ext i
        simp [hx i]
      rw [this, hT]
  have hm : ∀ T : Finset ι, MeasurableSet {x : ι → ℝ | ∀ i, 0 < x i ↔ i ∈ T} := by
    intro T
    have e2 : {x : ι → ℝ | ∀ i, 0 < x i ↔ i ∈ T} =
        univ.pi fun i => if i ∈ T then Ioi 0 else Iic 0 := by
      ext x
      simp only [mem_ofPred_eq, mem_univ_pi]
      refine forall_congr' fun i => ?_
      split_ifs with h
      · simp [h]
      · simp [h]
    rw [e2]
    exact MeasurableSet.univ_pi fun i => by split_ifs <;> simp
  have hd : ((Finset.powersetCard k (Finset.univ : Finset ι)) : Set (Finset ι)).PairwiseDisjoint
      fun T => {x : ι → ℝ | ∀ i, 0 < x i ↔ i ∈ T} := by
    intro T _ T' _ hTT'
    refine Set.disjoint_left.2 fun x hx hx' => hTT' ?_
    ext i
    rw [← hx i, ← hx' i]
  rw [e, measure_biUnion_finset hd fun T _ => hm T,
    Finset.sum_congr rfl fun T _ => pi_setOf_pos_iff_mem ν T h0 h1, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

end Real

section Maximum

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]

/-- `i` holds a value at most `b`, and every other coordinate is below it. -/
private def TopAtMost {m : ℕ} (b : ℝ) (i : Fin m) : Set (Fin m → ℝ) :=
  {x | x i ∈ Iic b ∧ ∀ j, j ≠ i → x j < x i}

private theorem measurableSet_topAtMost {m : ℕ} (b : ℝ) (i : Fin m) :
    MeasurableSet (TopAtMost b i) := by
  have e : TopAtMost b i = {x : Fin m → ℝ | x i ∈ Iic b} ∩
      ⋂ j, {x : Fin m → ℝ | j ≠ i → x j < x i} := by
    ext x
    simp [TopAtMost]
  rw [e]
  refine (measurable_pi_apply i measurableSet_Iic).inter (MeasurableSet.iInter fun j => ?_)
  by_cases h : j ≠ i
  · simp only [h, ne_eq, not_false_eq_true, true_implies]
    exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  · simp [h]

/-- The law of the maximum of `m + 1` independent copies of an atomless law `ν`, two ways: the
probability that all are at most `b` is `ν (Iic b) ^ (m + 1)`, and it is `m + 1` times the
probability that the first is the largest and at most `b`. So
`(m + 1) ∫_{t ≤ b} ν(t < ·)ᵐ dν = ν(· ≤ b)^(m+1)`; for the standard normal law,
`∫_{-∞}^b φ Φᵐ = Φ(b)^(m+1) / (m + 1)`. -/
theorem mul_lintegral_Iic_measure_Iio_pow (m : ℕ) (b : ℝ) :
    ((m + 1 : ℕ) : ℝ≥0∞) * ∫⁻ t in Iic b, ν (Iio t) ^ m ∂ν = ν (Iic b) ^ (m + 1) := by
  classical
  set μ := Measure.pi fun _ : Fin (m + 1) => ν
  -- the first coordinate is the largest and at most `b`
  have h0 : μ (TopAtMost b 0) = ∫⁻ t in Iic b, ν (Iio t) ^ m ∂ν := by
    have : Unique {k : Fin (m + 1) // k = 0} := ⟨⟨⟨0, rfl⟩⟩, fun y => Subtype.ext y.2⟩
    set A : Set ({k : Fin (m + 1) // k = 0} → ℝ) := {y | y ⟨0, rfl⟩ ∈ Iic b}
    set C : {k : Fin (m + 1) // ¬k = 0} → ({k : Fin (m + 1) // k = 0} → ℝ) → Set ℝ :=
      fun _ y => Iio (y ⟨0, rfl⟩)
    have hset : TopAtMost b (0 : Fin (m + 1)) = {x | (fun k : {k // k = 0} => x k) ∈ A ∧
        ∀ k : {k : Fin (m + 1) // ¬k = 0}, x k ∈ C k (fun k => x k)} := by
      ext x
      simp only [TopAtMost, A, C, mem_ofPred_eq, mem_Iio, Subtype.forall]
    have hA : MeasurableSet A := (measurable_pi_apply _) measurableSet_Iic
    have hT : MeasurableSet {z : ({k : Fin (m + 1) // k = 0} → ℝ) ×
        ({k : Fin (m + 1) // ¬k = 0} → ℝ) | z.1 ∈ A ∧ ∀ k, z.2 k ∈ C k z.1} := by
      have e : {z : ({k : Fin (m + 1) // k = 0} → ℝ) × ({k : Fin (m + 1) // ¬k = 0} → ℝ) |
          z.1 ∈ A ∧ ∀ k, z.2 k ∈ C k z.1} =
          {z | z.1 ⟨0, rfl⟩ ∈ Iic b} ∩ ⋂ k, {z | z.2 k < z.1 ⟨0, rfl⟩} := by
        ext z
        simp [A, C]
      rw [e]
      exact (((measurable_pi_apply _).comp measurable_fst) measurableSet_Iic).inter
        (MeasurableSet.iInter fun k => measurableSet_lt
          ((measurable_pi_apply _).comp measurable_snd)
          ((measurable_pi_apply _).comp measurable_fst))
    rw [hset, pi_setOf_split ν _ hA hT]
    have hcard : Fintype.card {k : Fin (m + 1) // ¬k = 0} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      simp
    simp only [C, Finset.prod_const, Finset.card_univ, hcard]
    have he := measurePreserving_funUnique ν {k : Fin (m + 1) // k = 0}
    have hd : (default : {k : Fin (m + 1) // k = 0}) = ⟨0, rfl⟩ := Subsingleton.elim _ _
    have hpre : A = MeasurableEquiv.funUnique {k : Fin (m + 1) // k = 0} ℝ ⁻¹' Iic b := by
      ext y
      simp only [A, mem_preimage, MeasurableEquiv.funUnique_apply, hd, mem_ofPred_eq]
    rw [hpre]
    convert he.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)
      (fun t => ν (Iio t) ^ m) (Iic b) using 3
    · congr!
    · rename_i y
      change ν (Iio (y ⟨0, rfl⟩)) ^ m = ν (Iio (y default)) ^ m
      rw [hd]
  -- every coordinate has the same chance
  have hsame : ∀ i : Fin (m + 1), μ (TopAtMost b i) = μ (TopAtMost b 0) := by
    intro i
    set σ := Equiv.swap (0 : Fin (m + 1)) i
    have hpre : TopAtMost b i = (fun x : Fin (m + 1) → ℝ => x ∘ σ) ⁻¹' TopAtMost b 0 := by
      ext x
      simp only [TopAtMost, mem_preimage, mem_ofPred_eq, Function.comp_apply]
      have h0 : σ 0 = i := Equiv.swap_apply_left _ _
      rw [h0]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun j hj => h2 _ ?_⟩
        intro h
        apply hj
        have := congrArg σ h
        simpa [σ, h0] using this
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun j hj => ?_⟩
        have := h2 (σ j) (by
          intro h
          apply hj
          have := congrArg σ h
          simpa [σ] using this)
        simpa [σ] using this
    have hm : Measurable (fun x : Fin (m + 1) → ℝ => x ∘ σ) :=
      measurable_pi_iff.2 fun j => measurable_pi_apply (σ j)
    rw [hpre, ← Measure.map_apply hm (measurableSet_topAtMost b 0), map_comp_perm_pi σ]
  -- the pieces are disjoint and fill the box up to ties
  set box : Set (Fin (m + 1) → ℝ) := univ.pi fun _ => Iic b
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin (m + 1) => TopAtMost b i) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have a := hx.2 j (Ne.symm hij)
    have c := hx'.2 i hij
    linarith
  have hsub : (⋃ i, TopAtMost b i) ⊆ box := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    simp only [box, mem_univ_pi, mem_Iic]
    intro j
    by_cases hj : j = i
    · rw [hj]; exact hi.1
    · exact (hi.2 j hj).le.trans hi.1
  have hties : μ (box \ ⋃ i, TopAtMost b i) = 0 := by
    have hs : box \ ⋃ i, TopAtMost b i ⊆
        ⋃ a : Fin (m + 1), ⋃ c : Fin (m + 1), ⋃ (_ : a ≠ c), {x : Fin (m + 1) → ℝ | x a = x c} := by
      intro x hx
      obtain ⟨hxb, hxn⟩ := hx
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ x ⟨0, Finset.mem_univ _⟩
      have hnot : x ∉ TopAtMost b i := fun h => hxn (mem_iUnion.2 ⟨i, h⟩)
      simp only [TopAtMost, mem_ofPred_eq, not_and, not_forall, not_lt] at hnot
      obtain ⟨j, hji, hle⟩ := hnot (by simpa [box] using hxb i)
      exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hji,
        le_antisymm (hi j (Finset.mem_univ _)) hle⟩⟩⟩
    exact measure_mono_null hs (measure_iUnion_null fun a => measure_iUnion_null fun c =>
      measure_iUnion_null fun h => pi_tie_null ν h)
  have hbox : μ box = ν (Iic b) ^ (m + 1) := by
    rw [Measure.pi_pi]
    simp
  have hU : μ (⋃ i, TopAtMost b i) = μ box := by
    refine le_antisymm (measure_mono hsub) ?_
    calc μ box ≤ μ (⋃ i, TopAtMost b i) + μ (box \ ⋃ i, TopAtMost b i) := by
          calc μ box ≤ μ ((⋃ i, TopAtMost b i) ∪ (box \ ⋃ i, TopAtMost b i)) :=
                measure_mono (by intro x hx; by_cases h : x ∈ ⋃ i, TopAtMost b i
                                 · exact Or.inl h
                                 · exact Or.inr ⟨hx, h⟩)
            _ ≤ _ := measure_union_le _ _
      _ = μ (⋃ i, TopAtMost b i) := by rw [hties, add_zero]
  rw [measure_iUnion hdisj (measurableSet_topAtMost b), tsum_fintype,
    Finset.sum_congr rfl fun i _ => hsame i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hbox, h0] at hU
  exact hU

end Maximum

section Gaussian

/-- The standard normal law puts `1/2` below `0`. -/
theorem gaussianReal_Iic_zero : gaussianReal 0 1 (Iic 0) = 2⁻¹ := by
  rw [← ofReal_measureReal, ← normalCdf_def, normalCdf_zero, one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

/-- The standard normal law puts `1/2` above `0`. -/
theorem gaussianReal_Ioi_zero : gaussianReal 0 1 (Ioi 0) = 2⁻¹ := by
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, gaussianReal_Iic_zero,
    ENNReal.one_sub_inv_two]

/-- The standard normal law of `Iio t` and of `Iic t` is `Φ(t)`. -/
theorem gaussianReal_Iio (t : ℝ) : gaussianReal 0 1 (Iio t) = ENNReal.ofReal (normalCdf t) := by
  have h := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [normalCdf_def, ofReal_measureReal, measure_congr (Iio_ae_eq_Iic' (measure_singleton t))]

theorem gaussianReal_Iic (t : ℝ) : gaussianReal 0 1 (Iic t) = ENNReal.ofReal (normalCdf t) := by
  rw [normalCdf_def, ofReal_measureReal]

variable {ι : Type*} [Fintype ι]

/-- Independent standard normal numbers: the number of positive ones is binomial, exactly `k` of
`n` with probability `C(n, k) / 2^n`. -/
theorem stdGaussianPi_card_pos_eq (k : ℕ) :
    Measure.pi (fun _ : ι => gaussianReal 0 1)
        {x : ι → ℝ | (Finset.univ.filter fun i => 0 < x i).card = k} =
      (Fintype.card ι).choose k * 2⁻¹ ^ Fintype.card ι :=
  pi_setOf_card_pos_eq _ k gaussianReal_Ioi_zero gaussianReal_Iic_zero

/-- Independent standard normal numbers: at most one is positive with probability
`(n + 1) / 2^n`. So the second largest is positive with probability `1 - (n + 1) / 2^n`
(`98.93%` for ten numbers). -/
theorem stdGaussianPi_card_pos_le_one :
    Measure.pi (fun _ : ι => gaussianReal 0 1)
        {x : ι → ℝ | (Finset.univ.filter fun i => 0 < x i).card ≤ 1} =
      (Fintype.card ι + 1) * 2⁻¹ ^ Fintype.card ι := by
  have e : {x : ι → ℝ | (Finset.univ.filter fun i => 0 < x i).card ≤ 1} =
      {x | (Finset.univ.filter fun i => 0 < x i).card = 0} ∪
        {x | (Finset.univ.filter fun i => 0 < x i).card = 1} := by
    ext x
    simp only [mem_ofPred_eq, mem_union]
    omega
  have hm : ∀ k, MeasurableSet {x : ι → ℝ | (Finset.univ.filter fun i => 0 < x i).card = k} := by
    intro k
    classical
    have e2 : {x : ι → ℝ | (Finset.univ.filter fun i => 0 < x i).card = k} =
        ⋃ T ∈ Finset.powersetCard k (Finset.univ : Finset ι),
          univ.pi fun i => if i ∈ T then Ioi (0 : ℝ) else Iic 0 := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        exists_prop, mem_univ_pi]
      constructor
      · intro h
        refine ⟨_, h, fun i => ?_⟩
        by_cases hi : 0 < x i <;> simp [hi, le_of_not_gt]
      · rintro ⟨T, hT, hx⟩
        have : (Finset.univ.filter fun i => 0 < x i) = T := by
          ext i
          have := hx i
          by_cases hi : i ∈ T <;> simp_all [not_lt]
        rw [this, hT]
    rw [e2]
    exact Finset.measurableSet_biUnion _ fun T _ =>
      MeasurableSet.univ_pi fun i => by split_ifs <;> simp
  have hd : Disjoint {x : ι → ℝ | (Finset.univ.filter fun i => 0 < x i).card = 0}
      {x | (Finset.univ.filter fun i => 0 < x i).card = 1} :=
    Set.disjoint_left.2 fun x h0 h1 => by simp only [mem_ofPred_eq] at h0 h1; omega
  rw [e, measure_union hd (hm 1), stdGaussianPi_card_pos_eq, stdGaussianPi_card_pos_eq]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
  ring

/-- The maximum of `m + 1` independent standard normal numbers: `∫_{-∞}^b Φᵐ dγ = Φ(b)^(m+1)/(m+1)`,
in the form `(m + 1) ∫_{t ≤ b} Φ(t)ᵐ dγ(t) = Φ(b)^(m+1)`. -/
theorem mul_lintegral_Iic_normalCdf_pow (m : ℕ) (b : ℝ) :
    ((m + 1 : ℕ) : ℝ≥0∞) * ∫⁻ t in Iic b, ENNReal.ofReal (normalCdf t) ^ m ∂gaussianReal 0 1 =
      ENNReal.ofReal (normalCdf b) ^ (m + 1) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h := mul_lintegral_Iic_measure_Iio_pow (gaussianReal 0 1) m b
  simp only [gaussianReal_Iio, gaussianReal_Iic] at h
  exact h

end Gaussian

end MechLib
