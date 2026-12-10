import MechLib.GaussianLinear

/-!
# The top two of exchangeable numbers

`IsTopTwo x i j`: position `i` holds the largest coordinate of `x` and `j` the second largest, both
strictly.

* Relabelling: `IsTopTwo (x ∘ τ) i j ↔ IsTopTwo x (τ i) (τ j)` (`isTopTwo_comp_perm`); the top
  two are unique (`IsTopTwo.unique`) and exist when the coordinates have no ties
  (`exists_isTopTwo`).
* Exchangeable coordinates without ties (a probability measure unchanged by permuting
  coordinates, ties of probability zero): every ordered pair `i ≠ j` is the top two with
  probability `1 / (n (n - 1))` (`measure_isTopTwo`). For independent standard normal numbers:
  `stdGaussianPi_isTopTwo`, with ties of probability zero (`stdGaussianPi_tie_null`).
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {n : ℕ}

/-- `i` holds the largest coordinate of `x` and `j` the second largest, both strictly. -/
def IsTopTwo (x : Fin n → ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ (∀ k, k ≠ i → x k < x i) ∧ (∀ k, k ≠ i → k ≠ j → x k < x j)

theorem isTopTwo_comp_perm {x : Fin n → ℝ} (τ : Equiv.Perm (Fin n)) {i j : Fin n} :
    IsTopTwo (x ∘ τ) i j ↔ IsTopTwo x (τ i) (τ j) := by
  unfold IsTopTwo
  simp only [Function.comp_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨hij, h1, h2⟩
    refine ⟨hij, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
    · have := h1 (τ.symm k) (by intro h; apply hk; rw [← h]; simp)
      simpa using this
    · have := h2 (τ.symm k) (by intro h; apply hk1; rw [← h]; simp)
        (by intro h; apply hk2; rw [← h]; simp)
      simpa using this
  · rintro ⟨hij, h1, h2⟩
    refine ⟨hij, fun k hk => h1 (τ k) (by simpa using hk),
      fun k hk1 hk2 => h2 (τ k) (by simpa using hk1) (by simpa using hk2)⟩

/-- Two different pairs of positions cannot both be the top two. -/
theorem IsTopTwo.unique {x : Fin n → ℝ} {i j k l : Fin n} (h : IsTopTwo x i j)
    (h' : IsTopTwo x k l) : i = k ∧ j = l := by
  obtain ⟨hij, h1, h2⟩ := h
  obtain ⟨hkl, h1', h2'⟩ := h'
  have hik : i = k := by
    by_contra hne
    have a := h1 k (Ne.symm hne)
    have b := h1' i hne
    linarith
  subst hik
  refine ⟨rfl, ?_⟩
  by_contra hne
  have a := h2 l (Ne.symm hkl) (Ne.symm hne)
  have b := h2' j (Ne.symm hij) hne
  linarith

/-- Coordinates without ties have a top two (when there are at least two). -/
theorem exists_isTopTwo {x : Fin n → ℝ} (hx : Function.Injective x) (hn : 2 ≤ n) :
    ∃ i j, IsTopTwo x i j := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ x hne
  have hne2 : (Finset.univ.erase i).Nonempty := by
    refine ⟨if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩, ?_⟩
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    split_ifs with h
    · rw [h]; intro h'; exact absurd (congrArg Fin.val h') (by simp)
    · exact Ne.symm h
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.univ.erase i) x hne2
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  refine ⟨i, j, hji.symm, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
  · exact lt_of_le_of_ne (hi k (Finset.mem_univ k)) (fun h => hk (hx h))
  · exact lt_of_le_of_ne (hjmax k (Finset.mem_erase.2 ⟨hk1, Finset.mem_univ k⟩))
      (fun h => hk2 (hx h))

/-- A permutation sending a given pair of different positions to another. -/
private theorem exists_perm_pair {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ τ : Equiv.Perm (Fin n), τ i = k ∧ τ j = l := by
  set τ1 := Equiv.swap i k
  set l' := τ1 j
  have hl'k : l' ≠ k := by
    intro h
    have h' : τ1 j = τ1 i := by
      change l' = τ1 i
      rw [h]
      simp [τ1]
    exact hij (τ1.injective h').symm
  refine ⟨τ1.trans (Equiv.swap l' l), ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    rw [show τ1 i = k by simp [τ1]]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hl'k) hkl
  · simp only [Equiv.trans_apply]
    exact Equiv.swap_apply_left l' l

/-- The top two positions of exchangeable coordinates without ties: if a probability measure on
`Fin n → ℝ` is unchanged by every permutation of the coordinates and a tie `x i = x j` (`i ≠ j`) has
probability zero, then every ordered pair `i ≠ j` holds the largest and the second largest
coordinate with probability `1 / (n (n - 1))`. -/
theorem measure_isTopTwo {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (hperm : ∀ σ : Equiv.Perm (Fin n), μ.map (fun x => x ∘ σ) = μ)
    (hties : ∀ i j : Fin n, i ≠ j → μ {x | x i = x j} = 0) {i j : Fin n} (hij : i ≠ j) :
    μ {x | IsTopTwo x i j} = ((n * (n - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hn : 2 ≤ n := by
    by_contra h
    push Not at h
    have hi := i.2
    have hj := j.2
    apply hij
    ext
    omega
  set E : Fin n × Fin n → Set (Fin n → ℝ) := fun p => {x | IsTopTwo x p.1 p.2} with hE
  have hmeas : ∀ p, MeasurableSet (E p) := by
    intro p
    have e : E p = (if p.1 ≠ p.2 then univ else ∅) ∩
        (⋂ k, {x : Fin n → ℝ | k ≠ p.1 → x k < x p.1}) ∩
        (⋂ k, {x : Fin n → ℝ | k ≠ p.1 → k ≠ p.2 → x k < x p.2}) := by
      ext x
      by_cases h : p.1 ≠ p.2 <;> simp [hE, IsTopTwo, h]
    rw [e]
    refine (MeasurableSet.inter ?_ ?_).inter ?_
    · split_ifs <;> simp
    · refine MeasurableSet.iInter fun k => ?_
      by_cases h : k ≠ p.1
      · simp only [h, ne_eq, not_false_eq_true, true_implies]
        exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
      · simp [h]
    · refine MeasurableSet.iInter fun k => ?_
      by_cases h1 : k ≠ p.1
      · by_cases h2 : k ≠ p.2
        · simp only [h1, h2, ne_eq, not_false_eq_true, true_implies]
          exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
        · simp [h2]
      · simp [h1]
  have hcomp : ∀ τ : Equiv.Perm (Fin n), Measurable (fun x : Fin n → ℝ => x ∘ τ) := fun τ =>
    measurable_pi_iff.2 fun i => measurable_pi_apply (τ i)
  -- all ordered pairs have the same probability
  have hsame : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag, μ (E p) = μ (E (i, j)) := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    obtain ⟨τ, hτi, hτj⟩ := exists_perm_pair hij hp.2.2
    have hpre : E p = (fun x : Fin n → ℝ => x ∘ τ) ⁻¹' E (i, j) := by
      ext x
      simp only [hE, mem_preimage, mem_ofPred_eq, isTopTwo_comp_perm, hτi, hτj]
    rw [hpre, ← Measure.map_apply (hcomp τ) (hmeas (i, j)), hperm τ]
  -- they are disjoint and cover every input without ties
  have hdisj :
      ((Finset.univ : Finset (Fin n)).offDiag : Set (Fin n × Fin n)).PairwiseDisjoint E := by
    intro p _ q _ hpq
    refine Set.disjoint_left.2 fun x hx hx' => hpq ?_
    obtain ⟨h1, h2⟩ := IsTopTwo.unique hx hx'
    exact Prod.ext h1 h2
  have hcover : {x : Fin n → ℝ | Function.Injective x} ⊆
      ⋃ p ∈ (Finset.univ : Finset (Fin n)).offDiag, E p := by
    intro x hx
    obtain ⟨a, b, hab⟩ := exists_isTopTwo hx hn
    exact mem_biUnion (x := (a, b))
      (Finset.mem_offDiag.2 ⟨Finset.mem_univ a, Finset.mem_univ b, hab.1⟩) hab
  have hnull : μ {x : Fin n → ℝ | Function.Injective x}ᶜ = 0 := by
    have hsub : {x : Fin n → ℝ | Function.Injective x}ᶜ ⊆
        ⋃ a : Fin n, ⋃ b : Fin n, ⋃ (_ : a ≠ b), {x : Fin n → ℝ | x a = x b} := by
      intro x hx
      simp only [mem_compl_iff, mem_ofPred_eq, Function.Injective, not_forall] at hx
      obtain ⟨a, b, hab, hne⟩ := hx
      exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨hne, hab⟩⟩⟩
    exact measure_mono_null hsub (measure_iUnion_null fun a => measure_iUnion_null fun b =>
      measure_iUnion_null fun h => hties a b h)
  have hunion : μ (⋃ p ∈ (Finset.univ : Finset (Fin n)).offDiag, E p) = 1 := by
    refine le_antisymm prob_le_one ?_
    set U := ⋃ p ∈ (Finset.univ : Finset (Fin n)).offDiag, E p
    calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ = μ (U ∪ Uᶜ) := by rw [union_compl_self]
      _ ≤ μ U + μ Uᶜ := measure_union_le _ _
      _ = μ U := by rw [measure_mono_null (compl_subset_compl.2 hcover) hnull, add_zero]
  rw [measure_biUnion_finset hdisj (fun p _ => hmeas p), Finset.sum_congr rfl hsame,
    Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hunion
  change μ (E (i, j)) = _
  have hcount : n * n - n = n * (n - 1) := by
    rw [Nat.mul_sub, mul_one]
  rw [hcount] at hunion
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hunion)


/-- Standard normal coordinates: a tie between two different coordinates has probability zero. -/
theorem stdGaussianPi_tie_null {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) {x | x i = x j} = 0 := by
  set w : Fin n → ℝ := Pi.single i 1 - Pi.single j 1 with hw
  have hsum : ∀ x : Fin n → ℝ, ∑ k, w k * x k = x i - x j := by
    intro x
    simp [hw, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have hw0 : w ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp [hw, hij] at this
  have e : {x : Fin n → ℝ | x i = x j} = {x : Fin n → ℝ | ∑ k, w k * x k = 0} := by
    ext x
    simp only [mem_ofPred_eq, hsum, sub_eq_zero]
  rw [e]
  exact stdGaussianPi_sum_mul_eq hw0 0

/-- The top two positions of independent standard normal numbers: every ordered pair `i ≠ j` holds
the largest and the second largest with probability `1 / (n (n - 1))`. -/
theorem stdGaussianPi_isTopTwo {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) {x | IsTopTwo x i j}
      = ((n * (n - 1) : ℕ) : ℝ≥0∞)⁻¹ :=
  measure_isTopTwo (fun τ => map_comp_perm_pi τ) (fun _ _ h => stdGaussianPi_tie_null h) hij

end MechLib
