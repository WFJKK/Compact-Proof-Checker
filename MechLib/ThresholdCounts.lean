import MechLib.IndependentCoordinates
import MechLib.Gaussian

/-!
# How many coordinates satisfy a condition: the binomial law

For independent coordinates, each with the probability law `ν`, the number of coordinates that
satisfy a measurable condition `P` is binomial: with `p = ν{P}`,
`P(#{i | P (x i)} = k) = C(n, k) pᵏ (1 - p)ⁿ⁻ᵏ` (`pi_card_filter_eq`), from the probability of each
pattern of which coordinates satisfy it (`pi_forall_iff_mem_eq`); at most `k` of them: a sum
(`pi_card_filter_le_eq`).

For a threshold `t`: how many numbers lie above `t` (`pi_card_filter_lt_eq`), and for standard
normal numbers with `Φ` (`stdGaussianPi_card_filter_lt_eq`).
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {ν : Measure α}

omit [Fintype ι] [MeasurableSpace α] in
/-- The inputs on which exactly the coordinates in `T` satisfy `P`, as a box. -/
theorem setOf_forall_iff_mem_eq_pi [DecidableEq ι] (P : α → Prop) (T : Finset ι) :
    {x : ι → α | ∀ i, P (x i) ↔ i ∈ T} =
      Set.pi univ (fun i => if i ∈ T then {a | P a} else {a | P a}ᶜ) := by
  ext x
  simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ T <;> simp [hi]

omit [Fintype ι] in
theorem measurableSet_forall_iff_mem [Countable ι] {P : α → Prop} (hP : MeasurableSet {a | P a})
    (T : Finset ι) : MeasurableSet {x : ι → α | ∀ i, P (x i) ↔ i ∈ T} := by
  classical
  rw [setOf_forall_iff_mem_eq_pi]
  refine MeasurableSet.univ_pi fun i => ?_
  split_ifs
  · exact hP
  · exact hP.compl

/-- The probability that exactly the coordinates in `T` satisfy `P`:
`ν{P}^|T| ν{¬P}^(n - |T|)`. -/
theorem pi_forall_iff_mem_eq [SigmaFinite ν] (P : α → Prop) (T : Finset ι) :
    Measure.pi (fun _ : ι => ν) {x : ι → α | ∀ i, P (x i) ↔ i ∈ T} =
      ν {a | P a} ^ T.card * ν {a | P a}ᶜ ^ (Fintype.card ι - T.card) := by
  classical
  rw [setOf_forall_iff_mem_eq_pi, Measure.pi_pi]
  simp_rw [apply_ite ν]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (univ.filter fun i => i ∈ T) = T := by
    ext i
    simp
  have h2 : (univ.filter fun i => i ∉ T) = Tᶜ := by
    ext i
    simp
  rw [h1, h2, Finset.card_compl]

omit [MeasurableSpace α] in
/-- The inputs on which exactly `k` coordinates satisfy `P`: those on which exactly the coordinates
of some `T` of size `k` do. -/
theorem setOf_card_filter_eq_biUnion (P : α → Prop) [DecidablePred P] (k : ℕ) :
    {x : ι → α | (univ.filter fun i => P (x i)).card = k} =
      ⋃ T ∈ powersetCard k (univ : Finset ι), {x : ι → α | ∀ i, P (x i) ↔ i ∈ T} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_powersetCard, exists_prop]
  constructor
  · intro hk
    exact ⟨univ.filter fun i => P (x i), ⟨subset_univ _, hk⟩, fun i => by simp⟩
  · rintro ⟨T, ⟨-, hT⟩, hx⟩
    rw [← hT]
    congr 1
    ext i
    simp [hx i]

theorem measurableSet_card_filter_eq {P : α → Prop} [DecidablePred P]
    (hP : MeasurableSet {a | P a}) (k : ℕ) :
    MeasurableSet {x : ι → α | (univ.filter fun i => P (x i)).card = k} := by
  classical
  rw [setOf_card_filter_eq_biUnion]
  exact Finset.measurableSet_biUnion _ fun T _ => measurableSet_forall_iff_mem hP T

/-- **The binomial law.** The number of independent coordinates that satisfy `P` is `k` with
probability `C(n, k) ν{P}ᵏ ν{¬P}ⁿ⁻ᵏ`. -/
theorem pi_card_filter_eq [SigmaFinite ν] {P : α → Prop} [DecidablePred P]
    (hP : MeasurableSet {a | P a}) (k : ℕ) :
    Measure.pi (fun _ : ι => ν) {x : ι → α | (univ.filter fun i => P (x i)).card = k} =
      (Fintype.card ι).choose k * (ν {a | P a} ^ k * ν {a | P a}ᶜ ^ (Fintype.card ι - k)) := by
  classical
  have hdisj : ((powersetCard k (univ : Finset ι) : Set (Finset ι))).PairwiseDisjoint
      fun T => {x : ι → α | ∀ i, P (x i) ↔ i ∈ T} := by
    intro T _ T' _ hTT'
    refine Set.disjoint_left.2 fun x hx hx' => hTT' ?_
    ext i
    rw [← (hx : ∀ i, P (x i) ↔ i ∈ T) i, (hx' : ∀ i, P (x i) ↔ i ∈ T') i]
  rw [setOf_card_filter_eq_biUnion,
    measure_biUnion_finset hdisj fun T _ => measurableSet_forall_iff_mem hP T]
  rw [Finset.sum_congr rfl fun T hT => by rw [pi_forall_iff_mem_eq, (mem_powersetCard.1 hT).2]]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

/-- At most `k` coordinates satisfy `P`: the sum of the binomial terms up to `k`. -/
theorem pi_card_filter_le_eq [SigmaFinite ν] {P : α → Prop} [DecidablePred P]
    (hP : MeasurableSet {a | P a}) (k : ℕ) :
    Measure.pi (fun _ : ι => ν) {x : ι → α | (univ.filter fun i => P (x i)).card ≤ k} =
      ∑ j ∈ range (k + 1),
        (Fintype.card ι).choose j * (ν {a | P a} ^ j * ν {a | P a}ᶜ ^ (Fintype.card ι - j)) := by
  classical
  have hset : {x : ι → α | (univ.filter fun i => P (x i)).card ≤ k} =
      ⋃ j ∈ range (k + 1), {x : ι → α | (univ.filter fun i => P (x i)).card = j} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro h
      exact ⟨_, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact Nat.le_of_lt_succ hj
  have hdisj : ((range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun j => {x : ι → α | (univ.filter fun i => P (x i)).card = j} := by
    intro j _ j' _ hjj'
    exact Set.disjoint_left.2 fun x hx hx' => hjj' ((hx : _ = j).symm.trans hx')
  rw [hset, measure_biUnion_finset hdisj fun j _ => measurableSet_card_filter_eq hP j]
  exact Finset.sum_congr rfl fun j _ => pi_card_filter_eq hP j

/-- How many of `n` independent numbers lie above `t`: `C(n, k) ν(t, ∞)ᵏ ν(-∞, t]ⁿ⁻ᵏ`. -/
theorem pi_card_filter_lt_eq (ν : Measure ℝ) [SigmaFinite ν] (t : ℝ) (k : ℕ) :
    Measure.pi (fun _ : ι => ν) {x : ι → ℝ | (univ.filter fun i => t < x i).card = k} =
      (Fintype.card ι).choose k * (ν (Ioi t) ^ k * ν (Iic t) ^ (Fintype.card ι - k)) := by
  have h := pi_card_filter_eq (ι := ι) (ν := ν) (P := fun a : ℝ => t < a) measurableSet_Ioi k
  have e : ({a : ℝ | t < a}ᶜ) = Iic t := by
    ext a
    simp
  rw [e] at h
  exact h

theorem gaussianReal_Ioi (t : ℝ) : gaussianReal 0 1 (Ioi t) = ENNReal.ofReal (1 - normalCdf t) := by
  have h := prob_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iic (a := t))
  rw [compl_Iic, gaussianReal_Iic] at h
  rw [h, ENNReal.ofReal_sub _ (normalCdf_nonneg t), ENNReal.ofReal_one]

/-- How many of `n` standard normal numbers lie above `t`: `C(n, k) (1 - Φ(t))ᵏ Φ(t)ⁿ⁻ᵏ`. -/
theorem stdGaussianPi_card_filter_lt_eq (t : ℝ) (k : ℕ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1)
        {x : ι → ℝ | (univ.filter fun i => t < x i).card = k} =
      (Fintype.card ι).choose k * (ENNReal.ofReal (1 - normalCdf t) ^ k *
        ENNReal.ofReal (normalCdf t) ^ (Fintype.card ι - k)) := by
  rw [pi_card_filter_lt_eq, gaussianReal_Ioi, gaussianReal_Iic]

end MechLib
