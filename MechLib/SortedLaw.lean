import MechLib.SortedValues
import MechLib.ThresholdCounts

/-!
# The law of the sorted values

`sorted x k` is the `k`-th smallest coordinate of `x` (`MechLib.SortedValues`): the median of
`2m + 1` numbers is `sorted x m`, the second largest of `n` numbers is `sorted x (n - 2)`. It is at
most `t` exactly when at least `k + 1` coordinates are at most `t` (`sorted_le_iff_le_card`), so for
independent coordinates its law is a sum of binomial terms:

* `P(sorted x k ≤ t) = ∑_{j = k+1}^{n} C(n, j) ν(-∞, t]ʲ ν(t, ∞)ⁿ⁻ʲ` (`pi_sorted_le_eq`);
* for standard normal numbers, with `Φ`, as real numbers
  (`stdGaussianPi_real_sorted_le_eq`): `∑_{j = k+1}^{n} C(n, j) Φ(t)ʲ (1 - Φ(t))ⁿ⁻ʲ`.

So the median of `2m + 1` standard normal numbers is at most `t` with probability
`∑_{j = m+1}^{2m+1} C(2m+1, j) Φ(t)ʲ (1 - Φ(t))²ᵐ⁺¹⁻ʲ`.
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

variable {n : ℕ}

/-- The `k`-th smallest is at most `t` exactly when at least `k + 1` coordinates are. -/
theorem sorted_le_iff_le_card (x : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    sorted x k ≤ t ↔ k.val + 1 ≤ (univ.filter fun i => x i ≤ t).card := by
  constructor
  · intro h
    refine (le_card_le_sorted x k).trans (card_le_card fun i hi => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans h
  · exact sorted_le_of_le_card

/-- **The law of a sorted value.** For independent coordinates with law `ν`,
`P(sorted x k ≤ t) = ∑_{j = k+1}^{n} C(n, j) ν(-∞, t]ʲ ν(t, ∞)ⁿ⁻ʲ`. -/
theorem pi_sorted_le_eq (ν : Measure ℝ) [SigmaFinite ν] (k : Fin n) (t : ℝ) :
    Measure.pi (fun _ : Fin n => ν) {x | sorted x k ≤ t} =
      ∑ j ∈ Finset.Ioc k.val n, n.choose j * (ν (Iic t) ^ j * ν (Ioi t) ^ (n - j)) := by
  have hset : {x : Fin n → ℝ | sorted x k ≤ t} =
      ⋃ j ∈ Finset.Ioc k.val n, {x : Fin n → ℝ | (univ.filter fun i => x i ≤ t).card = j} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Ioc, exists_prop, sorted_le_iff_le_card]
    constructor
    · intro h
      refine ⟨_, ⟨h, ?_⟩, rfl⟩
      calc (univ.filter fun i => x i ≤ t).card ≤ (univ : Finset (Fin n)).card :=
            card_le_card (filter_subset _ _)
        _ = n := by simp
    · rintro ⟨j, ⟨hj, -⟩, rfl⟩
      exact hj
  have hdisj : ((Finset.Ioc k.val n : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun j => {x : Fin n → ℝ | (univ.filter fun i => x i ≤ t).card = j} := by
    intro j _ j' _ hjj'
    exact Set.disjoint_left.2 fun x hx hx' => hjj' ((hx : _ = j).symm.trans hx')
  have hP : MeasurableSet {a : ℝ | a ≤ t} := measurableSet_Iic
  rw [hset, measure_biUnion_finset hdisj fun j _ => measurableSet_card_filter_eq hP j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := pi_card_filter_eq (ι := Fin n) (ν := ν) (P := fun a : ℝ => a ≤ t) hP j
  have e : ({a : ℝ | a ≤ t}ᶜ) = Ioi t := by
    ext a
    simp
  rw [e, Fintype.card_fin] at h
  exact h

/-- **The law of a sorted value of standard normal numbers**, as a real number:
`P(sorted x k ≤ t) = ∑_{j = k+1}^{n} C(n, j) Φ(t)ʲ (1 - Φ(t))ⁿ⁻ʲ`. -/
theorem stdGaussianPi_real_sorted_le_eq (k : Fin n) (t : ℝ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real {x | sorted x k ≤ t} =
      ∑ j ∈ Finset.Ioc k.val n, n.choose j * (normalCdf t ^ j * (1 - normalCdf t) ^ (n - j)) := by
  rw [measureReal_def, pi_sorted_le_eq, gaussianReal_Iic, gaussianReal_Ioi,
    ENNReal.toReal_sum fun j _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : 0 ≤ 1 - normalCdf t := sub_nonneg.2 (normalCdf_le_one t)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (normalCdf_nonneg t), ENNReal.toReal_ofReal h1, ENNReal.toReal_natCast]

end MechLib
