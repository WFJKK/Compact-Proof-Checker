import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Integrals bracketed bin by bin

For a measure `ν` on `ℝ` and cut points `q 0 ≤ q 1 ≤ … ≤ q K`:

* A nonnegative function between two constants on a set has its integral there between the
  constants times the set's mass (`mul_le_setLIntegral_of_le`, `setLIntegral_le_mul_of_le`).
* The integral over `(q 0, q K]` is the sum of the integrals over the bins `(q j, q (j+1)]`
  (`setLIntegral_Ioc_eq_sum`).
* A function monotone on `[q 0, q K]` has its integral over `(q 0, q K]` between
  `∑ g (q j) ν(bin j)` and `∑ g (q (j+1)) ν(bin j)` (`sum_le_setLIntegral_Ioc_of_monotoneOn`,
  `setLIntegral_Ioc_le_sum_of_monotoneOn`); for an antitone function the ends swap
  (`sum_le_setLIntegral_Ioc_of_antitoneOn`, `setLIntegral_Ioc_le_sum_of_antitoneOn`).

With the bins of the standard normal law, each of mass `1/K`, an integral against the normal law
becomes a sum of `K` terms, each a value of the integrand at a cut point: for instance the
probability that given coordinates hold the top values with gaps between them, after the other
coordinates are integrated out in closed form.
-/

namespace MechLib

open MeasureTheory Set Finset
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- A function at least `c` on `s` has its integral over `s` at least `c` times the mass of `s`. -/
theorem mul_le_setLIntegral_of_le {s : Set α} {g : α → ℝ≥0∞} {c : ℝ≥0∞} (hs : MeasurableSet s)
    (h : ∀ x ∈ s, c ≤ g x) : c * ν s ≤ ∫⁻ x in s, g x ∂ν := by
  rw [← setLIntegral_const]
  exact setLIntegral_mono' hs h

/-- A function at most `c` on `s` has its integral over `s` at most `c` times the mass of `s`. -/
theorem setLIntegral_le_mul_of_le {s : Set α} {g : α → ℝ≥0∞} {c : ℝ≥0∞} (hs : MeasurableSet s)
    (h : ∀ x ∈ s, g x ≤ c) : ∫⁻ x in s, g x ∂ν ≤ c * ν s := by
  rw [← setLIntegral_const]
  exact setLIntegral_mono' hs h

variable {μ : Measure ℝ} {q : ℕ → ℝ}

/-- The integral over `(q 0, q K]` is the sum of the integrals over the bins `(q j, q (j+1)]`. -/
theorem setLIntegral_Ioc_eq_sum (hq : Monotone q) (g : ℝ → ℝ≥0∞) (K : ℕ) :
    ∫⁻ x in Ioc (q 0) (q K), g x ∂μ = ∑ j ∈ range K, ∫⁻ x in Ioc (q j) (q (j + 1)), g x ∂μ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ← ih, ← Ioc_union_Ioc_eq_Ioc (hq (Nat.zero_le K)) (hq (Nat.le_succ K)),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- A function monotone on `[q 0, q K]`: its integral over `(q 0, q K]` is at least the sum over
the bins of its value at the left end times the bin's mass. -/
theorem sum_le_setLIntegral_Ioc_of_monotoneOn (hq : Monotone q) {g : ℝ → ℝ≥0∞} {K : ℕ}
    (hg : MonotoneOn g (Icc (q 0) (q K))) :
    ∑ j ∈ range K, g (q j) * μ (Ioc (q j) (q (j + 1))) ≤ ∫⁻ x in Ioc (q 0) (q K), g x ∂μ := by
  rw [setLIntegral_Ioc_eq_sum hq g K]
  refine sum_le_sum fun j hj => mul_le_setLIntegral_of_le measurableSet_Ioc fun x hx => ?_
  have hjK : j + 1 ≤ K := Finset.mem_range.1 hj
  refine hg ⟨hq (Nat.zero_le j), hq (by omega)⟩ ⟨(hq (Nat.zero_le j)).trans hx.1.le,
    hx.2.trans (hq hjK)⟩ hx.1.le

/-- A function monotone on `[q 0, q K]`: its integral over `(q 0, q K]` is at most the sum over
the bins of its value at the right end times the bin's mass. -/
theorem setLIntegral_Ioc_le_sum_of_monotoneOn (hq : Monotone q) {g : ℝ → ℝ≥0∞} {K : ℕ}
    (hg : MonotoneOn g (Icc (q 0) (q K))) :
    ∫⁻ x in Ioc (q 0) (q K), g x ∂μ ≤ ∑ j ∈ range K, g (q (j + 1)) * μ (Ioc (q j) (q (j + 1))) := by
  rw [setLIntegral_Ioc_eq_sum hq g K]
  refine sum_le_sum fun j hj => setLIntegral_le_mul_of_le measurableSet_Ioc fun x hx => ?_
  have hjK : j + 1 ≤ K := Finset.mem_range.1 hj
  refine hg ⟨(hq (Nat.zero_le j)).trans hx.1.le, hx.2.trans (hq hjK)⟩
    ⟨hq (Nat.zero_le (j + 1)), hq hjK⟩ hx.2

/-- A function antitone on `[q 0, q K]`: its integral over `(q 0, q K]` is at least the sum over
the bins of its value at the right end times the bin's mass. -/
theorem sum_le_setLIntegral_Ioc_of_antitoneOn (hq : Monotone q) {g : ℝ → ℝ≥0∞} {K : ℕ}
    (hg : AntitoneOn g (Icc (q 0) (q K))) :
    ∑ j ∈ range K, g (q (j + 1)) * μ (Ioc (q j) (q (j + 1))) ≤ ∫⁻ x in Ioc (q 0) (q K), g x ∂μ := by
  rw [setLIntegral_Ioc_eq_sum hq g K]
  refine sum_le_sum fun j hj => mul_le_setLIntegral_of_le measurableSet_Ioc fun x hx => ?_
  have hjK : j + 1 ≤ K := Finset.mem_range.1 hj
  refine hg ⟨(hq (Nat.zero_le j)).trans hx.1.le, hx.2.trans (hq hjK)⟩
    ⟨hq (Nat.zero_le (j + 1)), hq hjK⟩ hx.2

/-- A function antitone on `[q 0, q K]`: its integral over `(q 0, q K]` is at most the sum over
the bins of its value at the left end times the bin's mass. -/
theorem setLIntegral_Ioc_le_sum_of_antitoneOn (hq : Monotone q) {g : ℝ → ℝ≥0∞} {K : ℕ}
    (hg : AntitoneOn g (Icc (q 0) (q K))) :
    ∫⁻ x in Ioc (q 0) (q K), g x ∂μ ≤ ∑ j ∈ range K, g (q j) * μ (Ioc (q j) (q (j + 1))) := by
  rw [setLIntegral_Ioc_eq_sum hq g K]
  refine sum_le_sum fun j hj => setLIntegral_le_mul_of_le measurableSet_Ioc fun x hx => ?_
  have hjK : j + 1 ≤ K := Finset.mem_range.1 hj
  refine hg ⟨hq (Nat.zero_le j), hq (by omega)⟩ ⟨(hq (Nat.zero_le j)).trans hx.1.le,
    hx.2.trans (hq hjK)⟩ hx.1.le

end MechLib
