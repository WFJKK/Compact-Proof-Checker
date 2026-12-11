import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Steps with a chance each, on independent inputs

A recurrent network reads its inputs one at a time, and a proof about it can go step by step: at
step `t` a condition `G t y a` on the inputs read so far (`y`, the first `t`) and on the next one
(`a`). With independent inputs of law `ν`, if after every start where the earlier steps held the
next input meets its condition with probability at least `p t`, then all `n` steps hold with
probability at least `∏ p t` (`prod_le_pi_steps`). The conditions may depend on the start in any
measurable way: for a ReLU network, on which units are on.

* `prefixOf x t`: the first `t` coordinates of `x`.
* `prod_le_pi_steps`: the bound; `measurableSet_steps`: the event is measurable.
-/

namespace MechLib

open MeasureTheory Set Finset
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- The first `t` coordinates of `x`. -/
def prefixOf {n : ℕ} (x : Fin n → α) (t : ℕ) (ht : t ≤ n) : Fin t → α :=
  fun i => x (Fin.castLE ht i)

/-- The event that every step holds. -/
def Steps (G : (t : ℕ) → (Fin t → α) → α → Prop) (n : ℕ) : Set (Fin n → α) :=
  {x | ∀ s : Fin n, G s (prefixOf x s s.isLt.le) (x s)}

theorem measurableSet_steps {G : (t : ℕ) → (Fin t → α) → α → Prop}
    (hG : ∀ t, MeasurableSet {z : (Fin t → α) × α | G t z.1 z.2}) (n : ℕ) :
    MeasurableSet (Steps G n) := by
  have e : Steps G n = ⋂ s : Fin n,
      (fun x : Fin n → α => (prefixOf x s s.isLt.le, x s)) ⁻¹'
        {z : (Fin s → α) × α | G s z.1 z.2} := by
    ext x
    simp [Steps]
  rw [e]
  refine MeasurableSet.iInter fun s => ?_
  have hm : Measurable fun x : Fin n → α => (prefixOf x s s.isLt.le, x s) :=
    (Measurable.of_eval fun i => measurable_pi_apply _).prodMk (measurable_pi_apply s)
  exact hm (hG s)

omit [MeasurableSpace α] in
/-- The steps of `n + 1` inputs: those of the first `n`, and the last step. -/
private theorem steps_succ (G : (t : ℕ) → (Fin t → α) → α → Prop) (n : ℕ) :
    Steps G (n + 1) = {x | (fun i : Fin n => x (Fin.castSucc i)) ∈ Steps G n ∧
      G n (fun i : Fin n => x (Fin.castSucc i)) (x (Fin.last n))} := by
  ext x
  simp only [Steps, mem_ofPred_eq]
  have hpre : ∀ s : Fin n, prefixOf (fun i : Fin n => x (Fin.castSucc i)) s s.isLt.le =
      prefixOf x (Fin.castSucc s) (Fin.castSucc s).isLt.le := by
    intro s
    funext i
    simp only [prefixOf]
    congr 1
  have hlast : prefixOf x (Fin.last n) (Fin.last n).isLt.le =
      fun i : Fin n => x (Fin.castSucc i) := by
    funext i
    simp only [prefixOf]
    congr 1
  constructor
  · intro h
    refine ⟨fun s => ?_, ?_⟩
    · rw [hpre s]
      exact h (Fin.castSucc s)
    · have := h (Fin.last n)
      rw [hlast] at this
      simpa using this
  · rintro ⟨h1, h2⟩ s
    induction s using Fin.lastCases with
    | last =>
      rw [hlast]
      simpa using h2
    | cast s =>
      have := h1 s
      rw [hpre s] at this
      simpa using this

/-- Steps with a chance each: independent inputs of law `ν`. If, after every start of `t` inputs
where the earlier steps held, the next input meets the condition of step `t` with probability at
least `p t`, then all `n` steps hold with probability at least `∏ p t`. -/
theorem prod_le_pi_steps (ν : Measure α) [IsProbabilityMeasure ν]
    {G : (t : ℕ) → (Fin t → α) → α → Prop}
    (hG : ∀ t, MeasurableSet {z : (Fin t → α) × α | G t z.1 z.2}) (p : ℕ → ℝ≥0∞)
    (hp : ∀ t (y : Fin t → α), y ∈ Steps G t → p t ≤ ν {a | G t y a}) (n : ℕ) :
    ∏ t ∈ range n, p t ≤ Measure.pi (fun _ : Fin n => ν) (Steps G n) := by
  induction n with
  | zero =>
    have : Steps G 0 = univ := by
      ext x
      simp [Steps]
    rw [this, measure_univ]
    simp
  | succ n ih =>
    rw [prod_range_succ]
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)
    set T : Set (α × (Fin n → α)) := {z | z.2 ∈ Steps G n ∧ G n z.2 z.1}
    have hT : MeasurableSet T := by
      have e : T = (Prod.snd ⁻¹' Steps G n) ∩ ((fun z : α × (Fin n → α) => (z.2, z.1)) ⁻¹'
          {z : (Fin n → α) × α | G n z.1 z.2}) := by
        ext z
        simp [T]
      rw [e]
      exact (measurable_snd (measurableSet_steps hG n)).inter
        ((measurable_snd.prodMk measurable_fst) (hG n))
    have hpre : Steps G (n + 1) =
        MeasurableEquiv.piFinSuccAbove (fun _ => α) (Fin.last n) ⁻¹' T := by
      rw [steps_succ]
      ext x
      change _ ↔ (x (Fin.last n), Fin.removeNth (Fin.last n) x) ∈ T
      have hr : Fin.removeNth (Fin.last n) x = fun i : Fin n => x (Fin.castSucc i) := by
        funext i
        simp [Fin.removeNth, Fin.succAbove_last]
      rw [hr]
      rfl
    rw [hpre, he.measure_preimage hT.nullMeasurableSet, Measure.prod_apply_symm hT]
    calc (∏ t ∈ range n, p t) * p n
        ≤ Measure.pi (fun _ : Fin n => ν) (Steps G n) * p n := mul_le_mul' ih le_rfl
      _ = ∫⁻ y in Steps G n, p n ∂(Measure.pi fun _ : Fin n => ν) := by
        rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in Steps G n, ν {a | G n y a} ∂(Measure.pi fun _ : Fin n => ν) :=
        setLIntegral_mono' (measurableSet_steps hG n) fun y hy => hp n y hy
      _ ≤ ∫⁻ y, ν ((fun a => (a, y)) ⁻¹' T) ∂(Measure.pi fun _ : Fin n => ν) := by
        rw [← lintegral_indicator (measurableSet_steps hG n)]
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Steps G n
        · rw [indicator_of_mem hy]
          refine measure_mono fun a ha => ?_
          exact ⟨hy, ha⟩
        · rw [indicator_of_notMem hy]
          exact zero_le

end MechLib
