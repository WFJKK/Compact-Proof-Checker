import CompactCheck.SpecWrongReal

/-!
# The checker kit: endings through the probability itself

`CellsBound n` and `WrongCellsBound n` are statements about the probability of a correct answer
(`probCorrect`), and any proof of them is accepted. Counting cells is one way to end such a proof
(`cellsBound_of_le`, `wrongCellsBound_of_le`). This file gives the other way, from the probability
of a set of real inputs on which the network answers correctly, or wrongly:

* `probCorrect_eq`: the probability is Mathlib's measure, `gaussianReal 0 1` for each number and
  `Measure.pi` for the vector, of the inputs answered correctly.
* `cellsBound_of_measureReal_le`: if the network answers every input of `S` correctly and
  `n ≤ bins ^ positions * P(S)`, then `CellsBound n`.
* `wrongCellsBound_of_measureReal_le`: if it answers every input of a measurable `S` wrongly and
  `n ≤ bins ^ positions * P(S)`, then `WrongCellsBound n`.

Theorems only: nothing here is a counted operation, and nothing names a network.
-/

namespace CompactCheck.Kit

open CompactCheck MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {g : Graph} {w : Weights ℚ} {task : RTask}

/-- The probability of a correct answer, as Mathlib's standard normal measure of the inputs answered
    correctly. -/
theorem probCorrect_eq (g : Graph) (w : Weights ℚ) (task : RTask) :
    probCorrect g w task = (Measure.pi fun _ : Fin task.positions => gaussianReal 0 1)
      {x | CorrectAt g w task (List.ofFn x)} := rfl

private theorem natCast_le_of_measureReal {n : ℕ} {K P : ℕ} {μ : Measure (Fin P → ℝ)}
    [IsFiniteMeasure μ] {S : Set (Fin P → ℝ)} (h : (n : ℝ) ≤ (K : ℝ) ^ P * μ.real S) :
    (n : ℝ≥0∞) ≤ (K : ℝ≥0∞) ^ P * μ S := by
  calc (n : ℝ≥0∞) = ENNReal.ofReal n := (ENNReal.ofReal_natCast n).symm
    _ ≤ ENNReal.ofReal ((K : ℝ) ^ P * μ.real S) := ENNReal.ofReal_le_ofReal h
    _ = (K : ℝ≥0∞) ^ P * μ S := by
        rw [ENNReal.ofReal_mul (by positivity), measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_natCast]

/-- A count from the probability of a set of inputs the network answers correctly. -/
theorem cellsBound_of_measureReal_le {n : ℕ} {S : Set (Fin task.positions → ℝ)}
    (hS : ∀ x ∈ S, CorrectAt g w task (List.ofFn x))
    (h : (n : ℝ) ≤ (task.bins : ℝ) ^ task.positions *
      (Measure.pi fun _ : Fin task.positions => gaussianReal 0 1).real S) :
    CellsBound n g w task := by
  have hn := natCast_le_of_measureReal h
  have hmono : (Measure.pi fun _ : Fin task.positions => gaussianReal 0 1) S ≤
      probCorrect g w task := by
    rw [probCorrect_eq]
    exact measure_mono fun x hx => hS x hx
  unfold CellsBound
  calc (n : ℝ≥0∞) ≤ (task.bins : ℝ≥0∞) ^ task.positions *
        (Measure.pi fun _ : Fin task.positions => gaussianReal 0 1) S := hn
    _ ≤ (task.bins : ℝ≥0∞) ^ task.positions * probCorrect g w task := by gcongr

/-- A count of wrong answers from the probability of a measurable set of inputs the network answers
    wrongly. -/
theorem wrongCellsBound_of_measureReal_le {n : ℕ} {S : Set (Fin task.positions → ℝ)}
    (hm : MeasurableSet S) (hS : ∀ x ∈ S, WrongAt g w task (List.ofFn x))
    (h : (n : ℝ) ≤ (task.bins : ℝ) ^ task.positions *
      (Measure.pi fun _ : Fin task.positions => gaussianReal 0 1).real S) :
    WrongCellsBound n g w task := by
  set μ := Measure.pi fun _ : Fin task.positions => gaussianReal 0 1 with hμ
  have hn := natCast_le_of_measureReal h
  have hsub : {x : Fin task.positions → ℝ | CorrectAt g w task (List.ofFn x)} ⊆ Sᶜ :=
    fun x hx hxS => not_correctAt_of_wrongAt (hS x hxS) hx
  have hsum : probCorrect g w task + μ S ≤ 1 := by
    rw [probCorrect_eq]
    calc μ {x | CorrectAt g w task (List.ofFn x)} + μ S ≤ μ Sᶜ + μ S := by gcongr
      _ = 1 := by rw [add_comm, measure_add_measure_compl hm, measure_univ]
  unfold WrongCellsBound
  calc (task.bins : ℝ≥0∞) ^ task.positions * probCorrect g w task + n
      ≤ (task.bins : ℝ≥0∞) ^ task.positions * probCorrect g w task +
          (task.bins : ℝ≥0∞) ^ task.positions * μ S := by gcongr
    _ = (task.bins : ℝ≥0∞) ^ task.positions * (probCorrect g w task + μ S) := by rw [mul_add]
    _ ≤ (task.bins : ℝ≥0∞) ^ task.positions * 1 := by gcongr
    _ = (task.bins : ℝ≥0∞) ^ task.positions := mul_one _

end CompactCheck.Kit
