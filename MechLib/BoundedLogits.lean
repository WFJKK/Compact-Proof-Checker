import MechLib.Normalization
import MechLib.Softmax
import MechLib.CrossEntropy

/-!
# Bounded logits, bounded attention scores

After a LayerNorm every coordinate is at most `√(n - 1)` in size (`abs_layerNorm_le`), whatever the
input. So in a transformer with LayerNorm before every read-out (GPT-2: before attention, before
the MLP, and before the unembedding), the logits and the attention scores are bounded by the
weights alone:

* a read-out of a LayerNorm with gain `γ` and bias `β` is at most `∑ᵢ |wᵢ| (|γᵢ| √(n - 1) + |βᵢ|)`
  in size (`abs_sum_mul_affine_layerNorm_le`); a bilinear form (an attention score) of two
  bounded vectors is at most `∑ᵢ ∑ⱼ |Mᵢⱼ| Aᵢ Bⱼ` (`abs_sum_sum_mul_le`);
* scores bounded by `B` give every softmax weight at least `e^(-2B)/m` and at most `e^(2B)/m` over
  `m` positions (`softmax_ge_of_abs_le`, `softmax_le_of_abs_le`);
* logits bounded by `B` give a loss of at most `2B + log m` over `m` labels
  (`crossEntropy_le_of_abs_le`).
-/

namespace MechLib

open Finset

variable {ι : Type*} {s : Finset ι}

/-- **A read-out of a LayerNorm is bounded by the weights alone**:
`|∑ᵢ wᵢ (γᵢ LN(x)ᵢ + βᵢ)| ≤ ∑ᵢ |wᵢ| (|γᵢ| √(n - 1) + |βᵢ|)`. -/
theorem abs_sum_mul_affine_layerNorm_le {ε : ℝ} (hε : 0 ≤ ε) (x w γ β : ι → ℝ) :
    |∑ i ∈ s, w i * (γ i * layerNorm s ε x i + β i)| ≤
      ∑ i ∈ s, |w i| * (|γ i| * √((s.card : ℝ) - 1) + |β i|) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |γ i * layerNorm s ε x i + β i| ≤ |γ i * layerNorm s ε x i| + |β i| := abs_add_le _ _
    _ = |γ i| * |layerNorm s ε x i| + |β i| := by rw [abs_mul]
    _ ≤ |γ i| * √((s.card : ℝ) - 1) + |β i| := by
        gcongr
        exact abs_layerNorm_le hε hi

/-- A bilinear form of two bounded vectors: `|∑ᵢ ∑ⱼ aᵢ Mᵢⱼ bⱼ| ≤ ∑ᵢ ∑ⱼ |Mᵢⱼ| Aᵢ Bⱼ`. -/
theorem abs_sum_sum_mul_le {κ : Type*} {t : Finset κ} {a A : ι → ℝ} {b B : κ → ℝ}
    (M : ι → κ → ℝ) (ha : ∀ i ∈ s, |a i| ≤ A i) (hb : ∀ j ∈ t, |b j| ≤ B j) :
    |∑ i ∈ s, ∑ j ∈ t, a i * M i j * b j| ≤ ∑ i ∈ s, ∑ j ∈ t, |M i j| * A i * B j := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul, abs_mul]
  have hA : 0 ≤ A i := (abs_nonneg _).trans (ha i hi)
  calc |a i| * |M i j| * |b j| = |M i j| * |a i| * |b j| := by ring
    _ ≤ |M i j| * A i * B j := by
        gcongr
        · exact ha i hi
        · exact hb j hj

/-- Scores bounded by `B` give every softmax weight at least `e^(-2B) / m` over `m` positions. -/
theorem softmax_ge_of_abs_le {z : ι → ℝ} {B : ℝ} (hs : s.Nonempty) (hz : ∀ j ∈ s, |z j| ≤ B)
    {i : ι} (hi : i ∈ s) : Real.exp (-(2 * B)) / s.card ≤ softmax s z i := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  refine softmax_ge_of_mul_le hs ?_
  have hsum : ∑ j ∈ s, Real.exp (z j) ≤ s.card * Real.exp B := by
    calc ∑ j ∈ s, Real.exp (z j) ≤ ∑ j ∈ s, Real.exp B :=
          sum_le_sum fun j hj => Real.exp_le_exp.2 (abs_le.1 (hz j hj)).2
      _ = s.card * Real.exp B := by rw [sum_const, nsmul_eq_mul]
  have hzi : -B ≤ z i := (abs_le.1 (hz i hi)).1
  calc Real.exp (-(2 * B)) / s.card * ∑ j ∈ s, Real.exp (z j)
      ≤ Real.exp (-(2 * B)) / s.card * (s.card * Real.exp B) := by
        gcongr
    _ = Real.exp (-B) := by
        field_simp
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hzi

/-- Scores bounded by `B` give every softmax weight at most `e^(2B) / m` over `m` positions. -/
theorem softmax_le_of_abs_le {z : ι → ℝ} {B : ℝ} (hs : s.Nonempty) (hz : ∀ j ∈ s, |z j| ≤ B)
    {i : ι} (hi : i ∈ s) : softmax s z i ≤ Real.exp (2 * B) / s.card := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  refine softmax_le_of_le_mul hs ?_
  have hsum : s.card * Real.exp (-B) ≤ ∑ j ∈ s, Real.exp (z j) := by
    calc (s.card : ℝ) * Real.exp (-B) = ∑ j ∈ s, Real.exp (-B) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ s, Real.exp (z j) :=
          sum_le_sum fun j hj => Real.exp_le_exp.2 (abs_le.1 (hz j hj)).1
  have hzi : z i ≤ B := (abs_le.1 (hz i hi)).2
  calc Real.exp (z i) ≤ Real.exp B := Real.exp_le_exp.2 hzi
    _ = Real.exp (2 * B) / s.card * (s.card * Real.exp (-B)) := by
        field_simp
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (2 * B) / s.card * ∑ j ∈ s, Real.exp (z j) := by gcongr

/-- Logits bounded by `B` give a loss of at most `2B + log m` over `m` labels. -/
theorem crossEntropy_le_of_abs_le {z : ι → ℝ} {B : ℝ} (hz : ∀ j ∈ s, |z j| ≤ B) {y : ι}
    (hy : y ∈ s) : crossEntropy s z y ≤ 2 * B + Real.log s.card := by
  have hs : s.Nonempty := ⟨y, hy⟩
  rw [crossEntropy_def]
  have h1 := logSumExp_le hs (M := B) fun j hj => (abs_le.1 (hz j hj)).2
  have h2 : -B ≤ z y := (abs_le.1 (hz y hy)).1
  linarith

end MechLib
