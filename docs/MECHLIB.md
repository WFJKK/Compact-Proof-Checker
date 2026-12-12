# MechLib: general theorems for proofs about small networks

A Lake library of this project beside `CompactCheck`. It imports Mathlib alone and names no network, task or
checker: every statement is about numbers, finite sums, functions, matrices and probability measures. A proof
may import it as it may import Mathlib (the acceptance service's policy v22), with `import MechLib.<File>` or
`import MechLib` for all of it. Its theorems rest on the standard axioms.

    lake build MechLib

It holds theorems, not counted operations: what a checker may compute with, and at what price, is the counted
language (`docs/COUNTED.md`), which this library does not touch.

Mathlib already has much that such proofs use, under its own names: the positive part `x⁺` for ReLU (`posPart`),
convex combinations (`Finset.centerMass`), Cauchy-Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`), Hölder
(`Real.inner_le_Lp_mul_Lq`), Jensen (`ConvexOn.map_sum_le`, for integrals `ConvexOn.map_integral_le`), the
rearrangement inequality (`MonovaryOn.sum_smul_comp_perm_le_sum_smul`), Gershgorin (`eigenvalue_mem_ball`), the
spectral theorem for symmetric matrices (`Matrix.IsHermitian`), operator norms of matrices, the discrete Fourier
transform on `ZMod N`. For probabilities: the normal law (`ProbabilityTheory.gaussianReal`), products of measures
(`MeasureTheory.Measure.pi`), the standard normal law on an inner product space and its invariance under rotations
(`ProbabilityTheory.stdGaussian`, `ProbabilityTheory.stdGaussian_map`), sums of independent normal variables
(`ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun`), Markov's and Chebyshev's inequalities
(`MeasureTheory.mul_meas_ge_le_integral_of_nonneg`, `ProbabilityTheory.meas_ge_le_variance_div_sq`), polar
coordinates (`integral_comp_polarCoord_symm`). This library adds what Mathlib lacks.

This list is written by `scripts/mechlib_index.py` from the sources, to `docs/MECHLIB.md` and, under a shorter
heading, to `MechLib/INDEX.md`.


666 declarations in 59 files.


## `MechLib/Activations.lean`: Other activation functions

- `sigmoid` (definition): `(x : ℝ) : ℝ`
- `sigmoid_def`: `(x : ℝ) : sigmoid x = 1 / (1 + Real.exp (-x))`
- `sigmoid_pos`: `(x : ℝ) : 0 < sigmoid x`
- `sigmoid_lt_one`: `(x : ℝ) : sigmoid x < 1`
- `sigmoid_zero`: `: sigmoid 0 = 1 / 2`
- `sigmoid_neg`: `(x : ℝ) : sigmoid (-x) = 1 - sigmoid x`
- `sigmoid_le_sigmoid`: `{x y : ℝ} (h : x ≤ y) : sigmoid x ≤ sigmoid y`
- `one_sub_sigmoid_le`: `(x : ℝ) : 1 - sigmoid x ≤ Real.exp (-x)`
- `sigmoid_le_exp`: `(x : ℝ) : sigmoid x ≤ Real.exp x`
- `tanh_eq_sigmoid`: `(x : ℝ) : Real.tanh x = 2 * sigmoid (2 * x) - 1`
- `abs_tanh_lt_one`: `(x : ℝ) : |Real.tanh x| < 1`
- `div_one_add_exp_le`: `{t : ℝ} (ht : 0 ≤ t) : t / (1 + Real.exp t) ≤ 1 / 3`
- `div_one_add_exp_le_sharp`: `(t : ℝ) : t / (1 + Real.exp t) ≤ 0.2785`
- `silu` (definition): `(x : ℝ) : ℝ`
- `silu_def`: `(x : ℝ) : silu x = x * sigmoid x`
- `abs_silu_sub_relu_le`: `(x : ℝ) : |silu x - relu x| ≤ 0.2785`

## `MechLib/Affine.lean`: A quantity kept as a linear form plus an error

- `abs_add_sub_add_le`: `{q₁ q₂ A₁ A₂ e₁ e₂ : ℝ} (h₁ : |q₁ - A₁| ≤ e₁) (h₂ : |q₂ - A₂| ≤ e₂) : |(q₁ + q₂) - (A₁ + A₂)| ≤ e₁ + e₂`
- `abs_sub_sub_sub_le`: `{q₁ q₂ A₁ A₂ e₁ e₂ : ℝ} (h₁ : |q₁ - A₁| ≤ e₁) (h₂ : |q₂ - A₂| ≤ e₂) : |(q₁ - q₂) - (A₁ - A₂)| ≤ e₁ + e₂`
- `abs_mul_sub_mul_le`: `{q A e : ℝ} (h : |q - A| ≤ e) (k : ℝ) : |k * q - k * A| ≤ |k| * e`
- `le_of_abs_sub_le`: `{q A e : ℝ} (h : |q - A| ≤ e) : q ≤ A + e`
- `ge_of_abs_sub_le`: `{q A e : ℝ} (h : |q - A| ≤ e) : A - e ≤ q`
- `abs_relu_sub_affine_le`: `{l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) (hl0 : l ≤ 0) (hu0 : 0 ≤ u) (hlu : l < u) : |relu x - (u / (u - l) * x + -(u * l) / (u - l) / 2)| ≤ -(u * l) / (u - l) / 2`
- `abs_relu_sub_le_of_abs_sub_le`: `{q A e l u : ℝ} (h : |q - A| ≤ e) (hl : l ≤ q) (hu : q ≤ u) (hl0 : l ≤ 0) (hu0 : 0 ≤ u) (hlu : l < u) : |relu q - (u / (u - l) * A + -(u * l) / (u - l) / 2)| ≤ -(u * l) / (u - l) / 2 + u / (u - l) * e`

## `MechLib/BoundedLogits.lean`: Bounded logits, bounded attention scores

- `abs_sum_mul_affine_layerNorm_le`: `{ε : ℝ} (hε : 0 ≤ ε) (x w γ β : ι → ℝ) : |∑ i ∈ s, w i * (γ i * layerNorm s ε x i + β i)| ≤ ∑ i ∈ s, |w i| * (|γ i| * √((s.card : ℝ) - 1) + |β i|)`
- `abs_sum_sum_mul_le`: `{κ : Type*} {t : Finset κ} {a A : ι → ℝ} {b B : κ → ℝ} (M : ι → κ → ℝ) (ha : ∀ i ∈ s, |a i| ≤ A i) (hb : ∀ j ∈ t, |b j| ≤ B j) : |∑ i ∈ s, ∑ j ∈ t, a i * M i j * b j| ≤ ∑ i ∈ s, ∑ j ∈ t, |M i j| * A i * B j`
- `softmax_ge_of_abs_le`: `{z : ι → ℝ} {B : ℝ} (hs : s.Nonempty) (hz : ∀ j ∈ s, |z j| ≤ B) {i : ι} (hi : i ∈ s) : Real.exp (-(2 * B)) / s.card ≤ softmax s z i`
- `softmax_le_of_abs_le`: `{z : ι → ℝ} {B : ℝ} (hs : s.Nonempty) (hz : ∀ j ∈ s, |z j| ≤ B) {i : ι} (hi : i ∈ s) : softmax s z i ≤ Real.exp (2 * B) / s.card`
- `crossEntropy_le_of_abs_le`: `{z : ι → ℝ} {B : ℝ} (hz : ∀ j ∈ s, |z j| ≤ B) {y : ι} (hy : y ∈ s) : crossEntropy s z y ≤ 2 * B + Real.log s.card`

## `MechLib/Boxes.lean`: A linear function over a box

- `mul_le_max_mul_add_min_mul`: `{a l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) : a * x ≤ max a 0 * u + min a 0 * l`
- `max_mul_add_min_mul_le_mul`: `{a l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) : max a 0 * l + min a 0 * u ≤ a * x`
- `sum_mul_le_of_mem_box`: `(hl : ∀ i ∈ s, l i ≤ x i) (hu : ∀ i ∈ s, x i ≤ u i) : ∑ i ∈ s, a i * x i ≤ ∑ i ∈ s, (max (a i) 0 * u i + min (a i) 0 * l i)`
- `le_sum_mul_of_mem_box`: `(hl : ∀ i ∈ s, l i ≤ x i) (hu : ∀ i ∈ s, x i ≤ u i) : ∑ i ∈ s, (max (a i) 0 * l i + min (a i) 0 * u i) ≤ ∑ i ∈ s, a i * x i`
- `sum_mul_upperCorner`: `(s : Finset ι) (a l u : ι → ℝ) : ∑ i ∈ s, a i * (if 0 ≤ a i then u i else l i) = ∑ i ∈ s, (max (a i) 0 * u i + min (a i) 0 * l i)`
- `sum_mul_lowerCorner`: `(s : Finset ι) (a l u : ι → ℝ) : ∑ i ∈ s, a i * (if 0 ≤ a i then l i else u i) = ∑ i ∈ s, (max (a i) 0 * l i + min (a i) 0 * u i)`
- `abs_sum_mul_sub_le`: `(h : ∀ i ∈ s, |x i - c i| ≤ r i) : |∑ i ∈ s, a i * x i - ∑ i ∈ s, a i * c i| ≤ ∑ i ∈ s, |a i| * r i`
- `max_mul_add_min_mul_eq`: `(a l u : ℝ) : max a 0 * u + min a 0 * l = a * ((l + u) / 2) + |a| * ((u - l) / 2)`
- `le_of_monotone_of_mem_box`: `{f : (ι → ℝ) → ℝ} (hf : Monotone f) {l x u : ι → ℝ} (hl : l ≤ x) (hu : x ≤ u) : f l ≤ f x ∧ f x ≤ f u`
- `sum_comb_mul_eq`: `(A : κ → ι → ℝ) (y : κ → ℝ) (x : ι → ℝ) : ∑ i ∈ s, (∑ j ∈ t, y j * A j i) * x i = ∑ j ∈ t, y j * ∑ i ∈ s, A j i * x i`
- `sum_mul_le_of_dual`: `{A : κ → ι → ℝ} {b : κ → ℝ} {c : ι → ℝ} {y : κ → ℝ} (hy : ∀ j ∈ t, 0 ≤ y j) (hc : ∀ i ∈ s, ∑ j ∈ t, y j * A j i = c i) (hx : ∀ j ∈ t, ∑ i ∈ s, A j i * x i ≤ b j) : ∑ i ∈ s, c i * x i ≤ ∑ j ∈ t, y j * b j`
- `sum_mul_le_of_dual_of_nonneg`: `{A : κ → ι → ℝ} {b : κ → ℝ} {c : ι → ℝ} {y : κ → ℝ} (hy : ∀ j ∈ t, 0 ≤ y j) (hc : ∀ i ∈ s, c i ≤ ∑ j ∈ t, y j * A j i) (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx : ∀ j ∈ t, ∑ i ∈ s, A j i * x i ≤ b j) : ∑ i ∈ s, c i * x i ≤ ∑ j ∈ t, y j * b j`
- `sum_mul_le_of_dual_box`: `{A : κ → ι → ℝ} {b : κ → ℝ} {y : κ → ℝ} (hy : ∀ j ∈ t, 0 ≤ y j) (hx : ∀ j ∈ t, ∑ i ∈ s, A j i * x i ≤ b j) (hl : ∀ i ∈ s, l i ≤ x i) (hu : ∀ i ∈ s, x i ≤ u i) : ∑ i ∈ s, c i * x i ≤ ∑ j ∈ t, y j * b j + ∑ i ∈ s, (max (c i - ∑ j ∈ t, y j * A j i) 0 * u i + min (c i - ∑ j ∈ t, y j * A j i) 0 * l i)`
- `not_forall_sum_mul_le_of_dual`: `{A : κ → ι → ℝ} {b : κ → ℝ} {y : κ → ℝ} (hy : ∀ j ∈ t, 0 ≤ y j) (hA : ∀ i ∈ s, ∑ j ∈ t, y j * A j i = 0) (hb : ∑ j ∈ t, y j * b j < 0) : ¬ ∀ j ∈ t, ∑ i ∈ s, A j i * x i ≤ b j`
- `sum_mul_pos_of_comb`: `{A : κ → ι → ℝ} {w : ι → ℝ} {y : κ → ℝ} (hy : ∀ j ∈ t, 0 ≤ y j) (hy' : ∃ j ∈ t, 0 < y j) (hw : ∀ i ∈ s, ∑ j ∈ t, y j * A j i = w i) (hx : ∀ j ∈ t, 0 < ∑ i ∈ s, A j i * x i) : 0 < ∑ i ∈ s, w i * x i`
- `sum_mul_nonneg_of_comb`: `{A : κ → ι → ℝ} {w : ι → ℝ} {y : κ → ℝ} (hy : ∀ j ∈ t, 0 ≤ y j) (hw : ∀ i ∈ s, ∑ j ∈ t, y j * A j i = w i) (hx : ∀ j ∈ t, 0 ≤ ∑ i ∈ s, A j i * x i) : 0 ≤ ∑ i ∈ s, w i * x i`
- `not_forall_pos_of_comb_eq_zero`: `{A : κ → ι → ℝ} {y : κ → ℝ} (hy : ∀ j ∈ t, 0 ≤ y j) (hy' : ∃ j ∈ t, 0 < y j) (hA : ∀ i ∈ s, ∑ j ∈ t, y j * A j i = 0) : ¬ ∀ j ∈ t, 0 < ∑ i ∈ s, A j i * x i`
- `forall_pos_iff_of_comb`: `{A : κ → ι → ℝ} {t' : Finset κ} (ht : t' ⊆ t) (Y : κ → κ → ℝ) (hY : ∀ k ∈ t, k ∉ t' → (∀ j ∈ t', 0 ≤ Y k j) ∧ (∃ j ∈ t', 0 < Y k j) ∧ ∀ i ∈ s, ∑ j ∈ t', Y k j * A j i = A k i) : (∀ j ∈ t, 0 < ∑ i ∈ s, A j i * x i) ↔ ∀ j ∈ t', 0 < ∑ i ∈ s, A j i * x i`

## `MechLib/ChiSquare.lean`: The size of a normal vector: the chi-square law's tails

- `integrable_exp_mul_sq_gaussianReal`: `{l : ℝ} (hl : l < 1 / 2) : Integrable (fun z => rexp (l * z ^ 2)) (gaussianReal 0 1)`
- `integral_exp_mul_sq_gaussianReal`: `{l : ℝ} (hl : l < 1 / 2) : ∫ z, rexp (l * z ^ 2) ∂(gaussianReal 0 1) = (√(1 - 2 * l))⁻¹`
- `integrable_exp_mul_sum_sq_stdGaussianPi`: `{l : ℝ} (hl : l < 1 / 2) : Integrable (fun x : ι → ℝ => rexp (l * ∑ i, x i ^ 2)) (Measure.pi fun _ : ι => gaussianReal 0 1)`
- `integral_exp_mul_sum_sq_stdGaussianPi`: `{l : ℝ} (hl : l < 1 / 2) : ∫ x : ι → ℝ, rexp (l * ∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = ((√(1 - 2 * l))⁻¹) ^ Fintype.card ι`
- `stdGaussianPi_real_sum_sq_ge_le`: `{s : ℝ} (hs : 1 ≤ s) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | (Fintype.card ι : ℝ) * s ≤ ∑ i, x i ^ 2} ≤ (√(s * rexp (1 - s))) ^ Fintype.card ι`
- `stdGaussianPi_real_sum_sq_le_le`: `{s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | ∑ i, x i ^ 2 ≤ (Fintype.card ι : ℝ) * s} ≤ (√(s * rexp (1 - s))) ^ Fintype.card ι`
- `gaussianReal_prod_sq_add_sq_le`: `{s : ℝ} (hs : 0 ≤ s) : ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ s} = ENNReal.ofReal (1 - rexp (-s / 2))`
- `setIntegral_Ici_exp_neg_mul_sq_gaussianReal`: `{k : ℝ} (hk : 0 ≤ k) : ∫ y in Ici (0 : ℝ), rexp (-(k * y ^ 2)) ∂(gaussianReal 0 1) = (√(1 + 2 * k))⁻¹ / 2`
- `gaussianReal_real_Ici_zero`: `: (gaussianReal 0 1).real (Ici (0 : ℝ)) = 1 / 2`
- `stdGaussianPi_eq_withDensity`: `: (Measure.pi fun _ : ι => gaussianReal 0 1) = (volume : Measure (ι → ℝ)).withDensity (fun x => ∏ i, gaussianPDF 0 1 (x i))`
- `volume_sum_sq_le`: `[Nonempty ι] {s : ℝ} (hs : 0 ≤ s) : volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ s} = ENNReal.ofReal (√s) ^ Fintype.card ι * ENNReal.ofReal (√π ^ Fintype.card ι / Gamma (Fintype.card ι / 2 + 1))`
- `Gamma_add_half_div_Gamma_add_one`: `(j : ℕ) : Gamma (j + 1 / 2) / Gamma (j + 1) = √π * j.centralBinom / 4 ^ j`

## `MechLib/Concentration.lean`: Concentration of Lipschitz functions of normal inputs

- `stdGaussianPi_prod_map_rotate`: `(θ : ℝ) : ((Measure.pi fun _ : ι => gaussianReal 0 1).prod (Measure.pi fun _ : ι => gaussianReal 0 1)).map (fun p : (ι → ℝ) × (ι → ℝ) => (fun i => p.1 i * sin θ + p.2 i * cos θ, fun i => p.1 i * cos θ - p.2 i * sin θ)) = (Measure.pi fun _ : ι => gaussianReal 0 1).prod (Measure.pi fun _ : ι => gaussianReal 0 1)`
- `integral_exp_sum_mul_stdGaussianPi`: `(c : ι → ℝ) : ∫ y, rexp (∑ i, c i * y i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = rexp ((∑ i, c i ^ 2) / 2)`
- `abs_fderiv_apply_le_of_lipschitz`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) {x : ι → ℝ} (hd : DifferentiableAt ℝ f x) (v : ι → ℝ) : |fderiv ℝ f x v| ≤ L * √(∑ i, v i ^ 2)`
- `sum_sq_fderiv_le_of_lipschitz`: `[DecidableEq ι] {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) {x : ι → ℝ} (hd : DifferentiableAt ℝ f x) : ∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 ≤ L ^ 2`
- `lipschitzWith_of_lipschitz_euclidean`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) : LipschitzWith (Real.toNNReal (L * √(Fintype.card ι))) f`
- `ae_differentiableAt_of_lipschitz`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) : ∀ᵐ x ∂(Measure.pi fun _ : ι => gaussianReal 0 1), DifferentiableAt ℝ f x`
- `integrable_exp_mul_of_lipschitz`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (a : ℝ) : Integrable (fun y => rexp (a * f y)) (Measure.pi fun _ : ι => gaussianReal 0 1)`
- `lipschitzWith_path`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (x y : ι → ℝ) : LipschitzWith (Real.toNNReal (L * √2 * √(∑ i, x i ^ 2 + ∑ i, y i ^ 2))) (fun θ => f (fun i => x i * sin θ + y i * cos θ))`
- `sub_eq_integral_deriv_path`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (x y : ι → ℝ) : f x - f y = ∫ θ in (0 : ℝ)..(π / 2), deriv (fun θ => f (fun i => x i * sin θ + y i * cos θ)) θ`
- `hasDerivAt_path`: `[Finite ι] {f : (ι → ℝ) → ℝ} (x y : ι → ℝ) {θ : ℝ} (hd : DifferentiableAt ℝ f (fun i => x i * sin θ + y i * cos θ)) : HasDerivAt (fun θ => f (fun i => x i * sin θ + y i * cos θ)) (fderiv ℝ f (fun i => x i * sin θ + y i * cos θ) (fun i => x i * cos θ - y i * sin θ)) θ`
- `ofReal_exp_mul_sub_le_path`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (x y : ι → ℝ) (lam : ℝ) : ENNReal.ofReal (rexp (lam * (f x - f y))) ≤ ENNReal.ofReal (2 / π) * ∫⁻ θ in Ioc 0 (π / 2), ENNReal.ofReal (rexp (lam * (π / 2) * deriv (fun θ => f (fun i => x i * sin θ + y i * cos θ)) θ))`
- `fderiv_apply_eq_sum`: `[DecidableEq ι] (f : (ι → ℝ) → ℝ) (x v : ι → ℝ) : fderiv ℝ f x v = ∑ i, v i * fderiv ℝ f x (Pi.single i 1)`
- `measurable_fderiv_apply_prod`: `[Finite ι] (f : (ι → ℝ) → ℝ) : Measurable (fun q : (ι → ℝ) × (ι → ℝ) => fderiv ℝ f q.1 q.2)`
- `lintegral_exp_fderiv_le`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (a : ℝ) (x : ι → ℝ) : ∫⁻ y, ENNReal.ofReal (rexp (a * fderiv ℝ f x y)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ ENNReal.ofReal (rexp (a ^ 2 * L ^ 2 / 2))`
- `lintegral_prod_exp_fderiv_le`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (a : ℝ) : ∫⁻ q, ENNReal.ofReal (rexp (a * fderiv ℝ f q.1 q.2)) ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod (Measure.pi fun _ : ι => gaussianReal 0 1)) ≤ ENNReal.ofReal (rexp (a ^ 2 * L ^ 2 / 2))`
- `lintegral_exp_deriv_path_eq`: `{f : (ι → ℝ) → ℝ} (hdiff : ∀ᵐ x ∂(Measure.pi fun _ : ι => gaussianReal 0 1), DifferentiableAt ℝ f x) (a θ : ℝ) : ∫⁻ p, ENNReal.ofReal (rexp (a * deriv (fun θ => f (fun i => p.1 i * sin θ + p.2 i * cos θ)) θ)) ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod (Measure.pi fun _ : ι => gaussianReal 0 1)) = ∫⁻ q, ENNReal.ofReal (rexp (a * fderiv ℝ f q.1 q.2)) ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod (Measure.pi fun _ : ι => gaussianReal 0 1))`
- `integral_exp_mul_sub_integral_le_of_lipschitz`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (lam : ℝ) : ∫ x, rexp (lam * (f x - ∫ y, f y ∂(Measure.pi fun _ : ι => gaussianReal 0 1))) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ rexp (lam ^ 2 * π ^ 2 * L ^ 2 / 8)`
- `stdGaussianPi_real_le_sub_integral_le_of_lipschitz`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 < L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) {t : ℝ} (ht : 0 ≤ t) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | t ≤ f x - ∫ y, f y ∂(Measure.pi fun _ : ι => gaussianReal 0 1)} ≤ rexp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))`
- `stdGaussianPi_real_sub_integral_le_neg_le_of_lipschitz`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 < L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) {t : ℝ} (ht : 0 ≤ t) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | f x - ∫ y, f y ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ -t} ≤ rexp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))`
- `stdGaussianPi_real_le_abs_sub_integral_le_of_lipschitz`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 < L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) {t : ℝ} (ht : 0 ≤ t) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | t ≤ |f x - ∫ y, f y ∂(Measure.pi fun _ : ι => gaussianReal 0 1)|} ≤ 2 * rexp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))`

## `MechLib/ConeBounds.lean`: Bounds on a cone from its rays

- `sum_mul_sum_eq_sum_mul`: `(s : Finset κ) (t : Finset ν) (a : κ → ℝ) (g : κ → ν → ℝ) (w : ν → ℝ) : ∑ k ∈ t, w k * ∑ i ∈ s, a i * g i k = ∑ i ∈ s, a i * ∑ k ∈ t, w k * g i k`
- `relu_sum_le`: `(s : Finset κ) (a u : κ → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) : relu (∑ i ∈ s, a i * u i) ≤ ∑ i ∈ s, a i * relu (u i)`
- `relu_le_sum_of_le_sum`: `{s : Finset κ} {a U : κ → ℝ} {z : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hz : z ≤ ∑ i ∈ s, a i * U i) : relu z ≤ ∑ i ∈ s, a i * relu (U i)`
- `sum_le_relu_of_sum_le`: `{s : Finset κ} {a L : κ → ℝ} {z : ℝ} (hz : ∑ i ∈ s, a i * L i ≤ z) : ∑ i ∈ s, a i * L i ≤ relu z`
- `sum_mul_le_relu_of_sum_le`: `{s : Finset κ} {a L : κ → ℝ} {z t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : ∑ i ∈ s, a i * L i ≤ z) : ∑ i ∈ s, a i * (t * L i) ≤ relu z`
- `sum_mul_le_sum_of_bounds`: `(s : Finset κ) (t : Finset ν) {a : κ → ℝ} (w u : ν → ℝ) {L U : ν → κ → ℝ} (hl : ∀ j ∈ t, ∑ i ∈ s, a i * L j i ≤ u j) (hu : ∀ j ∈ t, u j ≤ ∑ i ∈ s, a i * U j i) : ∑ j ∈ t, w j * u j ≤ ∑ i ∈ s, a i * ∑ j ∈ t, (max (w j) 0 * U j i + min (w j) 0 * L j i)`
- `sum_of_bounds_le_sum_mul`: `(s : Finset κ) (t : Finset ν) {a : κ → ℝ} (w u : ν → ℝ) {L U : ν → κ → ℝ} (hl : ∀ j ∈ t, ∑ i ∈ s, a i * L j i ≤ u j) (hu : ∀ j ∈ t, u j ≤ ∑ i ∈ s, a i * U j i) : ∑ i ∈ s, a i * ∑ j ∈ t, (max (w j) 0 * L j i + min (w j) 0 * U j i) ≤ ∑ j ∈ t, w j * u j`
- `pos_of_sum_mul_le`: `{s : Finset κ} {a M : κ → ℝ} {m : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hM : ∀ i ∈ s, 0 < M i) {k : κ} (hk : k ∈ s) (hak : 0 < a k) (h : ∑ i ∈ s, a i * M i ≤ m) : 0 < m`

## `MechLib/Convexity.lean`: Convex functions on ranges and boxes

- `le_max_of_convexOn_Icc`: `{f : ℝ → ℝ} {l u x : ℝ} (hf : ConvexOn ℝ (Icc l u) f) (hx : x ∈ Icc l u) : f x ≤ max (f l) (f u)`
- `min_le_of_concaveOn_Icc`: `{f : ℝ → ℝ} {l u x : ℝ} (hf : ConcaveOn ℝ (Icc l u) f) (hx : x ∈ Icc l u) : min (f l) (f u) ≤ f x`
- `box_eq_convexHull`: `{l u : ι → ℝ} (h : ∀ i, l i ≤ u i) : (univ.pi fun i => Icc (l i) (u i)) = convexHull ℝ (univ.pi fun i => ({l i, u i} : Set ℝ))`
- `exists_corner_ge_of_convexOn`: `{f : (ι → ℝ) → ℝ} {l u x : ι → ℝ} (hf : ConvexOn ℝ (univ.pi fun i => Icc (l i) (u i)) f) (hx : ∀ i, l i ≤ x i ∧ x i ≤ u i) : ∃ y : ι → ℝ, (∀ i, y i = l i ∨ y i = u i) ∧ f x ≤ f y`
- `le_of_convexOn_of_corners`: `{f : (ι → ℝ) → ℝ} {l u x : ι → ℝ} {M : ℝ} (hf : ConvexOn ℝ (univ.pi fun i => Icc (l i) (u i)) f) (hx : ∀ i, l i ≤ x i ∧ x i ≤ u i) (hM : ∀ y : ι → ℝ, (∀ i, y i = l i ∨ y i = u i) → f y ≤ M) : f x ≤ M`
- `exists_corner_le_of_concaveOn`: `{f : (ι → ℝ) → ℝ} {l u x : ι → ℝ} (hf : ConcaveOn ℝ (univ.pi fun i => Icc (l i) (u i)) f) (hx : ∀ i, l i ≤ x i ∧ x i ≤ u i) : ∃ y : ι → ℝ, (∀ i, y i = l i ∨ y i = u i) ∧ f y ≤ f x`

## `MechLib/Convolution.lean`: Convolutions

- `conv1` (definition): `(s : Finset ℤ) (w x : ℤ → ℝ) (i : ℤ) : ℝ`
- `conv1_shift`: `(c i : ℤ) : conv1 s w (fun t => x (t - c)) i = conv1 s w x (i - c)`
- `conv1_add`: `(i : ℤ) : conv1 s w (fun t => x t + y t) i = conv1 s w x i + conv1 s w y i`
- `conv1_smul`: `(a : ℝ) (i : ℤ) : conv1 s w (fun t => a * x t) i = a * conv1 s w x i`
- `abs_conv1_le`: `{M : ℝ} (hx : ∀ t, |x t| ≤ M) (i : ℤ) : |conv1 s w x i| ≤ (∑ j ∈ s, |w j|) * M`
- `sum_sq_conv1_le`: `(I T : Finset ℤ) (hx : ∀ t ∉ T, x t = 0) : ∑ i ∈ I, conv1 s w x i ^ 2 ≤ (∑ j ∈ s, |w j|) ^ 2 * ∑ t ∈ T, x t ^ 2`

## `MechLib/CoordinateErrors.lean`: Errors through a stack of layers, coordinate by coordinate

- `errorVec` (definition): `(M : ℕ → ι → ι → ℝ) (ε : ℕ → ι → ℝ) : ℕ → ι → ℝ | 0 => fun _ => 0 | k + 1 => fun i => ∑ j, M k i j * errorVec M ε k j + ε k i`
- `errorVec_zero`: `(M : ℕ → ι → ι → ℝ) (ε : ℕ → ι → ℝ) (i : ι) : errorVec M ε 0 i = 0`
- `errorVec_succ`: `(M : ℕ → ι → ι → ℝ) (ε : ℕ → ι → ℝ) (k : ℕ) (i : ι) : errorVec M ε (k + 1) i = ∑ j, M k i j * errorVec M ε k j + ε k i`
- `errorVec_nonneg`: `{M : ℕ → ι → ι → ℝ} {ε : ℕ → ι → ℝ} (hM : ∀ k i j, 0 ≤ M k i j) (hε : ∀ k i, 0 ≤ ε k i) (m : ℕ) (i : ι) : 0 ≤ errorVec M ε m i`
- `errorVec_mono`: `{M : ℕ → ι → ι → ℝ} {ε ε' : ℕ → ι → ℝ} (hM : ∀ k i j, 0 ≤ M k i j) (h : ∀ k i, ε k i ≤ ε' k i) (m : ℕ) (i : ι) : errorVec M ε m i ≤ errorVec M ε' m i`
- `abs_stack_sub_le_of_along`: `{f g : ℕ → (ι → ℝ) → ι → ℝ} {M : ℕ → ι → ι → ℝ} {ε : ℕ → ι → ℝ} {m : ℕ} (x : ι → ℝ) (hM : ∀ k < m, ∀ i j, 0 ≤ M k i j) (hf : ∀ k < m, ∀ i, |f k (stack f k x) i - f k (stack g k x) i| ≤ ∑ j, M k i j * |stack f k x j - stack g k x j|) (hg : ∀ k < m, ∀ i, |f k (stack g k x) i - g k (stack g k x) i| ≤ ε k i) (i : ι) : |stack f m x i - stack g m x i| ≤ errorVec M ε m i`
- `abs_stack_sub_le`: `{f g : ℕ → (ι → ℝ) → ι → ℝ} {M : ℕ → ι → ι → ℝ} {ε : ℕ → ι → ℝ} (hM : ∀ k i j, 0 ≤ M k i j) (hf : ∀ k a b i, |f k a i - f k b i| ≤ ∑ j, M k i j * |a j - b j|) (hg : ∀ k a i, |f k a i - g k a i| ≤ ε k i) (m : ℕ) (x : ι → ℝ) (i : ι) : |stack f m x i - stack g m x i| ≤ errorVec M ε m i`
- `abs_sum_mul_sub_sum_mul_le`: `{κ : Type*} [Fintype κ] (w a b : κ → ℝ) : |∑ j, w j * a j - ∑ j, w j * b j| ≤ ∑ j, |w j| * |a j - b j|`
- `abs_relu_affine_sub_le`: `{κ : Type*} [Fintype κ] (W : ι → κ → ℝ) (c : ι → ℝ) (a b : κ → ℝ) (i : ι) : |relu (∑ j, W i j * a j + c i) - relu (∑ j, W i j * b j + c i)| ≤ ∑ j, |W i j| * |a j - b j|`
- `abs_relu_step_sub_le`: `{κ : Type*} [Fintype κ] (W : ι → ι → ℝ) (U : ι → κ → ℝ) (c : ι → ℝ) (a b : ι → ℝ) (t t' : κ → ℝ) (i : ι) : |relu (∑ j, W i j * a j + ∑ p, U i p * t p + c i) - relu (∑ j, W i j * b j + ∑ p, U i p * t' p + c i)| ≤ ∑ j, |W i j| * |a j - b j| + ∑ p, |U i p| * |t p - t' p|`
- `abs_rnn_sub_le`: `{κ : Type*} [Fintype κ] (W : ι → ι → ℝ) (U : ι → κ → ℝ) (c : ι → ℝ) (x x' : ℕ → κ → ℝ) (h₀ : ι → ℝ) (m : ℕ) (i : ι) : |stack (fun k a i => relu (∑ j, W i j * a j + ∑ p, U i p * x k p + c i)) m h₀ i - stack (fun k a i => relu (∑ j, W i j * a j + ∑ p, U i p * x' k p + c i)) m h₀ i| ≤ errorVec (fun _ i j => |W i j|) (fun k i => ∑ p, |U i p| * |x k p - x' k p|) m i`
- `abs_rnn_scalar_sub_le`: `(W : ι → ι → ℝ) (u c : ι → ℝ) (x x' : ℕ → ℝ) (h₀ : ι → ℝ) (m : ℕ) (i : ι) : |stack (fun k a i => relu (∑ j, W i j * a j + u i * x k + c i)) m h₀ i - stack (fun k a i => relu (∑ j, W i j * a j + u i * x' k + c i)) m h₀ i| ≤ errorVec (fun _ i j => |W i j|) (fun k i => |u i| * |x k - x' k|) m i`
- `abs_readout_sub_le`: `(v a b e : ι → ℝ) (h : ∀ i, |a i - b i| ≤ e i) : |∑ i, v i * a i - ∑ i, v i * b i| ≤ ∑ i, |v i| * e i`
- `errorStack_nonneg`: `{L ε : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k) (hε : ∀ k, 0 ≤ ε k) (m : ℕ) : 0 ≤ errorStack L ε m`
- `errorVec_le_errorStack`: `{M : ℕ → ι → ι → ℝ} {ε : ℕ → ι → ℝ} {L η : ℕ → ℝ} (hM : ∀ k i j, 0 ≤ M k i j) (hL : ∀ k i, ∑ j, M k i j ≤ L k) (hε : ∀ k i, ε k i ≤ η k) (hL0 : ∀ k, 0 ≤ L k) (hη0 : ∀ k, 0 ≤ η k) (m : ℕ) (i : ι) : errorVec M ε m i ≤ errorStack L η m`

## `MechLib/CrossEntropy.lean`: Cross-entropy: bounds from the logits

- `crossEntropy` (definition): `(s : Finset ι) (z : ι → ℝ) (y : ι) : ℝ`
- `crossEntropy_def`: `(s : Finset ι) (z : ι → ℝ) (y : ι) : crossEntropy s z y = logSumExp s z - z y`
- `crossEntropy_eq_neg_log_softmax`: `(hy : y ∈ s) : crossEntropy s z y = -Real.log (softmax s z y)`
- `crossEntropy_nonneg`: `(hy : y ∈ s) : 0 ≤ crossEntropy s z y`
- `crossEntropy_eq_log_sum`: `(hy : y ∈ s) : crossEntropy s z y = Real.log (∑ j ∈ s, Real.exp (z j - z y))`
- `crossEntropy_eq_log_one_add`: `[DecidableEq ι] (hy : y ∈ s) : crossEntropy s z y = Real.log (1 + ∑ j ∈ s.erase y, Real.exp (z j - z y))`
- `crossEntropy_le_of_margin`: `(hy : y ∈ s) {m : ℝ} (hm : ∀ j ∈ s, j ≠ y → m ≤ z y - z j) : crossEntropy s z y ≤ Real.log (1 + (s.card - 1) * Real.exp (-m))`
- `crossEntropy_le_mul_exp_of_margin`: `(hy : y ∈ s) {m : ℝ} (hm : ∀ j ∈ s, j ≠ y → m ≤ z y - z j) : crossEntropy s z y ≤ (s.card - 1) * Real.exp (-m)`
- `log_one_add_exp_le_crossEntropy`: `(hy : y ∈ s) {j : ι} (hj : j ∈ s) (hjy : j ≠ y) : Real.log (1 + Real.exp (z j - z y)) ≤ crossEntropy s z y`
- `log_two_le_crossEntropy_of_le`: `(hy : y ∈ s) {j : ι} (hj : j ∈ s) (hjy : j ≠ y) (h : z y ≤ z j) : Real.log 2 ≤ crossEntropy s z y`
- `lt_of_crossEntropy_lt_log_two`: `(hy : y ∈ s) (h : crossEntropy s z y < Real.log 2) : ∀ j ∈ s, j ≠ y → z j < z y`
- `measure_le_lintegral_div_log_two`: `{α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) {L : α → ℝ≥0∞} (hL : AEMeasurable L μ) {W : Set α} (hW : ∀ x ∈ W, ENNReal.ofReal (Real.log 2) ≤ L x) : μ W ≤ (∫⁻ x, L x ∂μ) / ENNReal.ofReal (Real.log 2)`
- `abs_logSumExp_sub_le`: `(hs : s.Nonempty) {δ : ℝ} (hz : ∀ j ∈ s, |z' j - z j| ≤ δ) : |logSumExp s z' - logSumExp s z| ≤ δ`
- `abs_crossEntropy_sub_le`: `(hy : y ∈ s) {δ : ℝ} (hz : ∀ j ∈ s, |z' j - z j| ≤ δ) : |crossEntropy s z' y - crossEntropy s z y| ≤ 2 * δ`
- `kl_softmax_le`: `(hs : s.Nonempty) {δ : ℝ} (hz : ∀ j ∈ s, |z' j - z j| ≤ δ) : kl s (softmax s z) (softmax s z') ≤ 2 * δ`
- `crossEntropy_mul_le`: `(hy : y ∈ s) (h : ∀ j ∈ s, z j ≤ z y) {c : ℝ} (hc : 1 ≤ c) : crossEntropy s (fun j => c * z j) y ≤ crossEntropy s z y`
- `sum_crossEntropy_eq_neg_log_prod`: `{τ : Type*} (T : Finset τ) (zs : τ → ι → ℝ) (ys : τ → ι) (hy : ∀ t ∈ T, ys t ∈ s) : ∑ t ∈ T, crossEntropy s (zs t) (ys t) = -Real.log (∏ t ∈ T, softmax s (zs t) (ys t))`

## `MechLib/DatasetLoss.lean`: Loss and accuracy on a finite set of examples

- `card_filter_mul_le_sum`: `(D : Finset δ) (L : δ → ℝ) (hL : ∀ d ∈ D, 0 ≤ L d) (t : ℝ) : ((D.filter fun d => t ≤ L d).card : ℝ) * t ≤ ∑ d ∈ D, L d`
- `card_mul_log_two_le_sum_crossEntropy`: `(D : Finset δ) (s : Finset ι) (z : δ → ι → ℝ) (y : δ → ι) (hy : ∀ d ∈ D, y d ∈ s) (wrong : δ → Prop) [DecidablePred wrong] (hw : ∀ d ∈ D, wrong d → ∃ j ∈ s, j ≠ y d ∧ z d (y d) ≤ z d j) : ((D.filter wrong).card : ℝ) * Real.log 2 ≤ ∑ d ∈ D, crossEntropy s (z d) (y d)`
- `abs_sum_crossEntropy_sub_le`: `(D : Finset δ) (s : Finset ι) (z z' : δ → ι → ℝ) (y : δ → ι) (hy : ∀ d ∈ D, y d ∈ s) (e : δ → ℝ) (hz : ∀ d ∈ D, ∀ j ∈ s, |z' d j - z d j| ≤ e d) : |∑ d ∈ D, crossEntropy s (z' d) (y d) - ∑ d ∈ D, crossEntropy s (z d) (y d)| ≤ 2 * ∑ d ∈ D, e d`
- `sum_le_sum_card_mul_of_cells`: `{γ : Type*} [DecidableEq γ] (D : Finset δ) (C : Finset γ) (cell : δ → γ) (hC : ∀ d ∈ D, cell d ∈ C) (L : δ → ℝ) (B : γ → ℝ) (hB : ∀ d ∈ D, L d ≤ B (cell d)) : ∑ d ∈ D, L d ≤ ∑ c ∈ C, ((D.filter fun d => cell d = c).card : ℝ) * B c`
- `crossEntropy_const`: `(s : Finset ι) (c : ℝ) {y : ι} (hy : y ∈ s) : crossEntropy s (fun _ => c) y = Real.log s.card`
- `sum_mul_log_le_sum_crossEntropy`: `{γ : Type*} [DecidableEq γ] [DecidableEq ι] (D : Finset δ) (s : Finset ι) (φ : δ → γ) (y : δ → ι) (hy : ∀ d ∈ D, y d ∈ s) (z : γ → ι → ℝ) : ∑ g ∈ D.image φ, ∑ v ∈ s, ((D.filter fun d => φ d = g ∧ y d = v).card : ℝ) * Real.log ((D.filter fun d => φ d = g).card / (D.filter fun d => φ d = g ∧ y d = v).card) ≤ ∑ d ∈ D, crossEntropy s (z (φ d)) (y d)`

## `MechLib/Events.lean`: Probabilities of events, bounded through pieces

- `sum_measure_le_of_subset`: `{s : Finset ι} {P : ι → Set α} {A : Set α} (hd : (s : Set ι).PairwiseDisjoint P) (hm : ∀ i ∈ s, MeasurableSet (P i)) (hA : ∀ i ∈ s, P i ⊆ A) : ∑ i ∈ s, μ (P i) ≤ μ A`
- `measure_add_sum_measure_le_of_disjoint`: `{s : Finset ι} {P : ι → Set α} {A : Set α} (hd : (s : Set ι).PairwiseDisjoint P) (hm : ∀ i ∈ s, MeasurableSet (P i)) (hA : ∀ i ∈ s, Disjoint (P i) A) : μ A + ∑ i ∈ s, μ (P i) ≤ μ univ`
- `measure_univ_le_add_sum_compl`: `(s : Finset ι) {A : ι → Set α} {C : Set α} (hC : (⋂ j ∈ s, A j) ⊆ C) : μ univ ≤ μ C + ∑ j ∈ s, μ (A j)ᶜ`
- `one_sub_sum_le_measureReal`: `[IsProbabilityMeasure μ] (s : Finset ι) {A : ι → Set α} {C : Set α} (hC : (⋂ j ∈ s, A j) ⊆ C) : 1 - ∑ j ∈ s, μ.real (A j)ᶜ ≤ μ.real C`
- `measureReal_union_three`: `[IsFiniteMeasure μ] {A B C : Set α} (hB : MeasurableSet B) (hC : MeasurableSet C) : μ.real (A ∪ B ∪ C) = μ.real A + μ.real B + μ.real C - μ.real (A ∩ B) - μ.real (A ∩ C) - μ.real (B ∩ C) + μ.real (A ∩ B ∩ C)`
- `map_comp_perm_pi`: `{ι α : Type*} [Fintype ι] [MeasurableSpace α] {ν : Measure α} [SigmaFinite ν] (σ : Equiv.Perm ι) : (Measure.pi fun _ : ι => ν).map (fun x => x ∘ σ) = Measure.pi fun _ : ι => ν`
- `measure_strictMono_comp_perm`: `{μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] (hperm : ∀ σ : Equiv.Perm (Fin n), μ.map (fun x => x ∘ σ) = μ) (hties : ∀ i j : Fin n, i ≠ j → μ {x | x i = x j} = 0) (σ : Equiv.Perm (Fin n)) : μ {x | StrictMono (x ∘ σ)} = ((n.factorial : ℝ≥0∞))⁻¹`
- `measure_eq_card_mul_measure_inter`: `{κ α : Type*} [Fintype κ] [MeasurableSpace α] {μ : Measure α} {f : κ → α → α} (hf : ∀ k, Measurable (f k)) (hμ : ∀ k, μ.map (f k) = μ) {S D : Set α} (hSm : MeasurableSet S) (hDm : MeasurableSet D) (hS : ∀ k x, f k x ∈ S ↔ x ∈ S) (hdisj : Pairwise fun k l => Disjoint (f k ⁻¹' D) (f l ⁻¹' D)) (hcover : μ (⋃ k, f k ⁻¹' D)ᶜ = 0) : μ S = Fintype.card κ * μ (S ∩ D)`
- `measure_eq_factorial_mul_measure_inter_strictMono`: `{μ : Measure (Fin n → ℝ)} (hperm : ∀ σ : Equiv.Perm (Fin n), μ.map (fun x => x ∘ σ) = μ) (hties : ∀ i j : Fin n, i ≠ j → μ {x | x i = x j} = 0) {S : Set (Fin n → ℝ)} (hSm : MeasurableSet S) (hS : ∀ (σ : Equiv.Perm (Fin n)) x, x ∘ σ ∈ S ↔ x ∈ S) : μ S = n.factorial * μ (S ∩ {x | StrictMono x})`

## `MechLib/Fourier.lean`: Waves over a whole period

- `sum_cos_period_eq_zero`: `{n : ℕ} {m : ℤ} (hn : 0 < n) (hm : ¬(n : ℤ) ∣ m) (b : ℝ) : ∑ k ∈ range n, Real.cos (2 * Real.pi * m / n * k + b) = 0`
- `cos_mul_cos`: `(x y : ℝ) : Real.cos x * Real.cos y = (Real.cos (x - y) + Real.cos (x + y)) / 2`
- `sin_mul_sin`: `(x y : ℝ) : Real.sin x * Real.sin y = (Real.cos (x - y) - Real.cos (x + y)) / 2`
- `sin_mul_cos`: `(x y : ℝ) : Real.sin x * Real.cos y = (Real.sin (x + y) + Real.sin (x - y)) / 2`
- `sum_cos_sq_period`: `{n : ℕ} {m : ℤ} (hn : 0 < n) (hm : ¬(n : ℤ) ∣ 2 * m) (b : ℝ) : ∑ k ∈ range n, Real.cos (2 * Real.pi * m / n * k + b) ^ 2 = n / 2`

## `MechLib/Gaussian.lean`: The standard normal distribution: tails, and GELU

- `normalCdf` (definition): `(x : ℝ) : ℝ`
- `normalCdf_def`: `(x : ℝ) : normalCdf x = (gaussianReal 0 1).real (Set.Iic x)`
- `normalCdf_nonneg`: `(x : ℝ) : 0 ≤ normalCdf x`
- `normalCdf_le_one`: `(x : ℝ) : normalCdf x ≤ 1`
- `stdNormal_real_Ici_le`: `{a : ℝ} (ha : 0 ≤ a) : (gaussianReal 0 1).real (Set.Ici a) ≤ Real.exp (-(a ^ 2) / 2)`
- `stdNormal_real_Iic_neg_le`: `{a : ℝ} (ha : 0 ≤ a) : (gaussianReal 0 1).real (Set.Iic (-a)) ≤ Real.exp (-(a ^ 2) / 2)`
- `normalCdf_neg_le`: `{a : ℝ} (ha : 0 ≤ a) : normalCdf (-a) ≤ Real.exp (-(a ^ 2) / 2)`
- `one_sub_normalCdf_le`: `{x : ℝ} (hx : 0 ≤ x) : 1 - normalCdf x ≤ Real.exp (-(x ^ 2) / 2)`
- `mul_exp_neg_sq_le`: `(t : ℝ) : t * Real.exp (-(t ^ 2) / 2) ≤ Real.exp (-(1 / 2))`
- `gelu` (definition): `(x : ℝ) : ℝ`
- `gelu_def`: `(x : ℝ) : gelu x = x * normalCdf x`
- `abs_gelu_sub_relu_le`: `(x : ℝ) : |gelu x - relu x| ≤ Real.exp (-(1 / 2))`

## `MechLib/GaussianCaps.lean`: Caps of directions inside cones

- `sq_sum_mul_le_of_unit`: `{u w : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) : (∑ i, w i * u i) ^ 2 ≤ ∑ i, w i ^ 2`
- `sum_mul_pos_of_mem_cap`: `{u w x : ι → ℝ} {c : ℝ} (hu : ∑ i, u i ^ 2 = 1) (hc : 0 < c) (hwu : 0 < ∑ i, w i * u i) (hcap : (1 - c ^ 2) * ∑ i, w i ^ 2 < (∑ i, w i * u i) ^ 2) (hx : x ≠ 0) (hxc : c * √(∑ i, x i ^ 2) ≤ ∑ i, u i * x i) : 0 < ∑ i, w i * x i`
- `cap_subset_setOf_forall_pos`: `{κ : Type*} (S : Finset κ) {u : ι → ℝ} {w : κ → ι → ℝ} {c : ℝ} (hu : ∑ i, u i ^ 2 = 1) (hc : 0 < c) (hw : ∀ k ∈ S, 0 < ∑ i, w k i * u i ∧ (1 - c ^ 2) * ∑ i, w k i ^ 2 < (∑ i, w k i * u i) ^ 2) : {x : ι → ℝ | x ≠ 0 ∧ c * √(∑ i, x i ^ 2) ≤ ∑ i, u i * x i} ⊆ {x | ∀ k ∈ S, 0 < ∑ i, w k i * x i}`
- `stdGaussianPi_fin_three_cap`: `{c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) : (Measure.pi fun _ : Fin 3 => gaussianReal 0 1) {x | c * √(∑ i, x i ^ 2) ≤ x 0} = ENNReal.ofReal ((1 - c) / 2)`
- `stdGaussianPi_fin_three_cap_unit`: `{u : Fin 3 → ℝ} (hu : ∑ i, u i ^ 2 = 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) : (Measure.pi fun _ : Fin 3 => gaussianReal 0 1) {x | c * √(∑ i, x i ^ 2) ≤ ∑ i, u i * x i} = ENNReal.ofReal ((1 - c) / 2)`
- `lintegral_cap_exp_eq`: `(n : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) : ∫⁻ y, {y : Fin (n + 2) → ℝ | c * √(∑ i, y i ^ 2) ≤ y 0}.indicator (fun y => ENNReal.ofReal (rexp (-((y 0 ^ 2 - c ^ 2 * ∑ i, y i ^ 2) / (2 * c ^ 2))))) y ∂(Measure.pi fun _ : Fin (n + 2) => gaussianReal 0 1) = ENNReal.ofReal (c * √(1 - c ^ 2) ^ (n + 1) * Gamma ((n + 2 : ℝ) / 2) / (2 * √π * Gamma ((n + 3 : ℝ) / 2)))`
- `stdGaussianPi_real_cap_add_two`: `(n : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) : (Measure.pi fun _ : Fin (n + 2 + 2) => gaussianReal 0 1).real {x | c * √(∑ i, x i ^ 2) ≤ x 0} = (Measure.pi fun _ : Fin (n + 2) => gaussianReal 0 1).real {x | c * √(∑ i, x i ^ 2) ≤ x 0} - c * √(1 - c ^ 2) ^ (n + 1) * Gamma ((n + 2 : ℝ) / 2) / (2 * √π * Gamma ((n + 3 : ℝ) / 2))`
- `stdGaussianPi_fin_two_cap`: `{c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) : (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) {x | c * √(∑ i, x i ^ 2) ≤ x 0} = ENNReal.ofReal (arccos c / π)`
- `stdGaussianPi_real_fin_odd_cap`: `(m : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) : (Measure.pi fun _ : Fin (2 * m + 3) => gaussianReal 0 1).real {x | c * √(∑ i, x i ^ 2) ≤ x 0} = 1 / 2 - c / 2 * ∑ j ∈ Finset.range (m + 1), (j.centralBinom : ℝ) / 4 ^ j * (1 - c ^ 2) ^ j`
- `stdGaussianPi_real_fin_even_cap`: `(m : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) : (Measure.pi fun _ : Fin (2 * m + 2) => gaussianReal 0 1).real {x | c * √(∑ i, x i ^ 2) ≤ x 0} = arccos c / π - c / π * ∑ j ∈ Finset.range m, (4 : ℝ) ^ j / ((2 * j + 1) * j.centralBinom) * √(1 - c ^ 2) ^ (2 * j + 1)`
- `stdGaussianPi_cap_unit_eq`: `(n : ℕ) {u : Fin (n + 1) → ℝ} (hu : ∑ i, u i ^ 2 = 1) (c : ℝ) : (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) {x | c * √(∑ i, x i ^ 2) ≤ ∑ i, u i * x i} = (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) {x | c * √(∑ i, x i ^ 2) ≤ x 0}`
- `stdGaussianPi_real_fin_ten_cap`: `{c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) : (Measure.pi fun _ : Fin 10 => gaussianReal 0 1).real {x | c * √(∑ i, x i ^ 2) ≤ x 0} = arccos c / π - c / π * (√(1 - c ^ 2) + 2 / 3 * (1 - c ^ 2) * √(1 - c ^ 2) + 8 / 15 * (1 - c ^ 2) ^ 2 * √(1 - c ^ 2) + 16 / 35 * (1 - c ^ 2) ^ 3 * √(1 - c ^ 2))`

## `MechLib/GaussianCones.lean`: Normal inputs: symmetries, wedges and cones

- `pi_gaussianReal_map_neg`: `(v : ι → ℝ≥0) : (Measure.pi fun i => gaussianReal 0 (v i)).map (fun x => -x) = Measure.pi fun i => gaussianReal 0 (v i)`
- `stdGaussianPi_map_orthonormal`: `{κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ) (he : ∀ j k, ∑ i, e j i * e k i = if j = k then 1 else 0) : (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x j => ∑ i, e j i * x i) = Measure.pi fun _ : κ => gaussianReal 0 1`
- `gaussianReal_prod_cone`: `{S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {I : Set ℝ} (hI : MeasurableSet I) (h : ∀ r : ℝ, 0 < r → ∀ θ ∈ Ioo (-π) π, ((r * cos θ, r * sin θ) ∈ S ↔ θ ∈ I)) : ((gaussianReal 0 1).prod (gaussianReal 0 1)) S = volume (I ∩ Ioo (-π) π) / ENNReal.ofReal (2 * π)`
- `gaussianReal_prod_wedge`: `{α : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ π) : ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p | 0 < p.1 ∧ 0 < cos α * p.1 + sin α * p.2} = ENNReal.ofReal ((π - α) / (2 * π))`
- `stdGaussianPi_real_wedge`: `{u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i} = (π - arccos ((∑ i, u i * v i) / (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2)))) / (2 * π)`
- `stdGaussianPi_real_wedge_arcsin`: `{u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i} = 1 / 4 + arcsin ((∑ i, u i * v i) / (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2))) / (2 * π)`
- `stdGaussianPi_real_three`: `{u v w : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i ∧ 0 < ∑ i, w i * x i} = 1 / 8 + (arcsin ((∑ i, u i * v i) / (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2))) + arcsin ((∑ i, u i * w i) / (√(∑ i, u i ^ 2) * √(∑ i, w i ^ 2))) + arcsin ((∑ i, v i * w i) / (√(∑ i, v i ^ 2) * √(∑ i, w i ^ 2)))) / (4 * π)`
- `integral_relu_mul_relu_prod`: `{α : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ π) : ∫ p, relu p.1 * relu (cos α * p.1 + sin α * p.2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = (sin α + (π - α) * cos α) / (2 * π)`
- `integral_relu_mul_relu_stdGaussianPi`: `{u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) : ∫ x, relu (∑ i, u i * x i) * relu (∑ i, v i * x i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = (√((∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2) + (π - arccos ((∑ i, u i * v i) / (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2)))) * ∑ i, u i * v i) / (2 * π)`
- `stdGaussianPi_split`: `{w : ι → ℝ} (hw : w ≠ 0) (S : Set (ι → ℝ)) : (Measure.pi fun _ : ι => gaussianReal 0 1) S = (Measure.pi fun _ : ι => gaussianReal 0 1) (S ∩ {x | 0 < ∑ i, w i * x i}) + (Measure.pi fun _ : ι => gaussianReal 0 1) (S ∩ {x | ∑ i, w i * x i < 0})`
- `stdGaussianPi_real_split`: `{w : ι → ℝ} (hw : w ≠ 0) (S : Set (ι → ℝ)) : (Measure.pi fun _ : ι => gaussianReal 0 1).real S = (Measure.pi fun _ : ι => gaussianReal 0 1).real (S ∩ {x | 0 < ∑ i, w i * x i}) + (Measure.pi fun _ : ι => gaussianReal 0 1).real (S ∩ {x | ∑ i, w i * x i < 0})`
- `stdGaussianPi_real_forall_pos_of_three`: `{κ : Type*} [DecidableEq κ] {A : κ → ι → ℝ} {t : Finset κ} {a b c : κ} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) (hA : A a ≠ 0) (hB : A b ≠ 0) (hC : A c ≠ 0) (Y : κ → κ → ℝ) (hY : ∀ k ∈ t, k ∉ ({a, b, c} : Finset κ) → (∀ j ∈ ({a, b, c} : Finset κ), 0 ≤ Y k j) ∧ (∃ j ∈ ({a, b, c} : Finset κ), 0 < Y k j) ∧ ∀ i, ∑ j ∈ ({a, b, c} : Finset κ), Y k j * A j i = A k i) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | ∀ j ∈ t, 0 < ∑ i, A j i * x i} = 1 / 8 + (arcsin ((∑ i, A a i * A b i) / (√(∑ i, A a i ^ 2) * √(∑ i, A b i ^ 2))) + arcsin ((∑ i, A a i * A c i) / (√(∑ i, A a i ^ 2) * √(∑ i, A c i ^ 2))) + arcsin ((∑ i, A b i * A c i) / (√(∑ i, A b i ^ 2) * √(∑ i, A c i ^ 2)))) / (4 * π)`
- `stdGaussianPi_cone_eq_volume_div`: `{C : Set (ι → ℝ)} (hC : MeasurableSet C) (hcone : IsPosCone C) : (Measure.pi fun _ : ι => gaussianReal 0 1) C = volume (C ∩ {x | ∑ i, x i ^ 2 < 1}) / volume {x : ι → ℝ | ∑ i, x i ^ 2 < 1}`
- `le_stdGaussianPi_real_three`: `{u v w : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) {s₁ s₂ s₃ : ℝ} (h₁ : ArcsinCert (∑ i, u i * v i) (∑ i, u i ^ 2) (∑ i, v i ^ 2) s₁) (h₂ : ArcsinCert (∑ i, u i * w i) (∑ i, u i ^ 2) (∑ i, w i ^ 2) s₂) (h₃ : ArcsinCert (∑ i, v i * w i) (∑ i, v i ^ 2) (∑ i, w i ^ 2) s₃) : 1 / 8 + (s₁ + s₂ + s₃) / (4 * π) ≤ (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i ∧ 0 < ∑ i, w i * x i}`
- `le_stdGaussianPi_real_three_rat`: `{u v w : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) {s₁ s₂ s₃ : ℝ} (h₁ : ArcsinCert (∑ i, u i * v i) (∑ i, u i ^ 2) (∑ i, v i ^ 2) s₁) (h₂ : ArcsinCert (∑ i, u i * w i) (∑ i, u i ^ 2) (∑ i, w i ^ 2) s₂) (h₃ : ArcsinCert (∑ i, v i * w i) (∑ i, v i ^ 2) (∑ i, w i ^ 2) s₃) : 1 / 8 + (s₁ + s₂ + s₃) / (4 * (if 0 ≤ s₁ + s₂ + s₃ then (3.141593 : ℝ) else 3.141592)) ≤ (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i ∧ 0 < ∑ i, w i * x i}`
- `le_stdGaussianPi_real_forall_pos_of_three_rat`: `{κ : Type*} [DecidableEq κ] {A : κ → ι → ℝ} {t : Finset κ} {a b c : κ} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) (hA : A a ≠ 0) (hB : A b ≠ 0) (hC : A c ≠ 0) (Y : κ → κ → ℝ) (hY : ∀ k ∈ t, k ∉ ({a, b, c} : Finset κ) → (∀ j ∈ ({a, b, c} : Finset κ), 0 ≤ Y k j) ∧ (∃ j ∈ ({a, b, c} : Finset κ), 0 < Y k j) ∧ ∀ i, ∑ j ∈ ({a, b, c} : Finset κ), Y k j * A j i = A k i) {s₁ s₂ s₃ : ℝ} (h₁ : ArcsinCert (∑ i, A a i * A b i) (∑ i, A a i ^ 2) (∑ i, A b i ^ 2) s₁) (h₂ : ArcsinCert (∑ i, A a i * A c i) (∑ i, A a i ^ 2) (∑ i, A c i ^ 2) s₂) (h₃ : ArcsinCert (∑ i, A b i * A c i) (∑ i, A b i ^ 2) (∑ i, A c i ^ 2) s₃) : 1 / 8 + (s₁ + s₂ + s₃) / (4 * (if 0 ≤ s₁ + s₂ + s₃ then (3.141593 : ℝ) else 3.141592)) ≤ (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | ∀ j ∈ t, 0 < ∑ i, A j i * x i}`
- `integral_relu_stdGaussianPi`: `{u : ι → ℝ} (hu : u ≠ 0) : ∫ x, relu (∑ i, u i * x i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = √(∑ i, u i ^ 2) / √(2 * π)`
- `le_integral_relu_stdGaussianPi`: `{u : ι → ℝ} (hu : u ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ^ 2 ≤ ∑ i, u i ^ 2) : r / 2.5067 ≤ ∫ x, relu (∑ i, u i * x i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)`
- `integral_relu_stdGaussianPi_le`: `{u : ι → ℝ} (hu : u ≠ 0) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∑ i, u i ^ 2 ≤ R ^ 2) : ∫ x, relu (∑ i, u i * x i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ R / 2.5066`
- `integral_relu_mul_relu_stdGaussianPi_arcsin`: `{u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) : ∫ x, relu (∑ i, u i * x i) * relu (∑ i, v i * x i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = (∑ i, u i * v i) / 4 + (√((∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2) + arcsin ((∑ i, u i * v i) / (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2))) * ∑ i, u i * v i) / (2 * π)`
- `integral_relu_mul_relu_stdGaussianPi_mem`: `{u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) {sLo sHi φLo φHi : ℝ} (hsLo0 : 0 ≤ sLo) (hsLo : sLo ^ 2 ≤ (∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2) (hsHi0 : 0 ≤ sHi) (hsHi : (∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2 ≤ sHi ^ 2) (hφLo : ArcsinCert (∑ i, u i * v i) (∑ i, u i ^ 2) (∑ i, v i ^ 2) φLo) (hφHi : ArcsinCert (-∑ i, u i * v i) (∑ i, u i ^ 2) (∑ i, v i ^ 2) (-φHi)) : (∑ i, u i * v i) / 4 + max (sLo + (if 0 ≤ ∑ i, u i * v i then φLo * ∑ i, u i * v i else φHi * ∑ i, u i * v i)) 0 / (2 * 3.141593) ≤ ∫ x, relu (∑ i, u i * x i) * relu (∑ i, v i * x i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∧ ∫ x, relu (∑ i, u i * x i) * relu (∑ i, v i * x i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ (∑ i, u i * v i) / 4 + (sHi + (if 0 ≤ ∑ i, u i * v i then φHi * ∑ i, u i * v i else φLo * ∑ i, u i * v i)) / (2 * 3.141592)`

## `MechLib/GaussianLinear.lean`: Normal inputs through a linear layer

- `hasLaw_sum_mul_gaussianReal`: `(m : ι → ℝ) (v : ι → ℝ≥0) (w : ι → ℝ) (s : Finset ι) : HasLaw (fun x : ι → ℝ => ∑ i ∈ s, w i * x i) (gaussianReal (∑ i ∈ s, w i * m i) (∑ i ∈ s, .mk (w i ^ 2) (sq_nonneg _) * v i)) (Measure.pi fun i => gaussianReal (m i) (v i))`
- `pi_gaussianReal_map_sum_mul`: `(m : ι → ℝ) (v : ι → ℝ≥0) (w : ι → ℝ) : (Measure.pi fun i => gaussianReal (m i) (v i)).map (fun x => ∑ i, w i * x i) = gaussianReal (∑ i, w i * m i) (∑ i, .mk (w i ^ 2) (sq_nonneg _) * v i)`
- `stdGaussianPi_map_sum_mul`: `(w : ι → ℝ) : (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x => ∑ i, w i * x i) = gaussianReal 0 (.mk (∑ i, w i ^ 2) (Finset.sum_nonneg fun i _ => sq_nonneg (w i)))`
- `gaussianReal_real_Iic`: `(m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) : (gaussianReal m v).real (Iic t) = normalCdf ((t - m) / √(v : ℝ))`
- `pi_gaussianReal_real_sum_mul_le`: `(m : ι → ℝ) (v : ι → ℝ≥0) (w : ι → ℝ) (hvar : ∑ i, w i ^ 2 * (v i : ℝ) ≠ 0) (t : ℝ) : (Measure.pi fun i => gaussianReal (m i) (v i)).real {x | ∑ i, w i * x i ≤ t} = normalCdf ((t - ∑ i, w i * m i) / √(∑ i, w i ^ 2 * (v i : ℝ)))`
- `sum_sq_ne_zero_of_ne_zero`: `{w : ι → ℝ} (hw : w ≠ 0) : ∑ i, w i ^ 2 ≠ 0`
- `stdGaussianPi_real_sum_mul_le`: `{w : ι → ℝ} (hw : w ≠ 0) (t : ℝ) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | ∑ i, w i * x i ≤ t} = normalCdf (t / √(∑ i, w i ^ 2))`
- `pi_gaussianReal_sum_mul_eq`: `(m : ι → ℝ) (v : ι → ℝ≥0) (w : ι → ℝ) (hvar : ∑ i, w i ^ 2 * (v i : ℝ) ≠ 0) (t : ℝ) : (Measure.pi fun i => gaussianReal (m i) (v i)) {x | ∑ i, w i * x i = t} = 0`
- `stdGaussianPi_sum_mul_eq`: `{w : ι → ℝ} (hw : w ≠ 0) (t : ℝ) : (Measure.pi fun _ : ι => gaussianReal 0 1) {x | ∑ i, w i * x i = t} = 0`
- `normalCdf_neg`: `(x : ℝ) : normalCdf (-x) = 1 - normalCdf x`
- `normalCdf_zero`: `: normalCdf 0 = 1 / 2`
- `stdGaussianPi_real_lt_sum_mul`: `{w : ι → ℝ} (hw : w ≠ 0) (t : ℝ) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | t < ∑ i, w i * x i} = 1 - normalCdf (t / √(∑ i, w i ^ 2))`
- `stdGaussianPi_real_sum_mul_pos`: `{w : ι → ℝ} (hw : w ≠ 0) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | 0 < ∑ i, w i * x i} = 1 / 2`
- `stdGaussianPi_real_relu_eq_zero`: `{w : ι → ℝ} (hw : w ≠ 0) (b : ℝ) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | relu (∑ i, w i * x i + b) = 0} = normalCdf (-b / √(∑ i, w i ^ 2))`
- `stdGaussianPi_strictMono_comp_perm`: `{n : ℕ} (σ : Equiv.Perm (Fin n)) : (Measure.pi fun _ : Fin n => gaussianReal 0 1) {x | StrictMono (x ∘ σ)} = ((n.factorial : ℝ≥0∞))⁻¹`

## `MechLib/GaussianOrthants.lean`: Positive correlation of half-spaces and slabs under normal inputs (Harris, Slepian, Šidák)

- `stdGaussianPi_real_halfspace_mul_le_inter`: `{ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) (b : ℝ) {E : Set (ι → ℝ)} (hE : MeasurableSet E) (hmono : ∀ x ∈ E, ∀ t : ℝ, 0 ≤ t → x + t • u ∈ E) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | b ≤ ∑ i, u i * x i} * (Measure.pi fun _ : ι => gaussianReal 0 1).real E ≤ (Measure.pi fun _ : ι => gaussianReal 0 1).real ({x | b ≤ ∑ i, u i * x i} ∩ E)`
- `stdGaussianPi_real_prod_le_forall`: `{ι κ : Type*} [Fintype ι] (s : Finset κ) {w : κ → ι → ℝ} (b : κ → ℝ) (hw : ∀ j ∈ s, ∀ k ∈ s, 0 ≤ ∑ i, w j i * w k i) : ∏ j ∈ s, (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | b j ≤ ∑ i, w j i * x i} ≤ (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | ∀ j ∈ s, b j ≤ ∑ i, w j i * x i}`
- `stdGaussianPi_real_slab_mul_le_inter`: `{ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) (a : ℝ) (v : ι → ℝ) (c : ℝ) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | |∑ i, u i * x i| ≤ a} * (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | |∑ i, v i * x i| ≤ c} ≤ (Measure.pi fun _ : ι => gaussianReal 0 1).real ({x | |∑ i, u i * x i| ≤ a} ∩ {x | |∑ i, v i * x i| ≤ c})`

## `MechLib/GaussianRadius.lean`: The radius of a normal vector is independent of every cone

- `measurable_sum_sq`: `: Measurable fun x : ι → ℝ => ∑ i, x i ^ 2`
- `sum_sq_smul`: `(c : ℝ) (x : ι → ℝ) : ∑ i, (c • x) i ^ 2 = c ^ 2 * ∑ i, x i ^ 2`
- `cone_inter_sum_sq_le_eq_smul`: `{C : Set (ι → ℝ)} (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) {r : ℝ} (hr : 0 < r) : C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ r ^ 2} = r • (C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1})`
- `volume_cone_inter_sum_sq_le`: `[Nonempty ι] {C : Set (ι → ℝ)} (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) (t : ℝ) : volume (C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t}) = ENNReal.ofReal (√t) ^ Fintype.card ι * volume (C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1})`
- `volume_sum_sq_le_one_ne_zero`: `[Nonempty ι] : volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} ≠ 0`
- `volume_sum_sq_le_one_ne_top`: `[Nonempty ι] : volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} ≠ ∞`
- `volume_mul_setLIntegral_cone`: `[Nonempty ι] {C : Set (ι → ℝ)} (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) {h : ℝ → ℝ≥0∞} (hh : Measurable h) : volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} * ∫⁻ x in C, h (∑ i, x i ^ 2) = volume (C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1}) * ∫⁻ x : ι → ℝ, h (∑ i, x i ^ 2)`
- `prod_gaussianPDF_eq`: `(x : ι → ℝ) : ∏ i, gaussianPDF 0 1 (x i) = ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-(∑ i, x i ^ 2) / 2))`
- `setLIntegral_cone_comp_sum_sq`: `[Nonempty ι] {C : Set (ι → ℝ)} (hCm : MeasurableSet C) (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) {g : ℝ → ℝ≥0∞} (hg : Measurable g) : ∫⁻ x in C, g (∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = (Measure.pi fun _ : ι => gaussianReal 0 1) C * ∫⁻ x, g (∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)`
- `measure_cone_inter_sum_sq_le`: `[Nonempty ι] {C : Set (ι → ℝ)} (hCm : MeasurableSet C) (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) (t : ℝ) : (Measure.pi fun _ : ι => gaussianReal 0 1) (C ∩ {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t}) = (Measure.pi fun _ : ι => gaussianReal 0 1) C * (Measure.pi fun _ : ι => gaussianReal 0 1) {x : ι → ℝ | ∑ i, x i ^ 2 ≤ t}`
- `lintegral_sum_sq_stdGaussianPi`: `: ∫⁻ x, ENNReal.ofReal (∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = Fintype.card ι`
- `setLIntegral_cone_sum_sq`: `[Nonempty ι] {C : Set (ι → ℝ)} (hCm : MeasurableSet C) (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) : ∫⁻ x in C, ENNReal.ofReal (∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = Fintype.card ι * (Measure.pi fun _ : ι => gaussianReal 0 1) C`
- `setLIntegral_le_of_le_comp_sum_sq`: `[Nonempty ι] {C : Set (ι → ℝ)} (hCm : MeasurableSet C) (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) {g : ℝ → ℝ≥0∞} (hg : Measurable g) {f : (ι → ℝ) → ℝ≥0∞} (hf : ∀ x ∈ C, f x ≤ g (∑ i, x i ^ 2)) : ∫⁻ x in C, f x ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ (Measure.pi fun _ : ι => gaussianReal 0 1) C * ∫⁻ x, g (∑ i, x i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)`
- `setLIntegral_le_mul_card_mul`: `[Nonempty ι] {C : Set (ι → ℝ)} (hCm : MeasurableSet C) (hC : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) {K : ℝ} (hK : 0 ≤ K) {f : (ι → ℝ) → ℝ≥0∞} (hf : ∀ x ∈ C, f x ≤ ENNReal.ofReal (K * ∑ i, x i ^ 2)) : ∫⁻ x in C, f x ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ ENNReal.ofReal K * (Fintype.card ι * (Measure.pi fun _ : ι => gaussianReal 0 1) C)`

## `MechLib/GaussianSlabs.lean`: Thin slabs and near ties under normal inputs

- `stdGaussianPi_real_abs_sub_le`: `{w : ι → ℝ} (hw : w ≠ 0) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | |∑ i, w i * x i - b| ≤ t} ≤ 2 * t / (√(∑ i, w i ^ 2) * √(2 * π))`
- `stdGaussianPi_real_exists_slab_le`: `{κ : Type*} (s : Finset κ) {w : κ → ι → ℝ} (hw : ∀ k ∈ s, w k ≠ 0) (b t : κ → ℝ) (ht : ∀ k ∈ s, 0 ≤ t k) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | ∃ k ∈ s, |∑ i, w k i * x i - b k| ≤ t k} ≤ ∑ k ∈ s, 2 * t k / (√(∑ i, w k i ^ 2) * √(2 * π))`
- `stdGaussianPi_real_exists_close_le`: `(s : Finset (Fin n × Fin n)) (hs : ∀ p ∈ s, p.1 ≠ p.2) {t : ℝ} (ht : 0 ≤ t) : (Measure.pi fun _ : Fin n => gaussianReal 0 1).real {x | ∃ p ∈ s, |x p.1 - x p.2| ≤ t} ≤ s.card * (t / √π)`
- `stdGaussianPi_real_abs_le_mul_norm_le`: `{w : ι → ℝ} (hw : w ≠ 0) {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s) : (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | |∑ i, w i * x i| ≤ t * √(∑ i, x i ^ 2)} ≤ 2 * (t * √((Fintype.card ι : ℝ) * s)) / (√(∑ i, w i ^ 2) * √(2 * π)) + (√(s * rexp (1 - s))) ^ Fintype.card ι`
- `stdGaussianPi_real_exists_close_mul_norm_le`: `(S : Finset (Fin n × Fin n)) (hS : ∀ p ∈ S, p.1 ≠ p.2) {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s) : (Measure.pi fun _ : Fin n => gaussianReal 0 1).real {x | ∃ p ∈ S, |x p.1 - x p.2| ≤ t * √(∑ i, x i ^ 2)} ≤ S.card * (t * √((n : ℝ) * s) / √π) + (√(s * rexp (1 - s))) ^ n`

## `MechLib/GeluTanh.lean`: GPT-2's GELU

- `geluTanh` (definition): `(x : ℝ) : ℝ`
- `geluTanh_def`: `(x : ℝ) : geluTanh x = x / 2 * (1 + Real.tanh (√(2 / π) * (x + 0.044715 * x ^ 3)))`
- `geluTanh_eq_mul_sigmoid`: `(x : ℝ) : geluTanh x = x * sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3))`
- `two_mul_sqrt_two_div_pi_ge`: `: (1.595 : ℝ) ≤ 2 * √(2 / π)`
- `mul_sigmoid_neg_le`: `(t : ℝ) (ht : 0 ≤ t) : t * sigmoid (-(2 * √(2 / π) * (t + 0.044715 * t ^ 3))) ≤ 0.175`
- `geluTanh_le_relu`: `(x : ℝ) : geluTanh x ≤ relu x`
- `relu_sub_geluTanh_le`: `(x : ℝ) : relu x - geluTanh x ≤ 0.175`
- `abs_geluTanh_sub_relu_le`: `(x : ℝ) : |geluTanh x - relu x| ≤ 0.175`
- `neg_le_geluTanh`: `(x : ℝ) : -0.175 ≤ geluTanh x`
- `geluTanh_sub_geluTanh_neg`: `(x : ℝ) : geluTanh x - geluTanh (-x) = x`
- `geluTanh_nonneg_of_nonneg`: `{x : ℝ} (hx : 0 ≤ x) : 0 ≤ geluTanh x`
- `geluTanh_nonpos_of_nonpos`: `{x : ℝ} (hx : x ≤ 0) : geluTanh x ≤ 0`
- `le_geluTanh_of_nonpos`: `{x : ℝ} (hx : x ≤ 0) : x ≤ geluTanh x`
- `geluTanh_le_geluTanh_of_nonneg`: `{x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : geluTanh x ≤ geluTanh y`
- `geluTanh_mem_of_mem_Icc`: `{l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) : max (relu l - 0.175) (min l 0) ≤ geluTanh x ∧ geluTanh x ≤ relu u`
- `hasDerivAt_sigmoid`: `(x : ℝ) : HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x`
- `hasDerivAt_geluTanh`: `(x : ℝ) : HasDerivAt geluTanh (sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3)) + x * (sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3)) * (1 - sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3))) * (2 * √(2 / π) * (1 + 0.044715 * (3 * x ^ 2))))) x`
- `abs_deriv_geluTanh_le`: `(x : ℝ) : |sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3)) + x * (sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3)) * (1 - sigmoid (2 * √(2 / π) * (x + 0.044715 * x ^ 3))) * (2 * √(2 / π) * (1 + 0.044715 * (3 * x ^ 2))))| ≤ 1.84`
- `abs_geluTanh_sub_le`: `(x y : ℝ) : |geluTanh x - geluTanh y| ≤ 1.84 * |x - y|`

## `MechLib/Homogeneous.lean`: Positively homogeneous maps and cones

- `PosHomogeneous` (definition): `[SMul ℝ E] [SMul ℝ F] (f : E → F) : Prop`
- `IsPosCone` (definition): `[SMul ℝ E] (S : Set E) : Prop`
- `posHomogeneous_linearMap`: `(f : E →ₗ[ℝ] F) : PosHomogeneous f`
- `posHomogeneous_id`: `: PosHomogeneous (id : E → E)`
- `posHomogeneous_zero`: `: PosHomogeneous (fun _ : E => (0 : F))`
- `PosHomogeneous.comp`: `{g : F → G} {f : E → F} (hg : PosHomogeneous g) (hf : PosHomogeneous f) : PosHomogeneous (g ∘ f)`
- `PosHomogeneous.add`: `{f g : E → F} (hf : PosHomogeneous f) (hg : PosHomogeneous g) : PosHomogeneous (fun x => f x + g x)`
- `PosHomogeneous.sub`: `{f g : E → F} (hf : PosHomogeneous f) (hg : PosHomogeneous g) : PosHomogeneous (fun x => f x - g x)`
- `PosHomogeneous.const_smul`: `{f : E → F} (hf : PosHomogeneous f) (a : ℝ) : PosHomogeneous (fun x => a • f x)`
- `PosHomogeneous.sum`: `{ι : Type*} (s : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ s, PosHomogeneous (f i)) : PosHomogeneous (fun x => ∑ i ∈ s, f i x)`
- `PosHomogeneous.pi`: `{ι : Type*} {f : ι → E → ℝ} (hf : ∀ i, PosHomogeneous (f i)) : PosHomogeneous (fun x i => f i x)`
- `PosHomogeneous.apply`: `{ι : Type*} {f : E → ι → ℝ} (hf : PosHomogeneous f) (i : ι) : PosHomogeneous (fun x => f x i)`
- `posHomogeneous_relu`: `: PosHomogeneous relu`
- `posHomogeneous_pi_relu`: `{ι : Type*} : PosHomogeneous (fun (x : ι → ℝ) i => relu (x i))`
- `PosHomogeneous.relu`: `{f : E → ℝ} (hf : PosHomogeneous f) : PosHomogeneous (fun x => MechLib.relu (f x))`
- `PosHomogeneous.max`: `{f g : E → ℝ} (hf : PosHomogeneous f) (hg : PosHomogeneous g) : PosHomogeneous (fun x => max (f x) (g x))`
- `PosHomogeneous.min`: `{f g : E → ℝ} (hf : PosHomogeneous f) (hg : PosHomogeneous g) : PosHomogeneous (fun x => min (f x) (g x))`
- `isPosCone_univ`: `: IsPosCone (univ : Set E)`
- `isPosCone_empty`: `: IsPosCone (∅ : Set E)`
- `IsPosCone.inter`: `{S T : Set E} (hS : IsPosCone S) (hT : IsPosCone T) : IsPosCone (S ∩ T)`
- `IsPosCone.union`: `{S T : Set E} (hS : IsPosCone S) (hT : IsPosCone T) : IsPosCone (S ∪ T)`
- `IsPosCone.iInter`: `{ι : Type*} {S : ι → Set E} (hS : ∀ i, IsPosCone (S i)) : IsPosCone (⋂ i, S i)`
- `IsPosCone.iUnion`: `{ι : Type*} {S : ι → Set E} (hS : ∀ i, IsPosCone (S i)) : IsPosCone (⋃ i, S i)`
- `IsPosCone.compl`: `{S : Set E} (hS : IsPosCone S) : IsPosCone Sᶜ`
- `IsPosCone.preimage`: `{f : E → F} {S : Set F} (hf : PosHomogeneous f) (hS : IsPosCone S) : IsPosCone (f ⁻¹' S)`
- `isPosCone_setOf_lt`: `{f g : E → ℝ} (hf : PosHomogeneous f) (hg : PosHomogeneous g) : IsPosCone {x | f x < g x}`
- `isPosCone_setOf_le`: `{f g : E → ℝ} (hf : PosHomogeneous f) (hg : PosHomogeneous g) : IsPosCone {x | f x ≤ g x}`
- `smul_lt_smul_iff_of_pos`: `{ι : Type*} {c : ℝ} (hc : 0 < c) (y : ι → ℝ) (i j : ι) : (c • y) i < (c • y) j ↔ y i < y j`
- `order_invariant_smul`: `{ι β : Type*} {d : (ι → ℝ) → β} (hd : ∀ y y' : ι → ℝ, (∀ i j, y i < y j ↔ y' i < y' j) → d y = d y') {c : ℝ} (hc : 0 < c) (y : ι → ℝ) : d (c • y) = d y`
- `isPosCone_setOf_eq`: `{β : Type*} {f : E → F} {d : F → β} {ℓ : E → β} (hf : PosHomogeneous f) (hd : ∀ c : ℝ, 0 < c → ∀ y, d (c • y) = d y) (hl : ∀ c : ℝ, 0 < c → ∀ x, ℓ (c • x) = ℓ x) : IsPosCone {x | d (f x) = ℓ x}`

## `MechLib/IndependentCoordinates.lean`: Independent coordinates: conditioning on some, ties, signs, the maximum

- `pi_setOf_split`: `(p : ι → Prop) [DecidablePred p] {A : Set ({i // p i} → α)} {C : {i // ¬p i} → ({i // p i} → α) → Set α} (hA : MeasurableSet A) (hT : MeasurableSet {z : ({i // p i} → α) × ({i // ¬p i} → α) | z.1 ∈ A ∧ ∀ j, z.2 j ∈ C j z.1}) : Measure.pi (fun _ : ι => ν) {x | (fun i : {i // p i} => x i) ∈ A ∧ ∀ j : {i // ¬p i}, x j ∈ C j (fun i => x i)} = ∫⁻ y in A, ∏ j, ν (C j y) ∂(Measure.pi fun _ : {i // p i} => ν)`
- `pi_tie_null`: `[NullSingletonClass ν] {i j : ι} (hij : i ≠ j) : Measure.pi (fun _ : ι => ν) {x : ι → ℝ | x i = x j} = 0`
- `pi_setOf_pos_iff_mem`: `(T : Finset ι) (h0 : ν (Ioi 0) = 2⁻¹) (h1 : ν (Iic 0) = 2⁻¹) : Measure.pi (fun _ : ι => ν) {x : ι → ℝ | ∀ i, 0 < x i ↔ i ∈ T} = 2⁻¹ ^ Fintype.card ι`
- `pi_setOf_card_pos_eq`: `(k : ℕ) (h0 : ν (Ioi 0) = 2⁻¹) (h1 : ν (Iic 0) = 2⁻¹) : Measure.pi (fun _ : ι => ν) {x : ι → ℝ | (Finset.univ.filter fun i => 0 < x i).card = k} = (Fintype.card ι).choose k * 2⁻¹ ^ Fintype.card ι`
- `mul_lintegral_Iic_measure_Iio_pow`: `(m : ℕ) (b : ℝ) : ((m + 1 : ℕ) : ℝ≥0∞) * ∫⁻ t in Iic b, ν (Iio t) ^ m ∂ν = ν (Iic b) ^ (m + 1)`
- `gaussianReal_Iic_zero`: `: gaussianReal 0 1 (Iic 0) = 2⁻¹`
- `gaussianReal_Ioi_zero`: `: gaussianReal 0 1 (Ioi 0) = 2⁻¹`
- `gaussianReal_Iio`: `(t : ℝ) : gaussianReal 0 1 (Iio t) = ENNReal.ofReal (normalCdf t)`
- `gaussianReal_Iic`: `(t : ℝ) : gaussianReal 0 1 (Iic t) = ENNReal.ofReal (normalCdf t)`
- `stdGaussianPi_card_pos_eq`: `(k : ℕ) : Measure.pi (fun _ : ι => gaussianReal 0 1) {x : ι → ℝ | (Finset.univ.filter fun i => 0 < x i).card = k} = (Fintype.card ι).choose k * 2⁻¹ ^ Fintype.card ι`
- `stdGaussianPi_card_pos_le_one`: `: Measure.pi (fun _ : ι => gaussianReal 0 1) {x : ι → ℝ | (Finset.univ.filter fun i => 0 < x i).card ≤ 1} = (Fintype.card ι + 1) * 2⁻¹ ^ Fintype.card ι`
- `mul_lintegral_Iic_normalCdf_pow`: `(m : ℕ) (b : ℝ) : ((m + 1 : ℕ) : ℝ≥0∞) * ∫⁻ t in Iic b, ENNReal.ofReal (normalCdf t) ^ m ∂gaussianReal 0 1 = ENNReal.ofReal (normalCdf b) ^ (m + 1)`

## `MechLib/Layers.lean`: Errors through a stack of layers

- `stack` (definition): `(f : ℕ → X → X) : ℕ → X → X | 0 => id | k + 1 => f k ∘ stack f k`
- `stack_zero`: `(f : ℕ → X → X) : stack f 0 = id`
- `stack_succ`: `(f : ℕ → X → X) (k : ℕ) : stack f (k + 1) = f k ∘ stack f k`
- `errorStack` (definition): `(L ε : ℕ → ℝ) : ℕ → ℝ | 0 => 0 | k + 1 => L k * errorStack L ε k + ε k`
- `errorStack_zero`: `(L ε : ℕ → ℝ) : errorStack L ε 0 = 0`
- `errorStack_succ`: `(L ε : ℕ → ℝ) (k : ℕ) : errorStack L ε (k + 1) = L k * errorStack L ε k + ε k`
- `errorStack_eq_sum`: `(L ε : ℕ → ℝ) (m : ℕ) : errorStack L ε m = ∑ k ∈ range m, ε k * ∏ j ∈ Ioo k m, L j`
- `dist_stack_le`: `(f g : ℕ → X → X) (L ε : ℕ → ℝ) (hL0 : ∀ k, 0 ≤ L k) (hL : ∀ k a b, dist (f k a) (f k b) ≤ L k * dist a b) (hε : ∀ k a, dist (f k a) (g k a) ≤ ε k) (m : ℕ) (x : X) : dist (stack f m x) (stack g m x) ≤ errorStack L ε m`
- `dist_add_self_le`: `{E : Type*} [SeminormedAddCommGroup E] {h : E → E} {L : ℝ} (hh : ∀ a b, dist (h a) (h b) ≤ L * dist a b) (a b : E) : dist (a + h a) (b + h b) ≤ (1 + L) * dist a b`

## `MechLib/LowRank.lean`: How well a map of low rank can approximate

- `exists_mem_ne_zero_apply_eq_zero`: `{K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (B : V →ₗ[K] W) (U : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K (LinearMap.range B)] (h : finrank K (LinearMap.range B) < finrank K U) : ∃ x ∈ U, x ≠ 0 ∧ B x = 0`
- `exists_le_norm_sub_apply`: `{E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (A B : E →ₗ[ℝ] F) (U : Submodule ℝ E) [FiniteDimensional ℝ U] [FiniteDimensional ℝ (LinearMap.range B)] {σ : ℝ} (hU : ∀ x ∈ U, σ * ‖x‖ ≤ ‖A x‖) (hrank : finrank ℝ (LinearMap.range B) < finrank ℝ U) : ∃ x : E, x ≠ 0 ∧ σ * ‖x‖ ≤ ‖(A - B) x‖`

## `MechLib/MarginLoss.lean`: The expected loss over regions, and under normal inputs from linear margins

- `lintegral_le_sum_mul_of_le_on`: `{α κ : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset κ) {S : κ → Set α} {L : α → ℝ≥0∞} {c : κ → ℝ≥0∞} (hS : ∀ k ∈ s, MeasurableSet (S k)) (hcover : ∀ x, ∃ k ∈ s, x ∈ S k) (hL : ∀ k ∈ s, ∀ x ∈ S k, L x ≤ c k) : ∫⁻ x, L x ∂μ ≤ ∑ k ∈ s, c k * μ (S k)`
- `crossEntropy_le_sum_exp`: `[DecidableEq ι] (hy : y ∈ s) : crossEntropy s z y ≤ ∑ j ∈ s.erase y, Real.exp (z j - z y)`
- `gaussianPDFReal_le_inv_sqrt`: `(v : ℝ≥0) (x : ℝ) : gaussianPDFReal 0 v x ≤ (√(2 * π * v))⁻¹`
- `setLIntegral_exp_neg_Ici_gaussianReal_le`: `{v : ℝ≥0} (hv : v ≠ 0) : ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) ∂gaussianReal 0 v ≤ ENNReal.ofReal (√(2 * π * v))⁻¹`
- `setLIntegral_exp_neg_sum_mul_le`: `[Fintype ι] {w : ι → ℝ} (hw : w ≠ 0) : ∫⁻ x in {x : ι → ℝ | 0 ≤ ∑ i, w i * x i}, ENNReal.ofReal (Real.exp (-∑ i, w i * x i)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ ENNReal.ofReal (√(2 * π * ∑ i, w i ^ 2))⁻¹`
- `setLIntegral_crossEntropy_le_of_margin_ge_sum_mul`: `[DecidableEq ι] {κ : Type*} [Fintype κ] {Z : (κ → ℝ) → ι → ℝ} (hy : y ∈ s) {S : Set (κ → ℝ)} (hS : MeasurableSet S) {w : ι → κ → ℝ} (hw : ∀ j ∈ s.erase y, w j ≠ 0) (hpos : ∀ j ∈ s.erase y, ∀ x ∈ S, 0 ≤ ∑ i, w j i * x i) (hmargin : ∀ j ∈ s.erase y, ∀ x ∈ S, ∑ i, w j i * x i ≤ Z x y - Z x j) : ∫⁻ x in S, ENNReal.ofReal (crossEntropy s (Z x) y) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) ≤ ∑ j ∈ s.erase y, ENNReal.ofReal (√(2 * π * ∑ i, w j i ^ 2))⁻¹`

## `MechLib/Margins.lean`: Margins: when the largest output stays the largest

- `lt_of_margin`: `{m : ℝ} (hm : 0 < m) (h : ∀ j, j ≠ c → m ≤ y c - y j) {j : ι} (hj : j ≠ c) : y j < y c`
- `unique_of_margin`: `{m : ℝ} (hm : 0 < m) (h : ∀ j, j ≠ c → m ≤ y c - y j) {k : ι} (hk : ∀ j, y j ≤ y k) : k = c`
- `lt_of_margin_of_abs_sub_le`: `{m ε : ℝ} (h : ∀ j, j ≠ c → m ≤ y c - y j) (hε : ∀ j, |y' j - y j| ≤ ε) (hm : 2 * ε < m) {j : ι} (hj : j ≠ c) : y' j < y' c`
- `lt_of_margin_of_spread`: `{m D : ℝ} (h : ∀ j, j ≠ c → m ≤ y c - y j) (hD : ∀ j, e j - e c ≤ D) (hm : D < m) {j : ι} (hj : j ≠ c) : y j + e j < y c + e c`
- `margin_add`: `{m₁ m₂ : ℝ} (h₁ : ∀ j, j ≠ c → m₁ ≤ y c - y j) (h₂ : ∀ j, j ≠ c → m₂ ≤ e c - e j) {j : ι} (hj : j ≠ c) : m₁ + m₂ ≤ (y c + e c) - (y j + e j)`
- `lt_of_lipschitz`: `{X : Type*} {F : X → ι → ℝ} {x₀ x : X} {m L d : ℝ} (h : ∀ j, j ≠ c → m ≤ F x₀ c - F x₀ j) (hL : ∀ j, |F x j - F x₀ j| ≤ L * d) (hm : 2 * (L * d) < m) {j : ι} (hj : j ≠ c) : F x j < F x c`

## `MechLib/MeanDiff.lean`: Bounding a sum of two terms that share a variable, one variable at a time

- `le_add_of_summary`: `{f : X → Y → ℝ} {g : Y → Z → ℝ} (h : Y → ℝ) {a b : ℝ} (ha : ∀ y z, a ≤ h y + g y z) (hb : ∀ x y, b ≤ f x y - h y) (x : X) (y : Y) (z : Z) : a + b ≤ f x y + g y z`
- `add_le_add_of_summary`: `{f : X → Y → ℝ} {g : Y → Z → ℝ} (h : Y → ℝ) {a b : ℝ} (ha : ∀ y z, h y + g y z ≤ a) (hb : ∀ x y, f x y - h y ≤ b) (x : X) (y : Y) (z : Z) : f x y + g y z ≤ a + b`
- `abs_sub_le_of_summary`: `{f : X → Y → ℝ} {g : Y → Z → ℝ} (h : Y → ℝ) {ε : ℝ} (hε : ∀ x y, |f x y - h y| ≤ ε) (x : X) (y : Y) (z : Z) : |(f x y + g y z) - (h y + g y z)| ≤ ε`
- `mean` (definition): `(s : Finset X) (f : X → ℝ) : ℝ`
- `mean_def`: `(s : Finset X) (f : X → ℝ) : mean s f = (∑ x ∈ s, f x) / s.card`
- `mean_le`: `{s : Finset X} {f : X → ℝ} (hs : s.Nonempty) {M : ℝ} (h : ∀ x ∈ s, f x ≤ M) : mean s f ≤ M`
- `le_mean`: `{s : Finset X} {f : X → ℝ} (hs : s.Nonempty) {m : ℝ} (h : ∀ x ∈ s, m ≤ f x) : m ≤ mean s f`
- `sum_sub_mean`: `{s : Finset X} {f : X → ℝ} (hs : s.Nonempty) : ∑ x ∈ s, (f x - mean s f) = 0`
- `exists_le_mean`: `{s : Finset X} {f : X → ℝ} (hs : s.Nonempty) : ∃ x ∈ s, f x ≤ mean s f`
- `exists_mean_le`: `{s : Finset X} {f : X → ℝ} (hs : s.Nonempty) : ∃ x ∈ s, mean s f ≤ f x`
- `le_add_of_mean`: `{s : Finset X} {f : X → Y → ℝ} {g : Y → Z → ℝ} {a b : ℝ} (ha : ∀ y z, a ≤ mean s (fun x => f x y) + g y z) (hb : ∀ x y, b ≤ f x y - mean s (fun x' => f x' y)) (x : X) (y : Y) (z : Z) : a + b ≤ f x y + g y z`
- `add_le_add_of_mean`: `{s : Finset X} {f : X → Y → ℝ} {g : Y → Z → ℝ} {a b : ℝ} (ha : ∀ y z, mean s (fun x => f x y) + g y z ≤ a) (hb : ∀ x y, f x y - mean s (fun x' => f x' y) ≤ b) (x : X) (y : Y) (z : Z) : f x y + g y z ≤ a + b`

## `MechLib/Moments.lean`: Means and variances through a layer, and one-sided tails

- `cantelli`: `[IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) : μ.real {ω | μ[X] + t ≤ X ω} ≤ Var[X; μ] / (Var[X; μ] + t ^ 2)`
- `cantelli_lower`: `[IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) : μ.real {ω | X ω ≤ μ[X] - t} ≤ Var[X; μ] / (Var[X; μ] + t ^ 2)`
- `measureReal_nonpos_le_of_integral_pos`: `[IsProbabilityMeasure μ] {M : Ω → ℝ} (hM : MemLp M 2 μ) (h : 0 < μ[M]) : μ.real {ω | M ω ≤ 0} ≤ Var[M; μ] / (Var[M; μ] + μ[M] ^ 2)`
- `variance_comp_le_of_lipschitzWith`: `[IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) : Var[fun ω => f (X ω); μ] ≤ (L : ℝ) ^ 2 * Var[X; μ]`
- `lipschitzWith_relu`: `: LipschitzWith 1 relu`
- `variance_relu_le`: `[IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) : Var[fun ω => relu (X ω); μ] ≤ Var[X; μ]`
- `relu_integral_le_integral_relu`: `{X : Ω → ℝ} (hX : Integrable X μ) : relu (μ[X]) ≤ ∫ ω, relu (X ω) ∂μ`
- `integral_mul_integral_le_integral_mul`: `{α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) {C D : ℝ} (hfC : ∀ x, |f x| ≤ C) (hgD : ∀ x, |g x| ≤ D) (hfg : ∀ x y, 0 ≤ (f x - f y) * (g x - g y)) : (∫ x, f x ∂ν) * (∫ x, g x ∂ν) ≤ ∫ x, f x * g x ∂ν`
- `measureReal_prod_eq_integral`: `{α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] {s : Set (α × β)} (hs : MeasurableSet s) : (μ.prod ν).real s = ∫ x, ν.real (Prod.mk x ⁻¹' s) ∂μ`
- `sq_integral_div_le_measureReal_pos`: `[IsProbabilityMeasure μ] {M : Ω → ℝ} (hm : Measurable M) (hM : MemLp M 2 μ) (h : 0 < μ[M]) : μ[M] ^ 2 / μ[fun ω => M ω ^ 2] ≤ μ.real {ω | 0 < M ω}`
- `div_le_measureReal_pos_of_moments`: `[IsProbabilityMeasure μ] {M : Ω → ℝ} (hm : Measurable M) (hM : MemLp M 2 μ) {m Q : ℝ} (hm0 : 0 < m) (hmean : m ≤ μ[M]) (hsecond : μ[fun ω => M ω ^ 2] ≤ Q) : m ^ 2 / Q ≤ μ.real {ω | 0 < M ω}`

## `MechLib/NormalDensity.lean`: The standard normal density: integrals, ReLU moments and bounds on Φ

- `gaussianPDFReal_le`: `(x : ℝ) : gaussianPDFReal 0 1 x ≤ (√(2 * π))⁻¹`
- `normalCdf_sub_le`: `{a b : ℝ} (hab : a ≤ b) : normalCdf b - normalCdf a ≤ (b - a) / √(2 * π)`
- `normalPdf` (definition): `(z : ℝ) : ℝ`
- `normalPdf_def`: `(z : ℝ) : normalPdf z = (√(2 * π))⁻¹ * rexp (-z ^ 2 / 2)`
- `normalPdf_eq_gaussianPDFReal`: `(z : ℝ) : normalPdf z = gaussianPDFReal 0 1 z`
- `normalPdf_nonneg`: `(z : ℝ) : 0 ≤ normalPdf z`
- `normalPdf_neg`: `(z : ℝ) : normalPdf (-z) = normalPdf z`
- `normalPdf_zero`: `: normalPdf 0 = (√(2 * π))⁻¹`
- `continuous_normalPdf`: `: Continuous normalPdf`
- `hasDerivAt_neg_normalPdf`: `(z : ℝ) : HasDerivAt (fun z => -normalPdf z) (z * normalPdf z) z`
- `integrable_mul_normalPdf`: `: Integrable (fun z : ℝ => z * normalPdf z)`
- `integrable_normalPdf`: `: Integrable normalPdf`
- `integrable_sq_mul_normalPdf`: `: Integrable (fun z : ℝ => z ^ 2 * normalPdf z)`
- `tendsto_normalPdf_atTop`: `: Tendsto normalPdf atTop (𝓝 0)`
- `integral_Ioi_mul_normalPdf`: `(a : ℝ) : ∫ z in Ioi a, z * normalPdf z = normalPdf a`
- `integral_Ioi_normalPdf`: `(a : ℝ) : ∫ z in Ioi a, normalPdf z = normalCdf (-a)`
- `integral_Ioi_sq_mul_normalPdf`: `(a : ℝ) : ∫ z in Ioi a, z ^ 2 * normalPdf z = a * normalPdf a + normalCdf (-a)`
- `gaussianReal_eq_map_std`: `(m : ℝ) (v : ℝ≥0) : gaussianReal m v = (gaussianReal 0 1).map (fun z => √(v : ℝ) * z + m)`
- `integral_relu_gaussianReal`: `(m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) : ∫ x, relu x ∂(gaussianReal m v) = √(v : ℝ) * normalPdf (m / √(v : ℝ)) + m * normalCdf (m / √(v : ℝ))`
- `integral_relu_sq_gaussianReal`: `(m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) : ∫ x, relu x ^ 2 ∂(gaussianReal m v) = (m ^ 2 + v) * normalCdf (m / √(v : ℝ)) + m * √(v : ℝ) * normalPdf (m / √(v : ℝ))`
- `exp_neg_le_one_sub_add_sq_div_two`: `{u : ℝ} (hu : 0 ≤ u) : rexp (-u) ≤ 1 - u + u ^ 2 / 2`
- `normalCdf_ge_taylor`: `{t : ℝ} (ht : 0 ≤ t) : 1 / 2 + (t - t ^ 3 / 6) * normalPdf 0 ≤ normalCdf t`
- `normalCdf_le_taylor`: `{t : ℝ} (ht : 0 ≤ t) : normalCdf t ≤ 1 / 2 + (t - t ^ 3 / 6 + t ^ 5 / 40) * normalPdf 0`
- `one_sub_normalCdf_le_normalPdf_div`: `{t : ℝ} (ht : 0 < t) : 1 - normalCdf t ≤ normalPdf t / t`
- `mul_normalPdf_div_le_one_sub_normalCdf`: `{t : ℝ} (ht : 0 < t) : t * normalPdf t / (1 + t ^ 2) ≤ 1 - normalCdf t`
- `normalCdf_sub_eq_integral`: `{a b : ℝ} (hab : a ≤ b) : normalCdf b - normalCdf a = ∫ s in Ioc a b, normalPdf s`
- `normalPdf_le_normalPdf`: `{s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : normalPdf t ≤ normalPdf s`
- `normalCdf_sub_le_mul_normalPdf`: `{a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : normalCdf b - normalCdf a ≤ (b - a) * normalPdf a`
- `mul_normalPdf_le_normalCdf_sub`: `{a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : (b - a) * normalPdf b ≤ normalCdf b - normalCdf a`
- `normalCdf_sub_le_mul_normalPdf_of_nonpos`: `{a b : ℝ} (hb : b ≤ 0) (hab : a ≤ b) : normalCdf b - normalCdf a ≤ (b - a) * normalPdf b`
- `mul_normalPdf_le_normalCdf_sub_of_nonpos`: `{a b : ℝ} (hb : b ≤ 0) (hab : a ≤ b) : (b - a) * normalPdf a ≤ normalCdf b - normalCdf a`
- `normalPdf_le_of_abs_le`: `{x y : ℝ} (h : |y| ≤ |x|) : normalPdf x ≤ normalPdf y`
- `normalCdf_window_antitone`: `{c m m' : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (hmm' : m ≤ m') : normalCdf (c - m') - normalCdf (-c - m') ≤ normalCdf (c - m) - normalCdf (-c - m)`
- `gaussianReal_real_abs_add_le_anti`: `(v : ℝ≥0) {c m m' : ℝ} (hc : 0 ≤ c) (h : |m| ≤ |m'|) : (gaussianReal 0 v).real {z | |m' + z| ≤ c} ≤ (gaussianReal 0 v).real {z | |m + z| ≤ c}`

## `MechLib/Normalization.lean`: LayerNorm and RMSNorm

- `rmsNorm` (definition): `(s : Finset ι) (ε : ℝ) (x : ι → ℝ) (i : ι) : ℝ`
- `layerNorm` (definition): `(s : Finset ι) (ε : ℝ) (x : ι → ℝ) (i : ι) : ℝ`
- `rmsNorm_def`: `(s : Finset ι) (ε : ℝ) (x : ι → ℝ) (i : ι) : rmsNorm s ε x i = x i / √((∑ j ∈ s, x j ^ 2) / s.card + ε)`
- `layerNorm_eq_rmsNorm`: `(s : Finset ι) (ε : ℝ) (x : ι → ℝ) (i : ι) : layerNorm s ε x i = rmsNorm s ε (fun j => x j - (∑ k ∈ s, x k) / s.card) i`
- `sum_center_eq_zero`: `: ∑ j ∈ s, (x j - (∑ k ∈ s, x k) / s.card) = 0`
- `sum_layerNorm`: `(s : Finset ι) (ε : ℝ) (x : ι → ℝ) : ∑ i ∈ s, layerNorm s ε x i = 0`
- `layerNorm_add_const`: `(hs : s.Nonempty) (ε : ℝ) (x : ι → ℝ) (c : ℝ) (i : ι) : layerNorm s ε (fun j => x j + c) i = layerNorm s ε x i`
- `rmsNorm_mul_left`: `(s : Finset ι) (x : ι → ℝ) {a : ℝ} (ha : 0 < a) (i : ι) : rmsNorm s 0 (fun j => a * x j) i = rmsNorm s 0 x i`
- `layerNorm_mul_left`: `(s : Finset ι) (x : ι → ℝ) {a : ℝ} (ha : 0 < a) (i : ι) : layerNorm s 0 (fun j => a * x j) i = layerNorm s 0 x i`
- `sum_sq_rmsNorm_le`: `(hε : 0 ≤ ε) : ∑ i ∈ s, rmsNorm s ε x i ^ 2 ≤ s.card`
- `abs_rmsNorm_le`: `(hε : 0 ≤ ε) (hi : i ∈ s) : |rmsNorm s ε x i| ≤ √(s.card)`
- `card_mul_sq_le_of_sum_eq_zero`: `{y : ι → ℝ} (hy : ∑ j ∈ s, y j = 0) (hi : i ∈ s) : s.card * y i ^ 2 ≤ (s.card - 1) * ∑ j ∈ s, y j ^ 2`
- `abs_layerNorm_le`: `(hε : 0 ≤ ε) (hi : i ∈ s) : |layerNorm s ε x i| ≤ √(s.card - 1)`
- `le_inv_sqrt_of_sq_mul_le`: `{a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (h : q ^ 2 * a ≤ 1) : q ≤ (√a)⁻¹`
- `inv_sqrt_le_of_le_sq_mul`: `{a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (h : 1 ≤ q ^ 2 * a) : (√a)⁻¹ ≤ q`
- `abs_div_sqrt_sub_le`: `{n ε X Y : ℝ} (hn : 0 < n) (hε : 0 < ε) (hX : 0 ≤ X) (hY : 0 ≤ Y) : |X / √(X ^ 2 / n + ε) - Y / √(Y ^ 2 / n + ε)| ≤ |X - Y| / √ε`
- `sum_sq_rmsNorm_sub_le`: `(hε : 0 < ε) : ∑ i ∈ s, (rmsNorm s ε x i - rmsNorm s ε y i) ^ 2 ≤ (∑ i ∈ s, (x i - y i) ^ 2) / ε`
- `sum_sq_center_sub_le`: `: ∑ i ∈ s, ((x i - (∑ k ∈ s, x k) / s.card) - (y i - (∑ k ∈ s, y k) / s.card)) ^ 2 ≤ ∑ i ∈ s, (x i - y i) ^ 2`
- `sum_sq_layerNorm_sub_le`: `(hε : 0 < ε) : ∑ i ∈ s, (layerNorm s ε x i - layerNorm s ε y i) ^ 2 ≤ (∑ i ∈ s, (x i - y i) ^ 2) / ε`

## `MechLib/NormalizationFloor.lean`: LayerNorm and RMSNorm with a floor on the variance

- `mul_sq_sqrt_sub_le`: `{n ε X Y : ℝ} (hn : 0 < n) (hε : 0 < ε) : n * (√(Y ^ 2 / n + ε) - √(X ^ 2 / n + ε)) ^ 2 ≤ (Y - X) ^ 2`
- `sq_sqrt_sum_sq_sub_le`: `(s : Finset ι) (x y : ι → ℝ) : (√(∑ i ∈ s, y i ^ 2) - √(∑ i ∈ s, x i ^ 2)) ^ 2 ≤ ∑ i ∈ s, (x i - y i) ^ 2`
- `sum_sq_rmsNorm_sub_le_of_floor`: `{s : Finset ι} (hs : s.Nonempty) {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 ≤ μ) {x y : ι → ℝ} (hx : μ ≤ (∑ j ∈ s, x j ^ 2) / s.card) : ∑ i ∈ s, (rmsNorm s ε x i - rmsNorm s ε y i) ^ 2 ≤ 4 * (∑ i ∈ s, (x i - y i) ^ 2) / (μ + ε)`
- `sum_sq_layerNorm_sub_le_of_floor`: `{s : Finset ι} (hs : s.Nonempty) {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 ≤ μ) {x y : ι → ℝ} (hx : μ ≤ (∑ j ∈ s, (x j - (∑ k ∈ s, x k) / s.card) ^ 2) / s.card) : ∑ i ∈ s, (layerNorm s ε x i - layerNorm s ε y i) ^ 2 ≤ 4 * (∑ i ∈ s, (x i - y i) ^ 2) / (μ + ε)`

## `MechLib/Norms.lean`: Sizes of matrix-vector products, from numbers one can compute exactly

- `sq_sum_mul_le`: `(t : Finset n) (a x : n → ℝ) : (∑ j ∈ t, a j * x j) ^ 2 ≤ (∑ j ∈ t, a j ^ 2) * ∑ j ∈ t, x j ^ 2`
- `abs_sum_mul_le_of_abs_le`: `{t : Finset n} {a x : n → ℝ} {c : ℝ} (h : ∀ j ∈ t, |x j| ≤ c) : |∑ j ∈ t, a j * x j| ≤ (∑ j ∈ t, |a j|) * c`
- `sq_sum_mul_le_sum_mul_sum_mul_sq`: `(t : Finset n) {w : n → ℝ} (y : n → ℝ) (hw : ∀ j ∈ t, 0 ≤ w j) : (∑ j ∈ t, w j * y j) ^ 2 ≤ (∑ j ∈ t, w j) * ∑ j ∈ t, w j * y j ^ 2`
- `sum_sq_mulVec_le_frobenius`: `(s : Finset m) (t : Finset n) (A : m → n → ℝ) (x : n → ℝ) : ∑ i ∈ s, (∑ j ∈ t, A i j * x j) ^ 2 ≤ (∑ i ∈ s, ∑ j ∈ t, A i j ^ 2) * ∑ j ∈ t, x j ^ 2`
- `sum_sq_mulVec_le_rowSum_mul_colSum`: `(s : Finset m) (t : Finset n) (A : m → n → ℝ) (x : n → ℝ) {R C : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i ∈ s, ∑ j ∈ t, |A i j| ≤ R) (hC : ∀ j ∈ t, ∑ i ∈ s, |A i j| ≤ C) : ∑ i ∈ s, (∑ j ∈ t, A i j * x j) ^ 2 ≤ R * C * ∑ j ∈ t, x j ^ 2`
- `quadForm_le_weighted`: `(t : Finset n) (M : n → n → ℝ) (x : n → ℝ) : ∑ j ∈ t, ∑ l ∈ t, x j * M j l * x l ≤ ∑ j ∈ t, ((∑ l ∈ t, |M j l|) + ∑ l ∈ t, |M l j|) / 2 * x j ^ 2`
- `quadForm_le`: `(t : Finset n) (M : n → n → ℝ) (x : n → ℝ) {R C : ℝ} (hR : ∀ j ∈ t, ∑ l ∈ t, |M j l| ≤ R) (hC : ∀ l ∈ t, ∑ j ∈ t, |M j l| ≤ C) : ∑ j ∈ t, ∑ l ∈ t, x j * M j l * x l ≤ (R + C) / 2 * ∑ j ∈ t, x j ^ 2`
- `sum_sq_mulVec_eq_quadForm`: `(s : Finset m) (t : Finset n) (A : m → n → ℝ) (x : n → ℝ) : ∑ i ∈ s, (∑ j ∈ t, A i j * x j) ^ 2 = ∑ j ∈ t, ∑ l ∈ t, x j * (∑ i ∈ s, A i j * A i l) * x l`
- `sum_sq_mulVec_le_of_gram`: `(s : Finset m) (t : Finset n) (A : m → n → ℝ) (x : n → ℝ) {L : ℝ} (hL : ∀ j ∈ t, ∑ l ∈ t, |∑ i ∈ s, A i j * A i l| ≤ L) : ∑ i ∈ s, (∑ j ∈ t, A i j * x j) ^ 2 ≤ L * ∑ j ∈ t, x j ^ 2`
- `quadForm_nonneg_of_diagDominant`: `[DecidableEq n] (t : Finset n) (G : n → n → ℝ) (hsymm : ∀ j l, G j l = G l j) (hdom : ∀ j ∈ t, ∑ l ∈ t.erase j, |G j l| ≤ G j j) (x : n → ℝ) : 0 ≤ ∑ j ∈ t, ∑ l ∈ t, x j * G j l * x l`
- `sum_sq_mul_le_frobenius`: `(s : Finset m) (t : Finset n) (r : Finset k) (A : m → n → ℝ) (B : n → k → ℝ) : ∑ i ∈ s, ∑ l ∈ r, (∑ j ∈ t, A i j * B j l) ^ 2 ≤ (∑ i ∈ s, ∑ j ∈ t, A i j ^ 2) * ∑ l ∈ r, ∑ j ∈ t, B j l ^ 2`
- `sum_sq_comp_le`: `{X Y Z : Type*} {F : Y → Z} {H : X → Y} {nx : X → ℝ} {ny : Y → ℝ} {nz : Z → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hF : ∀ y, nz (F y) ≤ a * ny y) (hH : ∀ x, ny (H x) ≤ b * nx x) (x : X) : nz (F (H x)) ≤ a * b * nx x`
- `sq_sub_le_two_mul_of_sum_sq_le`: `{s : Finset m} {y : m → ℝ} {i l : m} (hi : i ∈ s) (hl : l ∈ s) (hil : i ≠ l) {N : ℝ} (h : ∑ p ∈ s, y p ^ 2 ≤ N) : (y i - y l) ^ 2 ≤ 2 * N`
- `abs_le_sqrt_of_sum_sq_le`: `{s : Finset m} {y : m → ℝ} {i : m} (hi : i ∈ s) {N : ℝ} (h : ∑ p ∈ s, y p ^ 2 ≤ N) : |y i| ≤ Real.sqrt N`
- `sub_le_sqrt_of_sum_sq_le`: `{s : Finset m} {y : m → ℝ} {i l : m} (hi : i ∈ s) (hl : l ∈ s) (hil : i ≠ l) {N : ℝ} (h : ∑ p ∈ s, y p ^ 2 ≤ N) : y i - y l ≤ Real.sqrt (2 * N)`
- `sum_sq_add_le`: `(s : Finset m) (b e : m → ℝ) : ∑ i ∈ s, (b i + e i) ^ 2 ≤ (Real.sqrt (∑ i ∈ s, b i ^ 2) + Real.sqrt (∑ i ∈ s, e i ^ 2)) ^ 2`
- `sum_sq_add_le_of_le`: `(s : Finset m) (b e : m → ℝ) {β η N : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η) (hN : 0 ≤ N) (hb : ∑ i ∈ s, b i ^ 2 ≤ β ^ 2 * N) (he : ∑ i ∈ s, e i ^ 2 ≤ η ^ 2 * N) : ∑ i ∈ s, (b i + e i) ^ 2 ≤ (β + η) ^ 2 * N`
- `sum_add_mul`: `(t : Finset n) (b e x : n → ℝ) : ∑ j ∈ t, (b j + e j) * x j = ∑ j ∈ t, b j * x j + ∑ j ∈ t, e j * x j`
- `sub_le_of_split`: `{s : Finset m} {yb ye : m → ℝ} {i l : m} (hi : i ∈ s) (hl : l ∈ s) (hil : i ≠ l) {N : ℝ} (h : ∑ p ∈ s, ye p ^ 2 ≤ N) : (yb i + ye i) - (yb l + ye l) ≤ (yb i - yb l) + Real.sqrt (2 * N)`
- `quadForm_eq_of_ldl`: `(t : Finset n) (r : Finset k) (A : n → n → ℝ) (L : n → k → ℝ) (D : k → ℝ) (hA : ∀ j ∈ t, ∀ l ∈ t, A j l = ∑ q ∈ r, L j q * D q * L l q) (x : n → ℝ) : ∑ j ∈ t, ∑ l ∈ t, x j * A j l * x l = ∑ q ∈ r, D q * (∑ j ∈ t, L j q * x j) ^ 2`
- `quadForm_nonneg_of_ldl`: `(t : Finset n) (r : Finset k) (A : n → n → ℝ) (L : n → k → ℝ) (D : k → ℝ) (hA : ∀ j ∈ t, ∀ l ∈ t, A j l = ∑ q ∈ r, L j q * D q * L l q) (hD : ∀ q ∈ r, 0 ≤ D q) (x : n → ℝ) : 0 ≤ ∑ j ∈ t, ∑ l ∈ t, x j * A j l * x l`
- `sum_sq_mulVec_le_of_ldl`: `[DecidableEq n] (s : Finset m) (t : Finset n) (r : Finset k) (A : m → n → ℝ) (L : n → k → ℝ) (D : k → ℝ) {lam : ℝ} (hF : ∀ j ∈ t, ∀ l ∈ t, (if j = l then lam else 0) - ∑ i ∈ s, A i j * A i l = ∑ q ∈ r, L j q * D q * L l q) (hD : ∀ q ∈ r, 0 ≤ D q) (x : n → ℝ) : ∑ i ∈ s, (∑ j ∈ t, A i j * x j) ^ 2 ≤ lam * ∑ j ∈ t, x j ^ 2`

## `MechLib/OrderStatistics.lean`: The top two of exchangeable numbers

- `IsTopTwo` (definition): `(x : Fin n → ℝ) (i j : Fin n) : Prop`
- `isTopTwo_comp_perm`: `{x : Fin n → ℝ} (τ : Equiv.Perm (Fin n)) {i j : Fin n} : IsTopTwo (x ∘ τ) i j ↔ IsTopTwo x (τ i) (τ j)`
- `IsTopTwo.unique`: `{x : Fin n → ℝ} {i j k l : Fin n} (h : IsTopTwo x i j) (h' : IsTopTwo x k l) : i = k ∧ j = l`
- `exists_isTopTwo`: `{x : Fin n → ℝ} (hx : Function.Injective x) (hn : 2 ≤ n) : ∃ i j, IsTopTwo x i j`
- `measure_isTopTwo`: `{μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] (hperm : ∀ σ : Equiv.Perm (Fin n), μ.map (fun x => x ∘ σ) = μ) (hties : ∀ i j : Fin n, i ≠ j → μ {x | x i = x j} = 0) {i j : Fin n} (hij : i ≠ j) : μ {x | IsTopTwo x i j} = ((n * (n - 1) : ℕ) : ℝ≥0∞)⁻¹`
- `stdGaussianPi_tie_null`: `{i j : Fin n} (hij : i ≠ j) : (Measure.pi fun _ : Fin n => gaussianReal 0 1) {x | x i = x j} = 0`
- `stdGaussianPi_isTopTwo`: `{i j : Fin n} (hij : i ≠ j) : (Measure.pi fun _ : Fin n => gaussianReal 0 1) {x | IsTopTwo x i j} = ((n * (n - 1) : ℕ) : ℝ≥0∞)⁻¹`

## `MechLib/Pinsker.lean`: Pinsker's inequality for distributions on a finite set

- `three_mul_sq_div_le_mul_log_add_one_sub`: `{x : ℝ} (hx : 0 ≤ x) : 3 * (x - 1) ^ 2 / (2 * (x + 2)) ≤ x * log x + 1 - x`
- `three_mul_sq_div_le_mul_log`: `{p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : q = 0 → p = 0) : 3 / 2 * ((p - q) ^ 2 / (p + 2 * q)) ≤ p * log (p / q) - p + q`
- `kl` (definition): `(s : Finset ι) (p q : ι → ℝ) : ℝ`
- `tvDist` (definition): `(s : Finset ι) (p q : ι → ℝ) : ℝ`
- `sq_sum_abs_sub_le_two_mul_kl`: `(hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) (hpq : ∀ i ∈ s, q i = 0 → p i = 0) (hp1 : ∑ i ∈ s, p i = 1) (hq1 : ∑ i ∈ s, q i = 1) : (∑ i ∈ s, |p i - q i|) ^ 2 ≤ 2 * kl s p q`
- `two_mul_tvDist_sq_le_kl`: `(hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) (hpq : ∀ i ∈ s, q i = 0 → p i = 0) (hp1 : ∑ i ∈ s, p i = 1) (hq1 : ∑ i ∈ s, q i = 1) : 2 * tvDist s p q ^ 2 ≤ kl s p q`
- `kl_nonneg`: `(hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) (hpq : ∀ i ∈ s, q i = 0 → p i = 0) (hp1 : ∑ i ∈ s, p i = 1) (hq1 : ∑ i ∈ s, q i = 1) : 0 ≤ kl s p q`
- `abs_sum_sub_le_tvDist`: `{A : Finset ι} (hA : A ⊆ s) (h : ∑ i ∈ s, p i = ∑ i ∈ s, q i) : |∑ i ∈ A, p i - ∑ i ∈ A, q i| ≤ tvDist s p q`
- `abs_sum_sub_le_sqrt_kl`: `{A : Finset ι} (hA : A ⊆ s) (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) (hpq : ∀ i ∈ s, q i = 0 → p i = 0) (hp1 : ∑ i ∈ s, p i = 1) (hq1 : ∑ i ∈ s, q i = 1) : |∑ i ∈ A, p i - ∑ i ∈ A, q i| ≤ √(kl s p q / 2)`

## `MechLib/Poincare.lean`: The variance of a Lipschitz function of normal inputs (Poincaré)

- `lintegral_sq_sum_mul_stdGaussianPi`: `(c : ι → ℝ) : ∫⁻ y, ENNReal.ofReal ((∑ i, c i * y i) ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = ENNReal.ofReal (∑ i, c i ^ 2)`
- `lintegral_sq_fderiv_stdGaussianPi`: `[DecidableEq ι] (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ∫⁻ y, ENNReal.ofReal ((fderiv ℝ f x y) ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = ENNReal.ofReal (∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2)`
- `lintegral_comp_deriv_path_eq`: `{f : (ι → ℝ) → ℝ} (hdiff : ∀ᵐ x ∂(Measure.pi fun _ : ι => gaussianReal 0 1), DifferentiableAt ℝ f x) {G : ℝ → ℝ≥0∞} (hG : Measurable G) (θ : ℝ) : ∫⁻ p, G (deriv (fun θ => f (fun i => p.1 i * sin θ + p.2 i * cos θ)) θ) ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod (Measure.pi fun _ : ι => gaussianReal 0 1)) = ∫⁻ q, G (fderiv ℝ f q.1 q.2) ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod (Measure.pi fun _ : ι => gaussianReal 0 1))`
- `ofReal_sq_sub_le_path`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) (x y : ι → ℝ) : ENNReal.ofReal ((f x - f y) ^ 2) ≤ ENNReal.ofReal (π / 2) * ∫⁻ θ in Ioc 0 (π / 2), ENNReal.ofReal ((deriv (fun θ => f (fun i => x i * sin θ + y i * cos θ)) θ) ^ 2)`
- `variance_le_pi_sq_div_eight_mul_integral_sum_sq_fderiv`: `[DecidableEq ι] {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) : Var[f; Measure.pi fun _ : ι => gaussianReal 0 1] ≤ π ^ 2 / 8 * ∫ x, ∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1)`
- `variance_le_of_lipschitz`: `{f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * √(∑ i, (x i - y i) ^ 2)) : Var[f; Measure.pi fun _ : ι => gaussianReal 0 1] ≤ π ^ 2 * L ^ 2 / 8`

## `MechLib/Quadrature.lean`: Integrals bracketed bin by bin

- `mul_le_setLIntegral_of_le`: `{s : Set α} {g : α → ℝ≥0∞} {c : ℝ≥0∞} (hs : MeasurableSet s) (h : ∀ x ∈ s, c ≤ g x) : c * ν s ≤ ∫⁻ x in s, g x ∂ν`
- `setLIntegral_le_mul_of_le`: `{s : Set α} {g : α → ℝ≥0∞} {c : ℝ≥0∞} (hs : MeasurableSet s) (h : ∀ x ∈ s, g x ≤ c) : ∫⁻ x in s, g x ∂ν ≤ c * ν s`
- `setLIntegral_Ioc_eq_sum`: `(hq : Monotone q) (g : ℝ → ℝ≥0∞) (K : ℕ) : ∫⁻ x in Ioc (q 0) (q K), g x ∂μ = ∑ j ∈ range K, ∫⁻ x in Ioc (q j) (q (j + 1)), g x ∂μ`
- `sum_le_setLIntegral_Ioc_of_monotoneOn`: `(hq : Monotone q) {g : ℝ → ℝ≥0∞} {K : ℕ} (hg : MonotoneOn g (Icc (q 0) (q K))) : ∑ j ∈ range K, g (q j) * μ (Ioc (q j) (q (j + 1))) ≤ ∫⁻ x in Ioc (q 0) (q K), g x ∂μ`
- `setLIntegral_Ioc_le_sum_of_monotoneOn`: `(hq : Monotone q) {g : ℝ → ℝ≥0∞} {K : ℕ} (hg : MonotoneOn g (Icc (q 0) (q K))) : ∫⁻ x in Ioc (q 0) (q K), g x ∂μ ≤ ∑ j ∈ range K, g (q (j + 1)) * μ (Ioc (q j) (q (j + 1)))`
- `sum_le_setLIntegral_Ioc_of_antitoneOn`: `(hq : Monotone q) {g : ℝ → ℝ≥0∞} {K : ℕ} (hg : AntitoneOn g (Icc (q 0) (q K))) : ∑ j ∈ range K, g (q (j + 1)) * μ (Ioc (q j) (q (j + 1))) ≤ ∫⁻ x in Ioc (q 0) (q K), g x ∂μ`
- `setLIntegral_Ioc_le_sum_of_antitoneOn`: `(hq : Monotone q) {g : ℝ → ℝ≥0∞} {K : ℕ} (hg : AntitoneOn g (Icc (q 0) (q K))) : ∫⁻ x in Ioc (q 0) (q K), g x ∂μ ≤ ∑ j ∈ range K, g (q j) * μ (Ioc (q j) (q (j + 1)))`

## `MechLib/RandomProjection.lean`: Random projections (Johnson–Lindenstrauss)

- `stdGaussianMatrix_map_mulVec`: `{u : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) : (stdGaussianMatrix κ ι).map (fun G j => ∑ i, G j i * u i) = Measure.pi fun _ : κ => gaussianReal 0 1`
- `stdGaussianMatrix_real_le_sum_sq_mulVec_le`: `{x : ι → ℝ} (hx : x ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) : (stdGaussianMatrix κ ι).real {G | (Fintype.card κ : ℝ) * (1 + ε) * ∑ i, x i ^ 2 ≤ ∑ j, (∑ i, G j i * x i) ^ 2} ≤ (√((1 + ε) * rexp (-ε))) ^ Fintype.card κ`
- `stdGaussianMatrix_real_sum_sq_mulVec_le_le`: `{x : ι → ℝ} (hx : x ≠ 0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) : (stdGaussianMatrix κ ι).real {G | ∑ j, (∑ i, G j i * x i) ^ 2 ≤ (Fintype.card κ : ℝ) * (1 - ε) * ∑ i, x i ^ 2} ≤ (√((1 - ε) * rexp ε)) ^ Fintype.card κ`

## `MechLib/RankIntervals.lean`: Ranks and top values with values in given intervals: brackets by products

- `pi_above_ge`: `(ν : Measure ℝ) [SigmaFinite ν] (i : Fin n) (U : Finset (Fin n)) (hiU : i ∉ U) {A : Set ℝ} (hA : MeasurableSet A) {a b : ℝ} (hab : ∀ t ∈ A, a ≤ t ∧ t ≤ b) : ν (Ioi b) ^ U.card * ν (Iic a) ^ (n - 1 - U.card) * ν A ≤ Measure.pi (fun _ : Fin n => ν) {x | x i ∈ A ∧ ∀ j, j ≠ i → (x i < x j ↔ j ∈ U)}`
- `pi_above_le`: `(ν : Measure ℝ) [SigmaFinite ν] (i : Fin n) (U : Finset (Fin n)) (hiU : i ∉ U) {A : Set ℝ} (hA : MeasurableSet A) {a b : ℝ} (hab : ∀ t ∈ A, a ≤ t ∧ t ≤ b) : Measure.pi (fun _ : Fin n => ν) {x | x i ∈ A ∧ ∀ j, j ≠ i → (x i < x j ↔ j ∈ U)} ≤ ν (Ioi a) ^ U.card * ν (Iic b) ^ (n - 1 - U.card) * ν A`
- `pi_rankAbove_ge`: `(ν : Measure ℝ) [SigmaFinite ν] (i : Fin n) (r : ℕ) {A : Set ℝ} (hA : MeasurableSet A) {a b : ℝ} (hab : ∀ t ∈ A, a ≤ t ∧ t ≤ b) : (n - 1).choose r * (ν (Ioi b) ^ r * ν (Iic a) ^ (n - 1 - r) * ν A) ≤ Measure.pi (fun _ : Fin n => ν) {x | x i ∈ A ∧ rankAbove x i = r}`
- `pi_rankAbove_le`: `(ν : Measure ℝ) [SigmaFinite ν] (i : Fin n) (r : ℕ) {A : Set ℝ} (hA : MeasurableSet A) {a b : ℝ} (hab : ∀ t ∈ A, a ≤ t ∧ t ≤ b) : Measure.pi (fun _ : Fin n => ν) {x | x i ∈ A ∧ rankAbove x i = r} ≤ (n - 1).choose r * (ν (Ioi a) ^ r * ν (Iic b) ^ (n - 1 - r) * ν A)`
- `pi_top_box_eq`: `(ν : Measure ℝ) [SigmaFinite ν] (p : Fin k ↪ Fin n) (I : Fin k → Set ℝ) (J : Set ℝ) : Measure.pi (fun _ : Fin n => ν) {x | (∀ a, x (p a) ∈ I a) ∧ ∀ q, q ∉ range p → x q ∈ J} = (∏ a, ν (I a)) * ν J ^ (n - k)`
- `pi_top_ge`: `(ν : Measure ℝ) [SigmaFinite ν] (p : Fin k ↪ Fin n) (I : Fin k → Set ℝ) {c : ℝ} (hc : ∀ a, ∀ t ∈ I a, c ≤ t) : (∏ a, ν (I a)) * ν (Iio c) ^ (n - k) ≤ Measure.pi (fun _ : Fin n => ν) {x | (∀ a, x (p a) ∈ I a) ∧ ∀ q, q ∉ range p → ∀ a, x q < x (p a)}`
- `pi_top_le`: `(ν : Measure ℝ) [SigmaFinite ν] (p : Fin k ↪ Fin n) (I : Fin k → Set ℝ) (a₀ : Fin k) {d : ℝ} (hd : ∀ t ∈ I a₀, t ≤ d) : Measure.pi (fun _ : Fin n => ν) {x | (∀ a, x (p a) ∈ I a) ∧ ∀ q, q ∉ range p → ∀ a, x q < x (p a)} ≤ (∏ a, ν (I a)) * ν (Iio d) ^ (n - k)`

## `MechLib/ReLU.lean`: ReLU

- `relu` (definition): `(x : ℝ) : ℝ`
- `relu_def`: `(x : ℝ) : relu x = max x 0`
- `relu_eq_posPart`: `(x : ℝ) : relu x = x⁺`
- `relu_nonneg`: `(x : ℝ) : 0 ≤ relu x`
- `le_relu`: `(x : ℝ) : x ≤ relu x`
- `relu_of_nonneg`: `{x : ℝ} (h : 0 ≤ x) : relu x = x`
- `relu_of_nonpos`: `{x : ℝ} (h : x ≤ 0) : relu x = 0`
- `relu_zero`: `: relu 0 = 0`
- `relu_mono`: `: Monotone relu`
- `relu_le_relu`: `{x y : ℝ} (h : x ≤ y) : relu x ≤ relu y`
- `relu_le_of_le`: `{x u : ℝ} (hx : x ≤ u) (hu : 0 ≤ u) : relu x ≤ u`
- `relu_mem_Icc`: `{l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) : relu l ≤ relu x ∧ relu x ≤ relu u`
- `relu_eq_half`: `(x : ℝ) : relu x = (x + |x|) / 2`
- `abs_relu_sub_relu_le`: `(x y : ℝ) : |relu x - relu y| ≤ |x - y|`
- `relu_add_le`: `(x y : ℝ) : relu (x + y) ≤ relu x + relu y`
- `relu_mul_of_nonneg`: `{c : ℝ} (hc : 0 ≤ c) (x : ℝ) : relu (c * x) = c * relu x`
- `relu_sub_relu_neg`: `(x : ℝ) : relu x - relu (-x) = x`
- `relu_add_relu_neg`: `(x : ℝ) : relu x + relu (-x) = |x|`
- `mul_le_relu`: `{t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : ℝ) : t * x ≤ relu x`
- `relu_le_chord_of_nonpos_of_nonneg`: `{l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) (hl0 : l ≤ 0) (hu0 : 0 ≤ u) (hlu : l < u) : relu x ≤ u * (x - l) / (u - l)`
- `relu_le_chord`: `{l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) (hlu : l < u) : relu x ≤ relu l + (relu u - relu l) / (u - l) * (x - l)`

## `MechLib/Rearrange.lean`: Which arrangement makes a weighted average largest

- `sum_mul_swap_sub`: `[DecidableEq ι] {s : Finset ι} (p v : ι → ℝ) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) : ∑ k ∈ s, p k * v (Equiv.swap i j k) - ∑ k ∈ s, p k * v k = (p i - p j) * (v j - v i)`
- `sum_mul_le_sum_mul_swap`: `[DecidableEq ι] {s : Finset ι} {p v : ι → ℝ} {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hp : p j ≤ p i) (hv : v i ≤ v j) : ∑ k ∈ s, p k * v k ≤ ∑ k ∈ s, p k * v (Equiv.swap i j k)`
- `twoPointAverage_eq`: `{a b v₁ v₂ : ℝ} (hpos : 0 < a + b) : (a * v₁ + b * v₂) / (a + b) = v₂ + (v₁ - v₂) * (a / (a + b))`
- `twoPointAverage_le_of_shift`: `{a a' b b' v₁ v₂ : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b') (haa : a ≤ a') (hbb : b' ≤ b) (hpos : 0 < a + b) (hpos' : 0 < a' + b') (hv : v₂ ≤ v₁) : (a * v₁ + b * v₂) / (a + b) ≤ (a' * v₁ + b' * v₂) / (a' + b')`
- `sum_le_sum_of_threshold`: `{s A T : Finset ι} {p : ι → ℝ} {c : ℝ} (hA : A ⊆ s) (hcard : A.card = T.card) (hT : ∀ i ∈ T, c ≤ p i) (hout : ∀ j ∈ s, j ∉ T → p j ≤ c) : ∑ i ∈ A, p i ≤ ∑ i ∈ T, p i`
- `sum_ge_sum_of_threshold`: `{s A T : Finset ι} {p : ι → ℝ} {c : ℝ} (hA : A ⊆ s) (hcard : A.card = T.card) (hT : ∀ i ∈ T, p i ≤ c) (hout : ∀ j ∈ s, j ∉ T → c ≤ p j) : ∑ i ∈ T, p i ≤ ∑ i ∈ A, p i`
- `twoKindAverage_le_of_threshold`: `[DecidableEq ι] {s A T : Finset ι} {p : ι → ℝ} {c q₁ q₂ v₁ v₂ : ℝ} (hp : ∀ i ∈ s, 0 < p i) (hs : s.Nonempty) (hA : A ⊆ s) (hTs : T ⊆ s) (hcard : A.card = T.card) (hT : ∀ i ∈ T, c ≤ p i) (hout : ∀ j ∈ s, j ∉ T → p j ≤ c) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hv : v₂ ≤ v₁) : (q₁ * (∑ i ∈ A, p i) * v₁ + q₂ * (∑ i ∈ s \ A, p i) * v₂) / (q₁ * ∑ i ∈ A, p i + q₂ * ∑ i ∈ s \ A, p i) ≤ (q₁ * (∑ i ∈ T, p i) * v₁ + q₂ * (∑ i ∈ s \ T, p i) * v₂) / (q₁ * ∑ i ∈ T, p i + q₂ * ∑ i ∈ s \ T, p i)`

## `MechLib/Rotary.lean`: Rotary position embeddings (RoPE)

- `rot` (definition): `(α : ℝ) (u : ℝ × ℝ) : ℝ × ℝ`
- `dot2` (definition): `(u v : ℝ × ℝ) : ℝ`
- `rope` (definition): `(θ : ι → ℝ) (m : ℝ) (x : ι → ℝ × ℝ) (k : ι) : ℝ × ℝ`
- `pairDot` (definition): `(s : Finset ι) (x y : ι → ℝ × ℝ) : ℝ`
- `dot2_rot_rot`: `(α β : ℝ) (u v : ℝ × ℝ) : dot2 (rot α u) (rot β v) = dot2 (rot (α - β) u) v`
- `dot2_rot_self`: `(α : ℝ) (u : ℝ × ℝ) : dot2 (rot α u) (rot α u) = dot2 u u`
- `pairDot_rope`: `(s : Finset ι) (θ : ι → ℝ) (m n : ℝ) (q k : ι → ℝ × ℝ) : pairDot s (rope θ m q) (rope θ n k) = pairDot s (rope θ (m - n) q) k`
- `pairDot_rope_add`: `(s : Finset ι) (θ : ι → ℝ) (m n c : ℝ) (q k : ι → ℝ × ℝ) : pairDot s (rope θ (m + c) q) (rope θ (n + c) k) = pairDot s (rope θ m q) (rope θ n k)`
- `pairDot_rope_self`: `(s : Finset ι) (θ : ι → ℝ) (m : ℝ) (q : ι → ℝ × ℝ) : pairDot s (rope θ m q) (rope θ m q) = pairDot s q q`
- `pairDot_rope_same`: `(s : Finset ι) (θ : ι → ℝ) (m : ℝ) (q k : ι → ℝ × ℝ) : pairDot s (rope θ m q) (rope θ m k) = pairDot s q k`

## `MechLib/Rounding.lean`: Floating-point arithmetic: the standard error model

- `IsRounding` (definition): `(u η : ℝ) (r : ℝ → ℝ) : Prop`
- `flSumFrom` (definition): `(r : ℝ → ℝ) : ℝ → List ℝ → ℝ | a, [] => a | a, x :: xs => flSumFrom r (r (a + x)) xs`
- `flSum` (definition): `(r : ℝ → ℝ) (xs : List ℝ) : ℝ`
- `flSumFrom_nil`: `(r : ℝ → ℝ) (a : ℝ) : flSumFrom r a [] = a`
- `flSumFrom_cons`: `(r : ℝ → ℝ) (a x : ℝ) (xs : List ℝ) : flSumFrom r a (x :: xs) = flSumFrom r (r (a + x)) xs`
- `abs_flSumFrom_sub_le`: `{u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {r : ℝ → ℝ} (hr : IsRounding u η r) (xs : List ℝ) : ∀ T S e A : ℝ, |T - S| ≤ e → |S| ≤ A → |flSumFrom r T xs - (S + xs.sum)| ≤ (1 + u) ^ xs.length * e + ((1 + u) ^ xs.length - 1) * (A + (xs.map abs).sum) + xs.length * (1 + u) ^ xs.length * η`
- `abs_flSum_sub_le`: `{u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {r : ℝ → ℝ} (hr : IsRounding u η r) (xs : List ℝ) : |flSum r xs - xs.sum| ≤ ((1 + u) ^ xs.length - 1) * (xs.map abs).sum + xs.length * (1 + u) ^ xs.length * η`
- `abs_flSum_map_sub_le`: `{u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {r : ℝ → ℝ} (hr : IsRounding u η r) (ps : List ℝ) : |flSum r (ps.map r) - ps.sum| ≤ ((1 + u) ^ (ps.length + 1) - 1) * (ps.map abs).sum + 2 * ps.length * (1 + u) ^ ps.length * η`
- `one_add_pow_sub_one_le`: `{u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hnu : n * u < 1) : (1 + u) ^ n - 1 ≤ n * u / (1 - n * u)`

## `MechLib/RoundingOps.lean`: Floating-point errors of exp, tanh, square root, division, softmax and GELU

- `IsApprox` (definition): `(u η : ℝ) (g f : ℝ → ℝ) : Prop`
- `isApprox_comp`: `{u η : ℝ} {r : ℝ → ℝ} (hr : IsRounding u η r) (f : ℝ → ℝ) : IsApprox u η (r ∘ f) f`
- `abs_exp_sub_one_le`: `(d : ℝ) : |exp d - 1| ≤ exp |d| - 1`
- `abs_exp_sub_exp_le`: `(a a' : ℝ) : |exp a' - exp a| ≤ exp a * (exp |a' - a| - 1)`
- `abs_approx_exp_sub_le`: `{uₑ ηₑ : ℝ} {E : ℝ → ℝ} (hE : IsApprox uₑ ηₑ E exp) (hu : 0 ≤ uₑ) (a a' : ℝ) : |E a' - exp a| ≤ exp a * ((1 + uₑ) * exp |a' - a| - 1) + ηₑ`
- `abs_approx_exp_round_sub_le`: `{u η uₑ ηₑ : ℝ} {r E : ℝ → ℝ} (hr : IsRounding u η r) (hE : IsApprox uₑ ηₑ E exp) (hu : 0 ≤ uₑ) (a : ℝ) : |E (r a) - exp a| ≤ exp a * ((1 + uₑ) * exp (u * |a| + η) - 1) + ηₑ`
- `abs_tanh_sub_tanh_le`: `(a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b|`
- `abs_approx_tanh_sub_le`: `{uₜ ηₜ : ℝ} {T : ℝ → ℝ} (hT : IsApprox uₜ ηₜ T Real.tanh) (hu : 0 ≤ uₜ) (a a' : ℝ) : |T a' - Real.tanh a| ≤ uₜ + ηₜ + |a' - a|`
- `abs_div_sub_div_le`: `{x x' y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') : |x' / y' - x / y| ≤ (|x' - x| + |x / y| * |y' - y|) / y'`
- `abs_sqrt_sub_sqrt_le`: `{a a' : ℝ} (ha : 0 < a) (ha' : 0 ≤ a') : |√a' - √a| ≤ |a' - a| / √a`
- `abs_round_div_sub_le`: `{u η : ℝ} {r : ℝ → ℝ} (hr : IsRounding u η r) (hu : 0 ≤ u) {e e' S S' ε εS : ℝ} (he0 : 0 ≤ e) (heS : e ≤ S) (hS : 1 ≤ S) (hεS : εS < 1) (he : |e' - e| ≤ ε) (hSS : |S' - S| ≤ εS) : |r (e' / S') - e / S| ≤ (1 + u) * ((ε + εS) / (1 - εS)) + u + η`
- `abs_half_mul_one_add_sub_geluTanh_le`: `{x t' δ : ℝ} (ht : |t' - Real.tanh (√(2 / π) * (x + 0.044715 * x ^ 3))| ≤ δ) : |x / 2 * (1 + t') - geluTanh x| ≤ |x| * δ / 2`

## `MechLib/RowSpread.lean`: The spread of a row, through a product

- `abs_sub_le_of_spread`: `{u : J → ℝ} {D : ℝ} (h : ∀ i j, u i - u j ≤ D) (i j : J) : |u i - u j| ≤ D`
- `spread_le_two_mul_of_abs_le`: `{u : J → ℝ} {c : ℝ} (h : ∀ i, |u i| ≤ c) (i j : J) : u i - u j ≤ 2 * c`
- `sum_mul_sub_le_sum_abs_mul`: `(t : Finset K) (a : K → ℝ) (B : K → J → ℝ) (D : K → ℝ) (hD : ∀ k ∈ t, ∀ i j, B k i - B k j ≤ D k) (i j : J) : ∑ k ∈ t, a k * B k i - ∑ k ∈ t, a k * B k j ≤ ∑ k ∈ t, |a k| * D k`
- `sum_mul_sub_le_of_summary`: `(t : Finset K) (a H : K → ℝ) (B : K → J → ℝ) (D : K → ℝ) (hD : ∀ k ∈ t, ∀ i j, B k i - B k j ≤ D k) {S : ℝ} (i j : J) (hS : ∑ k ∈ t, H k * B k i - ∑ k ∈ t, H k * B k j ≤ S) : ∑ k ∈ t, a k * B k i - ∑ k ∈ t, a k * B k j ≤ S + ∑ k ∈ t, |a k - H k| * D k`
- `spread_mul`: `{R : Type*} (t : Finset K) (A : R → K → ℝ) (B : K → J → ℝ) (D : K → ℝ) {E : ℝ} (hD : ∀ k ∈ t, ∀ i j, B k i - B k j ≤ D k) (hE : ∀ r, ∑ k ∈ t, |A r k| * D k ≤ E) (r : R) (i j : J) : ∑ k ∈ t, A r k * B k i - ∑ k ∈ t, A r k * B k j ≤ E`
- `spread_add`: `{u v : J → ℝ} {D E : ℝ} (hu : ∀ i j, u i - u j ≤ D) (hv : ∀ i j, v i - v j ≤ E) (i j : J) : (u i + v i) - (u j + v j) ≤ D + E`
- `spread_smul`: `{u : J → ℝ} {D : ℝ} (hu : ∀ i j, u i - u j ≤ D) (c : ℝ) (i j : J) : c * u i - c * u j ≤ |c| * D`

## `MechLib/Sequential.lean`: Steps with a chance each, on independent inputs

- `prefixOf` (definition): `{n : ℕ} (x : Fin n → α) (t : ℕ) (ht : t ≤ n) : Fin t → α`
- `Steps` (definition): `(G : (t : ℕ) → (Fin t → α) → α → Prop) (n : ℕ) : Set (Fin n → α)`
- `measurableSet_steps`: `{G : (t : ℕ) → (Fin t → α) → α → Prop} (hG : ∀ t, MeasurableSet {z : (Fin t → α) × α | G t z.1 z.2}) (n : ℕ) : MeasurableSet (Steps G n)`
- `prod_le_pi_steps`: `(ν : Measure α) [IsProbabilityMeasure ν] {G : (t : ℕ) → (Fin t → α) → α → Prop} (hG : ∀ t, MeasurableSet {z : (Fin t → α) × α | G t z.1 z.2}) (p : ℕ → ℝ≥0∞) (hp : ∀ t (y : Fin t → α), y ∈ Steps G t → p t ≤ ν {a | G t y a}) (n : ℕ) : ∏ t ∈ range n, p t ≤ Measure.pi (fun _ : Fin n => ν) (Steps G n)`

## `MechLib/SimplicialCones.lean`: Probabilities of cones in three dimensions, from their rays

- `cross3` (definition): `(a b : Fin 3 → ℝ) : Fin 3 → ℝ`
- `det3` (definition): `(a b c : Fin 3 → ℝ) : ℝ`
- `openCone3` (definition): `(a b c : Fin 3 → ℝ) : Set (Fin 3 → ℝ)`
- `det3_eq`: `(a b c : Fin 3 → ℝ) : det3 a b c = a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) + a 2 * (b 0 * c 1 - b 1 * c 0)`
- `det3_rotate`: `(a b c : Fin 3 → ℝ) : det3 b c a = det3 a b c`
- `det3_swap`: `(a b c : Fin 3 → ℝ) : det3 a c b = -det3 a b c`
- `det3_self_left`: `(a b : Fin 3 → ℝ) : det3 a b a = 0`
- `det3_self_right`: `(a b : Fin 3 → ℝ) : det3 a b b = 0`
- `sum_cross3_mul`: `(a b y : Fin 3 → ℝ) : ∑ i, cross3 a b i * y i = det3 y a b`
- `det3_smul_eq`: `(a b c x : Fin 3 → ℝ) : det3 a b c • x = (∑ i, cross3 b c i * x i) • a + (∑ i, cross3 c a i * x i) • b + (∑ i, cross3 a b i * x i) • c`
- `det3_smul_eq_dual`: `(a b c f : Fin 3 → ℝ) : det3 a b c • f = (∑ i, f i * a i) • cross3 b c + (∑ i, f i * b i) • cross3 c a + (∑ i, f i * c i) • cross3 a b`
- `nonneg_of_mem_openCone3`: `(ha : 0 ≤ ∑ i, f i * a i) (hb : 0 ≤ ∑ i, f i * b i) (hc : 0 ≤ ∑ i, f i * c i) (hx : x ∈ openCone3 a b c) : 0 ≤ ∑ i, f i * x i`
- `pos_of_mem_openCone3`: `(hdet : det3 a b c ≠ 0) (hf : f ≠ 0) (ha : 0 ≤ ∑ i, f i * a i) (hb : 0 ≤ ∑ i, f i * b i) (hc : 0 ≤ ∑ i, f i * c i) (hx : x ∈ openCone3 a b c) : 0 < ∑ i, f i * x i`
- `openCone3_eq`: `(hdet : 0 < det3 a b c) : openCone3 a b c = {x | 0 < ∑ i, cross3 b c i * x i ∧ 0 < ∑ i, cross3 c a i * x i ∧ 0 < ∑ i, cross3 a b i * x i}`
- `cross3_ne_zero_of_det3`: `(hdet : det3 a b c ≠ 0) : cross3 b c ≠ 0 ∧ cross3 c a ≠ 0 ∧ cross3 a b ≠ 0`
- `measurableSet_openCone3`: `(hdet : 0 < det3 a b c) : MeasurableSet (openCone3 a b c)`
- `disjoint_openCone3`: `(hdet' : det3 a' b' c' ≠ 0) (hf : f ≠ 0) (h : 0 ≤ ∑ i, f i * a i ∧ 0 ≤ ∑ i, f i * b i ∧ 0 ≤ ∑ i, f i * c i) (h' : ∑ i, f i * a' i ≤ 0 ∧ ∑ i, f i * b' i ≤ 0 ∧ ∑ i, f i * c' i ≤ 0) : Disjoint (openCone3 a b c) (openCone3 a' b' c')`
- `pairwise_disjoint_fan`: `(o : Fin 3 → ℝ) (v : ℕ → Fin 3 → ℝ) (k : ℕ) (h : ∀ i j, i < j → j ≤ k → 0 < det3 o (v i) (v j)) : ((Finset.range k : Finset ℕ) : Set ℕ).PairwiseDisjoint fun i => openCone3 o (v i) (v (i + 1))`
- `stdGaussianPi_real_openCone3`: `(hdet : 0 < det3 a b c) : (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).real (openCone3 a b c) = 1 / 8 + (arcsin ((∑ i, cross3 b c i * cross3 c a i) / (√(∑ i, cross3 b c i ^ 2) * √(∑ i, cross3 c a i ^ 2))) + arcsin ((∑ i, cross3 b c i * cross3 a b i) / (√(∑ i, cross3 b c i ^ 2) * √(∑ i, cross3 a b i ^ 2))) + arcsin ((∑ i, cross3 c a i * cross3 a b i) / (√(∑ i, cross3 c a i ^ 2) * √(∑ i, cross3 a b i ^ 2)))) / (4 * π)`
- `le_stdGaussianPi_real_three_of_arcsinBound`: `{ι : Type*} [Fintype ι] {u v w : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) {m₁ m₂ m₃ : ℤ} {r₁ r₂ r₃ : ℝ} (h₁ : ArcsinBound (∑ i, u i * v i) (∑ i, u i ^ 2) (∑ i, v i ^ 2) m₁ r₁) (h₂ : ArcsinBound (∑ i, u i * w i) (∑ i, u i ^ 2) (∑ i, w i ^ 2) m₂ r₂) (h₃ : ArcsinBound (∑ i, v i * w i) (∑ i, v i ^ 2) (∑ i, w i ^ 2) m₃ r₃) : 1 / 8 + ((m₁ + m₂ + m₃ : ℤ) : ℝ) / 8 + (r₁ + r₂ + r₃) / (4 * π) ≤ (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i ∧ 0 < ∑ i, w i * x i}`
- `le_stdGaussianPi_real_openCone3`: `(hdet : 0 < det3 a b c) {m₁ m₂ m₃ : ℤ} {r₁ r₂ r₃ : ℝ} (h₁ : ArcsinBound (∑ i, cross3 b c i * cross3 c a i) (∑ i, cross3 b c i ^ 2) (∑ i, cross3 c a i ^ 2) m₁ r₁) (h₂ : ArcsinBound (∑ i, cross3 b c i * cross3 a b i) (∑ i, cross3 b c i ^ 2) (∑ i, cross3 a b i ^ 2) m₂ r₂) (h₃ : ArcsinBound (∑ i, cross3 c a i * cross3 a b i) (∑ i, cross3 c a i ^ 2) (∑ i, cross3 a b i ^ 2) m₃ r₃) : 1 / 8 + ((m₁ + m₂ + m₃ : ℤ) : ℝ) / 8 + (r₁ + r₂ + r₃) / (4 * π) ≤ (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).real (openCone3 a b c)`
- `le_stdGaussianPi_real_openCone3_rat`: `(hdet : 0 < det3 a b c) {m₁ m₂ m₃ : ℤ} {r₁ r₂ r₃ : ℝ} (h₁ : ArcsinBound (∑ i, cross3 b c i * cross3 c a i) (∑ i, cross3 b c i ^ 2) (∑ i, cross3 c a i ^ 2) m₁ r₁) (h₂ : ArcsinBound (∑ i, cross3 b c i * cross3 a b i) (∑ i, cross3 b c i ^ 2) (∑ i, cross3 a b i ^ 2) m₂ r₂) (h₃ : ArcsinBound (∑ i, cross3 c a i * cross3 a b i) (∑ i, cross3 c a i ^ 2) (∑ i, cross3 a b i ^ 2) m₃ r₃) : 1 / 8 + ((m₁ + m₂ + m₃ : ℤ) : ℝ) / 8 + (r₁ + r₂ + r₃) / (4 * (if 0 ≤ r₁ + r₂ + r₃ then (3.141593 : ℝ) else 3.141592)) ≤ (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).real (openCone3 a b c)`
- `sum_le_stdGaussianPi_real_of_openCone3`: `{κ : Type*} {s : Finset κ} {a b c : κ → Fin 3 → ℝ} {S : Set (Fin 3 → ℝ)} (hdet : ∀ k ∈ s, 0 < det3 (a k) (b k) (c k)) (hd : (s : Set κ).PairwiseDisjoint fun k => openCone3 (a k) (b k) (c k)) (hS : ∀ k ∈ s, openCone3 (a k) (b k) (c k) ⊆ S) : ∑ k ∈ s, (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).real (openCone3 (a k) (b k) (c k)) ≤ (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).real S`

## `MechLib/Softmax.lean`: Softmax

- `softmax` (definition): `(s : Finset ι) (z : ι → ℝ) (i : ι) : ℝ`
- `softmax_def`: `(s : Finset ι) (z : ι → ℝ) (i : ι) : softmax s z i = Real.exp (z i) / ∑ j ∈ s, Real.exp (z j)`
- `sum_exp_pos`: `(hs : s.Nonempty) : 0 < ∑ j ∈ s, Real.exp (z j)`
- `sum_exp_nonneg`: `: 0 ≤ ∑ j ∈ s, Real.exp (z j)`
- `exp_le_sum_exp`: `(hi : i ∈ s) : Real.exp (z i) ≤ ∑ j ∈ s, Real.exp (z j)`
- `softmax_nonneg`: `: 0 ≤ softmax s z i`
- `softmax_pos`: `(hs : s.Nonempty) : 0 < softmax s z i`
- `softmax_le_one`: `(hi : i ∈ s) : softmax s z i ≤ 1`
- `sum_softmax`: `(hs : s.Nonempty) : ∑ i ∈ s, softmax s z i = 1`
- `softmax_add_const`: `(c : ℝ) : softmax s (fun k => z k + c) i = softmax s z i`
- `softmax_div_softmax`: `(hs : s.Nonempty) : softmax s z i / softmax s z j = Real.exp (z i - z j)`
- `softmax_le_softmax`: `(h : z i ≤ z j) : softmax s z i ≤ softmax s z j`
- `softmax_ge_of_mul_le`: `(hs : s.Nonempty) {p : ℝ} (h : p * ∑ j ∈ s, Real.exp (z j) ≤ Real.exp (z i)) : p ≤ softmax s z i`
- `softmax_le_of_le_mul`: `(hs : s.Nonempty) {p : ℝ} (h : Real.exp (z i) ≤ p * ∑ j ∈ s, Real.exp (z j)) : softmax s z i ≤ p`
- `sum_exp_le_of_gap`: `(hi : i ∈ s) {g : ℝ} (hg : ∀ j ∈ s, j ≠ i → z j ≤ z i - g) : ∑ j ∈ s, Real.exp (z j) ≤ Real.exp (z i) * (1 + ((s.card : ℝ) - 1) * Real.exp (-g))`
- `softmax_ge_of_gap`: `(hi : i ∈ s) {g : ℝ} (hg : ∀ j ∈ s, j ≠ i → z j ≤ z i - g) : 1 / (1 + ((s.card : ℝ) - 1) * Real.exp (-g)) ≤ softmax s z i`
- `softmax_le_exp_neg_gap`: `(hi : i ∈ s) {g : ℝ} (h : z j ≤ z i - g) : softmax s z j ≤ Real.exp (-g)`
- `softmaxAverage_le`: `(hs : s.Nonempty) {M : ℝ} (hv : ∀ i ∈ s, v i ≤ M) : ∑ i ∈ s, softmax s z i * v i ≤ M`
- `le_softmaxAverage`: `(hs : s.Nonempty) {m : ℝ} (hv : ∀ i ∈ s, m ≤ v i) : m ≤ ∑ i ∈ s, softmax s z i * v i`
- `softmaxAverage_ge_of_gap`: `(hi : i ∈ s) {g a b : ℝ} (hg : ∀ j ∈ s, j ≠ i → z j ≤ z i - g) (hab : b ≤ a) (ha : a ≤ v i) (hb : ∀ k ∈ s, b ≤ v k) : 1 / (1 + ((s.card : ℝ) - 1) * Real.exp (-g)) * a + (1 - 1 / (1 + ((s.card : ℝ) - 1) * Real.exp (-g))) * b ≤ ∑ k ∈ s, softmax s z k * v k`
- `logSumExp` (definition): `(s : Finset ι) (z : ι → ℝ) : ℝ`
- `le_logSumExp`: `(hi : i ∈ s) : z i ≤ logSumExp s z`
- `logSumExp_le`: `(hs : s.Nonempty) {M : ℝ} (hz : ∀ j ∈ s, z j ≤ M) : logSumExp s z ≤ M + Real.log s.card`
- `softmax_eq_exp_sub_logSumExp`: `(hs : s.Nonempty) : softmax s z i = Real.exp (z i - logSumExp s z)`
- `softmax_le_exp_mul_softmax`: `{z' : ι → ℝ} {δ : ℝ} (hs : s.Nonempty) (hz : ∀ j ∈ s, |z' j - z j| ≤ δ) (hi : i ∈ s) : softmax s z' i ≤ Real.exp (2 * δ) * softmax s z i`
- `exp_neg_mul_softmax_le`: `{z' : ι → ℝ} {δ : ℝ} (hs : s.Nonempty) (hz : ∀ j ∈ s, |z' j - z j| ≤ δ) (hi : i ∈ s) : Real.exp (-(2 * δ)) * softmax s z i ≤ softmax s z' i`
- `sum_abs_softmax_sub_le`: `{z' : ι → ℝ} {δ : ℝ} (hs : s.Nonempty) (hz : ∀ j ∈ s, |z' j - z j| ≤ δ) : ∑ i ∈ s, |softmax s z' i - softmax s z i| ≤ Real.exp (2 * δ) - 1`
- `abs_softmaxAverage_sub_le`: `{z' v' : ι → ℝ} {δ η V : ℝ} (hs : s.Nonempty) (hz : ∀ j ∈ s, |z' j - z j| ≤ δ) (hv : ∀ j ∈ s, |v' j - v j| ≤ η) (hV : ∀ j ∈ s, |v j| ≤ V) : |∑ j ∈ s, softmax s z' j * v' j - ∑ j ∈ s, softmax s z j * v j| ≤ (Real.exp (2 * δ) - 1) * V + η`

## `MechLib/SortedLaw.lean`: The law of the sorted values

- `sorted_le_iff_le_card`: `(x : Fin n → ℝ) (k : Fin n) (t : ℝ) : sorted x k ≤ t ↔ k.val + 1 ≤ (univ.filter fun i => x i ≤ t).card`
- `pi_sorted_le_eq`: `(ν : Measure ℝ) [SigmaFinite ν] (k : Fin n) (t : ℝ) : Measure.pi (fun _ : Fin n => ν) {x | sorted x k ≤ t} = ∑ j ∈ Finset.Ioc k.val n, n.choose j * (ν (Iic t) ^ j * ν (Ioi t) ^ (n - j))`
- `stdGaussianPi_real_sorted_le_eq`: `(k : Fin n) (t : ℝ) : (Measure.pi fun _ : Fin n => gaussianReal 0 1).real {x | sorted x k ≤ t} = ∑ j ∈ Finset.Ioc k.val n, n.choose j * (normalCdf t ^ j * (1 - normalCdf t) ^ (n - j))`

## `MechLib/SortedValues.lean`: Sorted values move no more than the values

- `sorted` (definition): `(x : Fin n → ℝ) : Fin n → ℝ`
- `sorted_monotone`: `(x : Fin n → ℝ) : Monotone (sorted x)`
- `sorted_le_of_le_card`: `{x : Fin n → ℝ} {k : Fin n} {c : ℝ} (h : k.val + 1 ≤ (univ.filter fun i => x i ≤ c).card) : sorted x k ≤ c`
- `le_sorted_of_le_card`: `{x : Fin n → ℝ} {k : Fin n} {c : ℝ} (h : n - k.val ≤ (univ.filter fun i => c ≤ x i).card) : c ≤ sorted x k`
- `le_card_le_sorted`: `(x : Fin n → ℝ) (k : Fin n) : k.val + 1 ≤ (univ.filter fun i => x i ≤ sorted x k).card`
- `le_card_sorted_le`: `(x : Fin n → ℝ) (k : Fin n) : n - k.val ≤ (univ.filter fun i => sorted x k ≤ x i).card`
- `abs_sorted_sub_le`: `{x y : Fin n → ℝ} {ε : ℝ} (h : ∀ i, |x i - y i| ≤ ε) (k : Fin n) : |sorted x k - sorted y k| ≤ ε`

## `MechLib/StateSets.lean`: Sets of states through a stack of layers

- `stack_mem_of_forall`: `{X : Type*} {f : ℕ → X → X} {S : ℕ → Set X} {m : ℕ} (hf : ∀ k < m, ∀ a ∈ S k, f k a ∈ S (k + 1)) {x : X} (hx : x ∈ S 0) : stack f m x ∈ S m`
- `relu_affine_mem_Icc`: `{κ : Type*} {s : Finset κ} {W l u a : κ → ℝ} (c : ℝ) (hl : ∀ j ∈ s, l j ≤ a j) (hu : ∀ j ∈ s, a j ≤ u j) : relu (∑ j ∈ s, (max (W j) 0 * l j + min (W j) 0 * u j) + c) ≤ relu (∑ j ∈ s, W j * a j + c) ∧ relu (∑ j ∈ s, W j * a j + c) ≤ relu (∑ j ∈ s, (max (W j) 0 * u j + min (W j) 0 * l j) + c)`
- `mul_le_relu_le_add`: `{l u z : ℝ} (hl : l ≤ z) (hu : z ≤ u) (hl0 : l < 0) (hu0 : 0 < u) : u / (u - l) * z ≤ relu z ∧ relu z ≤ u / (u - l) * z + -(u / (u - l) * l)`
- `exists_relu_eq_zonotope`: `{l u z : ℝ} (hl : l ≤ z) (hu : z ≤ u) (hl0 : l < 0) (hu0 : 0 < u) : ∃ e : ℝ, |e| ≤ 1 ∧ relu z = u / (u - l) * z + -(u / (u - l) * l) / 2 + e * (-(u / (u - l) * l) / 2)`

## `MechLib/Symmetry.lean`: Symmetry and counting

- `forall_of_forall_monotone`: `{α : Type*} [LinearOrder α] {n : ℕ} {P : (Fin n → α) → Prop} (hinv : ∀ (x : Fin n → α) (σ : Equiv.Perm (Fin n)), P (x ∘ σ) → P x) (hsorted : ∀ x : Fin n → α, Monotone x → P x) (x : Fin n → α) : P x`
- `eq_apply_sorted`: `{α β : Type*} [LinearOrder α] {n : ℕ} {f : (Fin n → α) → β} (hinv : ∀ (x : Fin n → α) (σ : Equiv.Perm (Fin n)), f (x ∘ σ) = f x) (x : Fin n → α) : f x = f (x ∘ Tuple.sort x)`
- `apply_eq_of_invariant`: `{X β : Type*} {f : X → β} {g : X → X} (h : ∀ x, f (g x) = f x) (x : X) : f (g x) = f x`
- `card_filter_eq_card_sub`: `{α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] : (s.filter P).card = s.card - (s.filter fun a => ¬P a).card`
- `sum_card_le_card_filter`: `{α κ : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] (K : Finset κ) (T : κ → Finset α) (hdisj : (K : Set κ).PairwiseDisjoint T) (hsub : ∀ k ∈ K, T k ⊆ s) (hP : ∀ k ∈ K, ∀ a ∈ T k, P a) : ∑ k ∈ K, (T k).card ≤ (s.filter P).card`
- `card_filter_eq_sum_card_image`: `[Fintype X] (f : κ → X → X) (P : X → Prop) [DecidablePred P] (hP : ∀ k x, P (f k x) ↔ P x) (R : Finset X) (hR : ∀ x, ∃! r, r ∈ R ∧ ∃ k, f k r = x) : (Finset.univ.filter P).card = ∑ r ∈ R.filter P, (Finset.univ.image fun k => f k r).card`
- `sum_card_image_le_card_filter`: `[Fintype X] (f : κ → X → X) (P : X → Prop) [DecidablePred P] (hP : ∀ k x, P x → P (f k x)) (R : Finset X) (hR : ∀ r ∈ R, ∀ r' ∈ R, ∀ k k', f k r = f k' r' → r = r') (hRP : ∀ r ∈ R, P r) : ∑ r ∈ R, (Finset.univ.image fun k => f k r).card ≤ (Finset.univ.filter P).card`
- `card_image_eq_card_of_injective`: `(f : κ → X → X) (r : X) (h : Function.Injective fun k => f k r) : (Finset.univ.image fun k => f k r).card = Fintype.card κ`

## `MechLib/ThresholdCounts.lean`: How many coordinates satisfy a condition: the binomial law

- `setOf_forall_iff_mem_eq_pi`: `[DecidableEq ι] (P : α → Prop) (T : Finset ι) : {x : ι → α | ∀ i, P (x i) ↔ i ∈ T} = Set.pi univ (fun i => if i ∈ T then {a | P a} else {a | P a}ᶜ)`
- `measurableSet_forall_iff_mem`: `[Countable ι] {P : α → Prop} (hP : MeasurableSet {a | P a}) (T : Finset ι) : MeasurableSet {x : ι → α | ∀ i, P (x i) ↔ i ∈ T}`
- `pi_forall_iff_mem_eq`: `[SigmaFinite ν] (P : α → Prop) (T : Finset ι) : Measure.pi (fun _ : ι => ν) {x : ι → α | ∀ i, P (x i) ↔ i ∈ T} = ν {a | P a} ^ T.card * ν {a | P a}ᶜ ^ (Fintype.card ι - T.card)`
- `setOf_card_filter_eq_biUnion`: `(P : α → Prop) [DecidablePred P] (k : ℕ) : {x : ι → α | (univ.filter fun i => P (x i)).card = k} = ⋃ T ∈ powersetCard k (univ : Finset ι), {x : ι → α | ∀ i, P (x i) ↔ i ∈ T}`
- `measurableSet_card_filter_eq`: `{P : α → Prop} [DecidablePred P] (hP : MeasurableSet {a | P a}) (k : ℕ) : MeasurableSet {x : ι → α | (univ.filter fun i => P (x i)).card = k}`
- `pi_card_filter_eq`: `[SigmaFinite ν] {P : α → Prop} [DecidablePred P] (hP : MeasurableSet {a | P a}) (k : ℕ) : Measure.pi (fun _ : ι => ν) {x : ι → α | (univ.filter fun i => P (x i)).card = k} = (Fintype.card ι).choose k * (ν {a | P a} ^ k * ν {a | P a}ᶜ ^ (Fintype.card ι - k))`
- `pi_card_filter_le_eq`: `[SigmaFinite ν] {P : α → Prop} [DecidablePred P] (hP : MeasurableSet {a | P a}) (k : ℕ) : Measure.pi (fun _ : ι => ν) {x : ι → α | (univ.filter fun i => P (x i)).card ≤ k} = ∑ j ∈ range (k + 1), (Fintype.card ι).choose j * (ν {a | P a} ^ j * ν {a | P a}ᶜ ^ (Fintype.card ι - j))`
- `pi_card_filter_lt_eq`: `(ν : Measure ℝ) [SigmaFinite ν] (t : ℝ) (k : ℕ) : Measure.pi (fun _ : ι => ν) {x : ι → ℝ | (univ.filter fun i => t < x i).card = k} = (Fintype.card ι).choose k * (ν (Ioi t) ^ k * ν (Iic t) ^ (Fintype.card ι - k))`
- `gaussianReal_Ioi`: `(t : ℝ) : gaussianReal 0 1 (Ioi t) = ENNReal.ofReal (1 - normalCdf t)`
- `stdGaussianPi_card_filter_lt_eq`: `(t : ℝ) (k : ℕ) : (Measure.pi fun _ : ι => gaussianReal 0 1) {x : ι → ℝ | (univ.filter fun i => t < x i).card = k} = (Fintype.card ι).choose k * (ENNReal.ofReal (1 - normalCdf t) ^ k * ENNReal.ofReal (normalCdf t) ^ (Fintype.card ι - k))`

## `MechLib/TopValues.lean`: The top values and the ranks of exchangeable coordinates

- `IsTopValues` (definition): `(x : Fin n → ℝ) (p : Fin k ↪ Fin n) : Prop`
- `isTopValues_comp_perm`: `{x : Fin n → ℝ} (τ : Equiv.Perm (Fin n)) {p : Fin k ↪ Fin n} : IsTopValues (x ∘ τ) p ↔ IsTopValues x (p.trans τ.toEmbedding)`
- `measurableSet_isTopValues`: `(p : Fin k ↪ Fin n) : MeasurableSet {x : Fin n → ℝ | IsTopValues x p}`
- `IsTopValues.unique`: `{x : Fin n → ℝ} {p p' : Fin k ↪ Fin n} (h : IsTopValues x p) (h' : IsTopValues x p') : p = p'`
- `exists_isTopValues`: `{x : Fin n → ℝ} (hx : Function.Injective x) (hk : k ≤ n) : ∃ p : Fin k ↪ Fin n, IsTopValues x p`
- `measure_isTopValues`: `{μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] (hperm : ∀ σ : Equiv.Perm (Fin n), μ.map (fun x => x ∘ σ) = μ) (hties : ∀ i j : Fin n, i ≠ j → μ {x | x i = x j} = 0) (p : Fin k ↪ Fin n) : μ {x | IsTopValues x p} = ((n.descFactorial k : ℕ) : ℝ≥0∞)⁻¹`
- `stdGaussianPi_isTopValues`: `(p : Fin k ↪ Fin n) : (Measure.pi fun _ : Fin n => gaussianReal 0 1) {x | IsTopValues x p} = ((n.descFactorial k : ℕ) : ℝ≥0∞)⁻¹`
- `measurableSet_strictAnti`: `: MeasurableSet {y : Fin k → ℝ | StrictAnti y}`
- `pi_isTopValues_lintegral`: `(ν : Measure ℝ) [SigmaFinite ν] (p : Fin k ↪ Fin n) {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) {B : Fin n → Set ℝ} (hB : ∀ q, MeasurableSet (B q)) : Measure.pi (fun _ : Fin n => ν) {x | IsTopValues x p ∧ (fun a => x (p a)) ∈ A ∧ ∀ q, q ∉ range p → x q ∈ B q} = ∫⁻ y in A ∩ {y | StrictAnti y}, ∏ q : {q // q ∉ range p}, ν (B q ∩ {t | ∀ a, t < y a}) ∂(Measure.pi fun _ : Fin k => ν)`
- `rankAbove` (definition): `(x : Fin n → ℝ) (i : Fin n) : ℕ`
- `rankAbove_comp_perm`: `(σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) : rankAbove (x ∘ σ) i = rankAbove x (σ i)`
- `rankAbove_lt`: `(x : Fin n → ℝ) (i : Fin n) : rankAbove x i < n`
- `rankAbove_injective`: `{x : Fin n → ℝ} (hx : Function.Injective x) : Function.Injective (rankAbove x)`
- `exists_rankAbove_eq`: `{x : Fin n → ℝ} (hx : Function.Injective x) {r : ℕ} (hr : r < n) : ∃ i, rankAbove x i = r`
- `measure_rankAbove_eq`: `{μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] (hperm : ∀ σ : Equiv.Perm (Fin n), μ.map (fun x => x ∘ σ) = μ) (hties : ∀ i j : Fin n, i ≠ j → μ {x | x i = x j} = 0) (i : Fin n) {r : ℕ} (hr : r < n) : μ {x | rankAbove x i = r} = (n : ℝ≥0∞)⁻¹`
- `pi_above_eq_lintegral`: `(ν : Measure ℝ) [SigmaFinite ν] (i : Fin n) (U : Finset (Fin n)) (hiU : i ∉ U) {A : Set ℝ} (hA : MeasurableSet A) : Measure.pi (fun _ : Fin n => ν) {x | x i ∈ A ∧ ∀ j, j ≠ i → (x i < x j ↔ j ∈ U)} = ∫⁻ t in A, ν (Ioi t) ^ U.card * ν (Iic t) ^ (n - 1 - U.card) ∂ν`
- `pi_rankAbove_eq_lintegral`: `(ν : Measure ℝ) [SigmaFinite ν] (i : Fin n) (r : ℕ) {A : Set ℝ} (hA : MeasurableSet A) : Measure.pi (fun _ : Fin n => ν) {x | x i ∈ A ∧ rankAbove x i = r} = (n - 1).choose r * ∫⁻ t in A, ν (Ioi t) ^ r * ν (Iic t) ^ (n - 1 - r) ∂ν`

## `MechLib/TrigBounds.lean`: Rational brackets for arcsin, sine, cosine and √(2π)

- `cos_le_one_sub_sq_div_two_add`: `(x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24`
- `sin_le_sub_cube_add`: `(hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120`
- `le_arcsin_of_poly_le`: `{r x : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 / 2) (hx1 : x ≤ 1) (h : r - r ^ 3 / 6 + r ^ 5 / 120 ≤ x) : r ≤ arcsin x`
- `arcsin_le_of_le_poly`: `{r x : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 / 2) (hx1 : -1 ≤ x) (h : x ≤ r - r ^ 3 / 6) : arcsin x ≤ r`
- `sqrt_two_pi_bounds`: `: (2.5066 : ℝ) < √(2 * π) ∧ √(2 * π) < 2.5067`
- `le_cos_iff_mem_Icc_arccos`: `{c θ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hθ : θ ∈ Ioo (-π) π) : c ≤ cos θ ↔ θ ∈ Icc (-arccos c) (arccos c)`
- `ArcsinCert` (definition): `(d p q s : ℝ) : Prop`
- `le_arcsin_of_cert`: `{d p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (hcs : d ^ 2 ≤ p * q) (h : ArcsinCert d p q s) : s ≤ arcsin (d / (√p * √q))`
- `le_arcsin_corr_of_cert`: `{u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) {s : ℝ} (h : ArcsinCert (∑ i, u i * v i) (∑ i, u i ^ 2) (∑ i, v i ^ 2) s) : s ≤ arcsin ((∑ i, u i * v i) / (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2)))`
- `div_four_pi_ge`: `(S : ℝ) : S / (4 * (if 0 ≤ S then (3.141593 : ℝ) else 3.141592)) ≤ S / (4 * π)`

## `MechLib/TrigTaylor.lean`: Taylor brackets for sine and cosine, and arcsine bounds on all of `[-1, 1]`

- `sinTaylor` (definition): `(n : ℕ) (x : ℝ) : ℝ`
- `cosTaylor` (definition): `(n : ℕ) (x : ℝ) : ℝ`
- `sinTaylor_two_mul_le_sin`: `(h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) : sinTaylor (2 * k) x ≤ sin x`
- `sin_le_sinTaylor_two_mul_add_one`: `(h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) : sin x ≤ sinTaylor (2 * k + 1) x`
- `cosTaylor_two_mul_le_cos`: `(h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) : cosTaylor (2 * k) x ≤ cos x`
- `cos_le_cosTaylor_two_mul_add_one`: `(h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) : cos x ≤ cosTaylor (2 * k + 1) x`
- `sinTaylor_five`: `(x : ℝ) : sinTaylor 5 x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880`
- `sinTaylor_six`: `(x : ℝ) : sinTaylor 6 x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800`
- `cosTaylor_five`: `(x : ℝ) : cosTaylor 5 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320`
- `cosTaylor_six`: `(x : ℝ) : cosTaylor 6 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800`
- `ArcsinBound` (definition): `(d p q : ℝ) (m : ℤ) (r : ℝ) : Prop`
- `le_arcsin_of_arcsinBound`: `{d p q : ℝ} {m : ℤ} {r : ℝ} (hp : 0 < p) (hq : 0 < q) (hcs : d ^ 2 ≤ p * q) (h : ArcsinBound d p q m r) : m * (π / 2) + r ≤ arcsin (d / (√p * √q))`
- `le_arcsin_corr_of_arcsinBound`: `{ι : Type*} [Fintype ι] {u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) {m : ℤ} {r : ℝ} (h : ArcsinBound (∑ i, u i * v i) (∑ i, u i ^ 2) (∑ i, v i ^ 2) m r) : m * (π / 2) + r ≤ arcsin ((∑ i, u i * v i) / (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2)))`

## `MechLib/WedgeMoments.lean`: Second moments on sectors of the plane

- `lintegral_sq_gaussianReal`: `: ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(gaussianReal 0 1) = 1`
- `integral_sq_cos_sin`: `(w₁ w₂ a b : ℝ) : ∫ θ in a..b, (w₁ * cos θ + w₂ * sin θ) ^ 2 = (w₁ ^ 2 + w₂ ^ 2) * (b - a) / 2 + (w₁ ^ 2 - w₂ ^ 2) * (sin b * cos b - sin a * cos a) / 2 + w₁ * w₂ * (sin b ^ 2 - sin a ^ 2)`
- `setLIntegral_Ioo_sq_cos_sin`: `(w₁ w₂ : ℝ) {a b : ℝ} (hab : a ≤ b) : ∫⁻ θ in Ioo a b, ENNReal.ofReal ((w₁ * cos θ + w₂ * sin θ) ^ 2) = ENNReal.ofReal ((w₁ ^ 2 + w₂ ^ 2) * (b - a) / 2 + (w₁ ^ 2 - w₂ ^ 2) * (sin b * cos b - sin a * cos a) / 2 + w₁ * w₂ * (sin b ^ 2 - sin a ^ 2))`
- `lintegral_sq_prod_cone`: `{S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {I : Set ℝ} (hI : MeasurableSet I) (h : ∀ r : ℝ, 0 < r → ∀ θ ∈ Ioo (-π) π, ((r * cos θ, r * sin θ) ∈ S ↔ θ ∈ I)) (w₁ w₂ : ℝ) : ∫⁻ p in S, ENNReal.ofReal ((w₁ * p.1 + w₂ * p.2) ^ 2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = (∫⁻ θ in I ∩ Ioo (-π) π, ENNReal.ofReal ((w₁ * cos θ + w₂ * sin θ) ^ 2)) / ENNReal.ofReal π`
- `lintegral_sq_prod_sector`: `{S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {θ₁ θ₂ : ℝ} (h1 : -π ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ ≤ π) (h : ∀ r : ℝ, 0 < r → ∀ θ ∈ Ioo (-π) π, ((r * cos θ, r * sin θ) ∈ S ↔ θ ∈ Ioo θ₁ θ₂)) (w₁ w₂ : ℝ) : ∫⁻ p in S, ENNReal.ofReal ((w₁ * p.1 + w₂ * p.2) ^ 2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = ENNReal.ofReal (((w₁ ^ 2 + w₂ ^ 2) * (θ₂ - θ₁) / 2 + (w₁ ^ 2 - w₂ ^ 2) * (sin θ₂ * cos θ₂ - sin θ₁ * cos θ₁) / 2 + w₁ * w₂ * (sin θ₂ ^ 2 - sin θ₁ ^ 2)) / π)`
- `lintegral_sq_prod_wedge`: `{α : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ π) (w₁ w₂ : ℝ) : ∫⁻ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < cos α * p.1 + sin α * p.2}, ENNReal.ofReal ((w₁ * p.1 + w₂ * p.2) ^ 2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = ENNReal.ofReal (((w₁ ^ 2 + w₂ ^ 2) * (π - α) / 2 + (w₁ ^ 2 - w₂ ^ 2) * (sin α * cos α) / 2 + w₁ * w₂ * sin α ^ 2) / π)`
- `lintegral_sq_pi_two_sector`: `{S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {θ₁ θ₂ : ℝ} (h1 : -π ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ ≤ π) (h : ∀ r : ℝ, 0 < r → ∀ θ ∈ Ioo (-π) π, ((r * cos θ, r * sin θ) ∈ S ↔ θ ∈ Ioo θ₁ θ₂)) (w₁ w₂ : ℝ) : ∫⁻ x in {x : Fin 2 → ℝ | (x 0, x 1) ∈ S}, ENNReal.ofReal ((w₁ * x 0 + w₂ * x 1) ^ 2) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) = ENNReal.ofReal (((w₁ ^ 2 + w₂ ^ 2) * (θ₂ - θ₁) / 2 + (w₁ ^ 2 - w₂ ^ 2) * (sin θ₂ * cos θ₂ - sin θ₁ * cos θ₁) / 2 + w₁ * w₂ * (sin θ₂ ^ 2 - sin θ₁ ^ 2)) / π)`

## `MechLib/WeightedAverage.lean`: Weighted sums and weighted averages

- `weightedSum_le_mul`: `(hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, v i ≤ M) : ∑ i ∈ s, w i * v i ≤ (∑ i ∈ s, w i) * M`
- `mul_le_weightedSum`: `(hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, m ≤ v i) : (∑ i ∈ s, w i) * m ≤ ∑ i ∈ s, w i * v i`
- `weightedAverage_le`: `(hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hv : ∀ i ∈ s, v i ≤ M) : ∑ i ∈ s, w i * v i ≤ M`
- `le_weightedAverage`: `(hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hv : ∀ i ∈ s, m ≤ v i) : m ≤ ∑ i ∈ s, w i * v i`
- `weightedAverage_sub_le`: `(hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hw' : ∀ i ∈ s, 0 ≤ w' i) (hsum' : ∑ i ∈ s, w' i = 1) (hlo : ∀ i ∈ s, m ≤ v i) (hhi : ∀ i ∈ s, v i ≤ M) : ∑ i ∈ s, w i * v i - ∑ i ∈ s, w' i * v i ≤ M - m`
- `weightedAverage_eq_add`: `(hsum : ∑ i ∈ s, w i = 1) (c : ℝ) : ∑ i ∈ s, w i * v i = c + ∑ i ∈ s, w i * (v i - c)`
- `weightedAverage_ge_of_weight`: `(hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) {i₀ : ι} (hi₀ : i₀ ∈ s) {p a b : ℝ} (hp : p ≤ w i₀) (hab : b ≤ a) (ha : a ≤ v i₀) (hb : ∀ i ∈ s, b ≤ v i) : p * a + (1 - p) * b ≤ ∑ i ∈ s, w i * v i`
- `weightedAverage_le_of_weight`: `(hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) {i₀ : ι} (hi₀ : i₀ ∈ s) {p a b : ℝ} (hp : p ≤ w i₀) (hab : a ≤ b) (ha : v i₀ ≤ a) (hb : ∀ i ∈ s, v i ≤ b) : ∑ i ∈ s, w i * v i ≤ p * a + (1 - p) * b`
- `weightedSum_le_of_transfer`: `[DecidableEq ι] {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) {d : ℝ} (hd : 0 ≤ d) (hv : v i ≤ v j) : ∑ k ∈ s, w k * v k ≤ ∑ k ∈ s, (if k = i then w k - d else if k = j then w k + d else w k) * v k`
