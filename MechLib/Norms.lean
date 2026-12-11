import MechLib.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Sizes of matrix-vector products, from numbers one can compute exactly

A matrix is a function `A : m → n → ℝ` on finite index sets `s` (rows) and `t` (columns); the
product with a vector `x` has entries `∑ j ∈ t, A i j * x j`. Write `‖x‖² = ∑ j ∈ t, x j ^ 2`.
The largest singular value `σ₁` of `A` is the least `S` with `‖A x‖² ≤ S² * ‖x‖²` for all `x`;
the theorems below give such bounds from sums of entries, with no eigenvalue computed.

* One row: `sq_sum_mul_le` (Cauchy-Schwarz), `abs_sum_mul_le_of_abs_le` (sum of absolute values
  times the largest `|x j|`), `sq_sum_mul_le_sum_mul_sum_mul_sq` (with nonnegative weights).
* `‖A x‖² ≤ (∑ i j, A i j ^ 2) * ‖x‖²` (`sum_sq_mulVec_le_frobenius`): `σ₁` is at most the
  Frobenius norm.
* `‖A x‖² ≤ R * C * ‖x‖²` when every row has absolute sum at most `R` and every column at most
  `C` (`sum_sq_mulVec_le_rowSum_mul_colSum`): `σ₁² ≤ R * C`.
* `‖A x‖² ≤ L * ‖x‖²` when every row of the Gram matrix `G j k = ∑ i, A i j * A i k` has
  absolute sum at most `L` (`sum_sq_mulVec_le_of_gram`): `σ₁² ≤ L`. This is the tightest of the
  three and still needs only sums and products.
* A quadratic form is at most `(R + C) / 2 * ‖x‖²` (`quadForm_le`), and nonnegative when the
  matrix is symmetric and diagonally dominant (`quadForm_nonneg_of_diagDominant`).
* Certificates by factorization, checked entry by entry with products and sums: `A = L D Lᵀ`
  gives `xᵀ A x = ∑ q, D q (∑ j, L j q x j)²` (`quadForm_eq_of_ldl`), so `D ≥ 0` makes the form
  nonnegative (`quadForm_nonneg_of_ldl`); with `λ I - AᵀA = L D Lᵀ` and `D ≥ 0`,
  `‖A x‖² ≤ λ ‖x‖²`, that is `σ₁(A)² ≤ λ` (`sum_sq_mulVec_le_of_ldl`). The factors come from an
  `LDLᵀ` (Cholesky) decomposition computed offline; `L` need not be triangular for the theorems.
* Products: Frobenius bounds multiply (`sum_sq_mul_le_frobenius`), and bounds of the form
  `‖A y‖² ≤ a * ‖y‖²` compose (`sum_sq_comp_le`): `σ₁(A B) ≤ σ₁(A) * σ₁(B)`.
* From a bound on `‖y‖²` to entries: two entries differ by at most `√(2 * N)`
  (`sq_sub_le_two_mul_of_sum_sq_le`, `sub_le_sqrt_of_sum_sq_le`), and one entry is at most `√N`
  (`abs_le_sqrt_of_sum_sq_le`).
* Sums: `sum_sq_add_le` (the size of a sum of two vectors is at most the sum of the sizes) and
  `sum_sq_add_le_of_le`: `σ₁(B + E) ≤ σ₁(B) + σ₁(E)`, the first of Weyl's inequalities for
  singular values.
* A matrix split as `B + E` (for example a low-rank part and the rest): the entries of the
  product are those of the `B` part plus those of the `E` part (`sum_add_mul`), so a difference
  of two entries is the `B` difference plus at most `√(2 * N)` (`sub_le_of_split`).
-/

namespace MechLib

open Finset

variable {m n k : Type*}

/-- Cauchy-Schwarz for one row. -/
theorem sq_sum_mul_le (t : Finset n) (a x : n → ℝ) :
    (∑ j ∈ t, a j * x j) ^ 2 ≤ (∑ j ∈ t, a j ^ 2) * ∑ j ∈ t, x j ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq t a x

/-- One row against a vector with entries of size at most `c`. -/
theorem abs_sum_mul_le_of_abs_le {t : Finset n} {a x : n → ℝ} {c : ℝ} (h : ∀ j ∈ t, |x j| ≤ c) :
    |∑ j ∈ t, a j * x j| ≤ (∑ j ∈ t, |a j|) * c := by
  calc |∑ j ∈ t, a j * x j| ≤ ∑ j ∈ t, |a j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ t, |a j| * c := Finset.sum_le_sum fun j hj => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)
    _ = (∑ j ∈ t, |a j|) * c := (Finset.sum_mul _ _ _).symm

/-- Cauchy-Schwarz with nonnegative weights: `(∑ w y)² ≤ (∑ w) * ∑ w y²`. -/
theorem sq_sum_mul_le_sum_mul_sum_mul_sq (t : Finset n) {w : n → ℝ} (y : n → ℝ)
    (hw : ∀ j ∈ t, 0 ≤ w j) :
    (∑ j ∈ t, w j * y j) ^ 2 ≤ (∑ j ∈ t, w j) * ∑ j ∈ t, w j * y j ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq t (fun j => Real.sqrt (w j))
    (fun j => Real.sqrt (w j) * y j)
  have e1 : ∑ j ∈ t, Real.sqrt (w j) * (Real.sqrt (w j) * y j) = ∑ j ∈ t, w j * y j :=
    Finset.sum_congr rfl fun j hj => by rw [← mul_assoc, Real.mul_self_sqrt (hw j hj)]
  have e2 : ∑ j ∈ t, Real.sqrt (w j) ^ 2 = ∑ j ∈ t, w j :=
    Finset.sum_congr rfl fun j hj => Real.sq_sqrt (hw j hj)
  have e3 : ∑ j ∈ t, (Real.sqrt (w j) * y j) ^ 2 = ∑ j ∈ t, w j * y j ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [mul_pow, Real.sq_sqrt (hw j hj)]
  rw [e1, e2, e3] at h
  exact h

/-- The largest singular value is at most the Frobenius norm:
`‖A x‖² ≤ (∑ i j, A i j ^ 2) * ‖x‖²`. -/
theorem sum_sq_mulVec_le_frobenius (s : Finset m) (t : Finset n) (A : m → n → ℝ) (x : n → ℝ) :
    ∑ i ∈ s, (∑ j ∈ t, A i j * x j) ^ 2 ≤ (∑ i ∈ s, ∑ j ∈ t, A i j ^ 2) * ∑ j ∈ t, x j ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => sq_sum_mul_le t (A i) x

/-- `σ₁² ≤ R * C`: if every row of `A` has absolute sum at most `R` and every column at most `C`,
then `‖A x‖² ≤ R * C * ‖x‖²`. -/
theorem sum_sq_mulVec_le_rowSum_mul_colSum (s : Finset m) (t : Finset n) (A : m → n → ℝ)
    (x : n → ℝ) {R C : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i ∈ s, ∑ j ∈ t, |A i j| ≤ R)
    (hC : ∀ j ∈ t, ∑ i ∈ s, |A i j| ≤ C) :
    ∑ i ∈ s, (∑ j ∈ t, A i j * x j) ^ 2 ≤ R * C * ∑ j ∈ t, x j ^ 2 := by
  have row : ∀ i ∈ s, (∑ j ∈ t, A i j * x j) ^ 2 ≤ R * ∑ j ∈ t, |A i j| * x j ^ 2 := by
    intro i hi
    have h1 : (∑ j ∈ t, A i j * x j) ^ 2 ≤ (∑ j ∈ t, |A i j| * |x j|) ^ 2 := by
      apply sq_le_sq'
      · have := Finset.abs_sum_le_sum_abs (fun j => A i j * x j) t
        simp only [abs_mul] at this
        linarith [neg_abs_le (∑ j ∈ t, A i j * x j)]
      · have := Finset.abs_sum_le_sum_abs (fun j => A i j * x j) t
        simp only [abs_mul] at this
        linarith [le_abs_self (∑ j ∈ t, A i j * x j)]
    have h2 := sq_sum_mul_le_sum_mul_sum_mul_sq t (w := fun j => |A i j|) (fun j => |x j|)
      (fun j _ => abs_nonneg _)
    simp only [sq_abs] at h2
    have h3 : 0 ≤ ∑ j ∈ t, |A i j| * x j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    calc (∑ j ∈ t, A i j * x j) ^ 2 ≤ (∑ j ∈ t, |A i j| * |x j|) ^ 2 := h1
      _ ≤ (∑ j ∈ t, |A i j|) * ∑ j ∈ t, |A i j| * x j ^ 2 := h2
      _ ≤ R * ∑ j ∈ t, |A i j| * x j ^ 2 := mul_le_mul_of_nonneg_right (hR i hi) h3
  calc ∑ i ∈ s, (∑ j ∈ t, A i j * x j) ^ 2
      ≤ ∑ i ∈ s, R * ∑ j ∈ t, |A i j| * x j ^ 2 := Finset.sum_le_sum row
    _ = R * ∑ j ∈ t, (∑ i ∈ s, |A i j|) * x j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ R * ∑ j ∈ t, C * x j ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hR0
        exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hC j hj) (sq_nonneg _)
    _ = R * C * ∑ j ∈ t, x j ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

/-- A quadratic form is at most `∑ j, (r j + c j) / 2 * x j ^ 2`, with `r j` the absolute sum of
row `j` of the matrix and `c j` that of column `j`. -/
theorem quadForm_le_weighted (t : Finset n) (M : n → n → ℝ) (x : n → ℝ) :
    ∑ j ∈ t, ∑ l ∈ t, x j * M j l * x l ≤
      ∑ j ∈ t, ((∑ l ∈ t, |M j l|) + ∑ l ∈ t, |M l j|) / 2 * x j ^ 2 := by
  have term : ∀ j l, x j * M j l * x l ≤ |M j l| * x j ^ 2 / 2 + |M j l| * x l ^ 2 / 2 := by
    intro j l
    rcases le_total 0 (M j l) with h | h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (x j - x l), mul_nonneg h (sq_nonneg (x j - x l))]
    · rw [abs_of_nonpos h]
      nlinarith [sq_nonneg (x j + x l), mul_nonneg (neg_nonneg.2 h) (sq_nonneg (x j + x l))]
  have e1 : ∑ j ∈ t, ∑ l ∈ t, |M j l| * x j ^ 2 / 2 =
      ∑ j ∈ t, (∑ l ∈ t, |M j l|) / 2 * x j ^ 2 :=
    Finset.sum_congr rfl fun j _ => by
      rw [Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
  have e2 : ∑ j ∈ t, ∑ l ∈ t, |M j l| * x l ^ 2 / 2 =
      ∑ j ∈ t, (∑ l ∈ t, |M l j|) / 2 * x j ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by
      rw [Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
  calc ∑ j ∈ t, ∑ l ∈ t, x j * M j l * x l
      ≤ ∑ j ∈ t, ∑ l ∈ t, (|M j l| * x j ^ 2 / 2 + |M j l| * x l ^ 2 / 2) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => term j l
    _ = ∑ j ∈ t, ∑ l ∈ t, |M j l| * x j ^ 2 / 2 + ∑ j ∈ t, ∑ l ∈ t, |M j l| * x l ^ 2 / 2 := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ j ∈ t, ((∑ l ∈ t, |M j l|) + ∑ l ∈ t, |M l j|) / 2 * x j ^ 2 := by
        rw [e1, e2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- A quadratic form is at most `(R + C) / 2 * ‖x‖²`, with `R` a bound on the absolute row sums of
the matrix and `C` on its absolute column sums. -/
theorem quadForm_le (t : Finset n) (M : n → n → ℝ) (x : n → ℝ) {R C : ℝ}
    (hR : ∀ j ∈ t, ∑ l ∈ t, |M j l| ≤ R) (hC : ∀ l ∈ t, ∑ j ∈ t, |M j l| ≤ C) :
    ∑ j ∈ t, ∑ l ∈ t, x j * M j l * x l ≤ (R + C) / 2 * ∑ j ∈ t, x j ^ 2 := by
  refine (quadForm_le_weighted t M x).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have h1 := hR j hj
  have h2 := hC j hj
  nlinarith [sq_nonneg (x j)]

/-- `‖A x‖²` as a quadratic form in the Gram matrix `G j l = ∑ i, A i j * A i l`. -/
theorem sum_sq_mulVec_eq_quadForm (s : Finset m) (t : Finset n) (A : m → n → ℝ) (x : n → ℝ) :
    ∑ i ∈ s, (∑ j ∈ t, A i j * x j) ^ 2 =
      ∑ j ∈ t, ∑ l ∈ t, x j * (∑ i ∈ s, A i j * A i l) * x l := by
  have e : ∀ i ∈ s, (∑ j ∈ t, A i j * x j) ^ 2 = ∑ j ∈ t, ∑ l ∈ t, x j * (A i j * A i l) * x l := by
    intro i _
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum, Finset.sum_mul]

/-- `σ₁² ≤ L`: if every row of the Gram matrix `G j l = ∑ i, A i j * A i l` has absolute sum at
most `L`, then `‖A x‖² ≤ L * ‖x‖²`. -/
theorem sum_sq_mulVec_le_of_gram (s : Finset m) (t : Finset n) (A : m → n → ℝ) (x : n → ℝ) {L : ℝ}
    (hL : ∀ j ∈ t, ∑ l ∈ t, |∑ i ∈ s, A i j * A i l| ≤ L) :
    ∑ i ∈ s, (∑ j ∈ t, A i j * x j) ^ 2 ≤ L * ∑ j ∈ t, x j ^ 2 := by
  rw [sum_sq_mulVec_eq_quadForm]
  have hC : ∀ l ∈ t, ∑ j ∈ t, |∑ i ∈ s, A i j * A i l| ≤ L := by
    intro l hl
    have := hL l hl
    have e : ∑ j ∈ t, |∑ i ∈ s, A i j * A i l| = ∑ j ∈ t, |∑ i ∈ s, A i l * A i j| :=
      Finset.sum_congr rfl fun j _ => by
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e]
    exact this
  have h := quadForm_le t (fun j l => ∑ i ∈ s, A i j * A i l) x hL hC
  have e2 : (L + L) / 2 = L := by ring
  rwa [e2] at h

/-- A symmetric matrix whose diagonal entries are at least the absolute sums of the rest of their
rows has a nonnegative quadratic form. -/
theorem quadForm_nonneg_of_diagDominant [DecidableEq n] (t : Finset n) (G : n → n → ℝ)
    (hsymm : ∀ j l, G j l = G l j) (hdom : ∀ j ∈ t, ∑ l ∈ t.erase j, |G j l| ≤ G j j) (x : n → ℝ) :
    0 ≤ ∑ j ∈ t, ∑ l ∈ t, x j * G j l * x l := by
  -- the off-diagonal part, with the sign turned and a zero diagonal
  let N : n → n → ℝ := fun j l => if l = j then 0 else -G j l
  have hNsymm : ∀ j l, N j l = N l j := by
    intro j l
    by_cases h : l = j
    · subst h; rfl
    · have h' : ¬j = l := fun e => h e.symm
      simp only [N, h, h', ↓reduceIte, hsymm j l]
  have hrow : ∀ j ∈ t, ∑ l ∈ t, |N j l| ≤ G j j := by
    intro j hj
    have e : ∑ l ∈ t, |N j l| = ∑ l ∈ t.erase j, |G j l| := by
      rw [← Finset.add_sum_erase t _ hj]
      simp only [N, ↓reduceIte, abs_zero, zero_add]
      exact Finset.sum_congr rfl fun l hl => by
        simp only [Finset.ne_of_mem_erase hl, ↓reduceIte, abs_neg]
    rw [e]
    exact hdom j hj
  have hN : ∑ j ∈ t, ∑ l ∈ t, x j * N j l * x l ≤ ∑ j ∈ t, G j j * x j ^ 2 := by
    refine (quadForm_le_weighted t N x).trans (Finset.sum_le_sum fun j hj => ?_)
    have e : ∑ l ∈ t, |N l j| = ∑ l ∈ t, |N j l| :=
      Finset.sum_congr rfl fun l _ => by rw [hNsymm l j]
    rw [e]
    have := hrow j hj
    nlinarith [sq_nonneg (x j)]
  have split : ∀ j ∈ t, ∑ l ∈ t, x j * G j l * x l =
      G j j * x j ^ 2 - ∑ l ∈ t, x j * N j l * x l := by
    intro j hj
    rw [← Finset.add_sum_erase t (fun l => x j * G j l * x l) hj,
      ← Finset.add_sum_erase t (fun l => x j * N j l * x l) hj]
    have e : ∑ l ∈ t.erase j, x j * N j l * x l = -∑ l ∈ t.erase j, x j * G j l * x l := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l hl => by
        simp only [N, Finset.ne_of_mem_erase hl, ↓reduceIte]
        ring
    rw [e]
    simp only [N, ↓reduceIte]
    ring
  rw [Finset.sum_congr rfl split, Finset.sum_sub_distrib]
  linarith

/-- Frobenius bounds multiply: the sum of the squares of the entries of a product is at most the
product of the sums of squares. -/
theorem sum_sq_mul_le_frobenius (s : Finset m) (t : Finset n) (r : Finset k) (A : m → n → ℝ)
    (B : n → k → ℝ) :
    ∑ i ∈ s, ∑ l ∈ r, (∑ j ∈ t, A i j * B j l) ^ 2 ≤
      (∑ i ∈ s, ∑ j ∈ t, A i j ^ 2) * ∑ l ∈ r, ∑ j ∈ t, B j l ^ 2 := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ =>
    sq_sum_mul_le t (A i) (fun j => B j l)

/-- Bounds of the form `‖F y‖² ≤ a * ‖y‖²` compose: the largest singular value of a product is at
most the product of the largest singular values. Here `nx`, `ny`, `nz` are the squared sizes. -/
theorem sum_sq_comp_le {X Y Z : Type*} {F : Y → Z} {H : X → Y} {nx : X → ℝ} {ny : Y → ℝ}
    {nz : Z → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hF : ∀ y, nz (F y) ≤ a * ny y)
    (hH : ∀ x, ny (H x) ≤ b * nx x) (x : X) : nz (F (H x)) ≤ a * b * nx x := by
  calc nz (F (H x)) ≤ a * ny (H x) := hF (H x)
    _ ≤ a * (b * nx x) := mul_le_mul_of_nonneg_left (hH x) ha
    _ = a * b * nx x := by ring

/-- Two entries of a vector with `∑ y² ≤ N` differ, squared, by at most `2 * N`. -/
theorem sq_sub_le_two_mul_of_sum_sq_le {s : Finset m} {y : m → ℝ} {i l : m}
    (hi : i ∈ s) (hl : l ∈ s) (hil : i ≠ l) {N : ℝ} (h : ∑ p ∈ s, y p ^ 2 ≤ N) :
    (y i - y l) ^ 2 ≤ 2 * N := by
  classical
  have hpair : y i ^ 2 + y l ^ 2 ≤ ∑ p ∈ s, y p ^ 2 := by
    have hsub : ({i, l} : Finset m) ⊆ s := by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hi
      · rw [Finset.mem_singleton.1 hp]; exact hl
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun p => y p ^ 2)
      (fun p _ _ => sq_nonneg _)
    rwa [Finset.sum_pair hil] at this
  nlinarith [sq_nonneg (y i + y l)]

/-- One entry of a vector with `∑ y² ≤ N` is at most `√N` in size. -/
theorem abs_le_sqrt_of_sum_sq_le {s : Finset m} {y : m → ℝ} {i : m} (hi : i ∈ s) {N : ℝ}
    (h : ∑ p ∈ s, y p ^ 2 ≤ N) : |y i| ≤ Real.sqrt N := by
  have h1 : y i ^ 2 ≤ ∑ p ∈ s, y p ^ 2 :=
    Finset.single_le_sum (f := fun p => y p ^ 2) (fun p _ => sq_nonneg _) hi
  exact Real.abs_le_sqrt (h1.trans h)

/-- Two entries of a vector with `∑ y² ≤ N` differ by at most `√(2 * N)`. -/
theorem sub_le_sqrt_of_sum_sq_le {s : Finset m} {y : m → ℝ} {i l : m}
    (hi : i ∈ s) (hl : l ∈ s) (hil : i ≠ l) {N : ℝ} (h : ∑ p ∈ s, y p ^ 2 ≤ N) :
    y i - y l ≤ Real.sqrt (2 * N) :=
  (le_abs_self _).trans (Real.abs_le_sqrt (sq_sub_le_two_mul_of_sum_sq_le hi hl hil h))

/-- The size of a sum of two vectors is at most the sum of the sizes:
`∑ (b + e)² ≤ (√(∑ b²) + √(∑ e²))²`. -/
theorem sum_sq_add_le (s : Finset m) (b e : m → ℝ) :
    ∑ i ∈ s, (b i + e i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, b i ^ 2) + Real.sqrt (∑ i ∈ s, e i ^ 2)) ^ 2 := by
  have hb : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have he : 0 ≤ ∑ i ∈ s, e i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hbe : ∑ i ∈ s, b i * e i ≤
      Real.sqrt (∑ i ∈ s, b i ^ 2) * Real.sqrt (∑ i ∈ s, e i ^ 2) := by
    rw [← Real.sqrt_mul hb]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (sq_sum_mul_le s b e))
  have expand : ∑ i ∈ s, (b i + e i) ^ 2 =
      ∑ i ∈ s, b i ^ 2 + 2 * ∑ i ∈ s, b i * e i + ∑ i ∈ s, e i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have sq : (Real.sqrt (∑ i ∈ s, b i ^ 2) + Real.sqrt (∑ i ∈ s, e i ^ 2)) ^ 2 =
      ∑ i ∈ s, b i ^ 2
        + 2 * (Real.sqrt (∑ i ∈ s, b i ^ 2) * Real.sqrt (∑ i ∈ s, e i ^ 2))
        + ∑ i ∈ s, e i ^ 2 := by
    rw [add_sq, Real.sq_sqrt hb, Real.sq_sqrt he]
    ring
  rw [expand, sq]
  linarith

/-- The largest singular value of a sum is at most the sum of the largest singular values: if
`∑ b² ≤ β² * N` and `∑ e² ≤ η² * N`, then `∑ (b + e)² ≤ (β + η)² * N`. Here `b` and `e` are the
products of two matrices with one vector `x`, and `N = ‖x‖²`. -/
theorem sum_sq_add_le_of_le (s : Finset m) (b e : m → ℝ) {β η N : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hN : 0 ≤ N) (hb : ∑ i ∈ s, b i ^ 2 ≤ β ^ 2 * N) (he : ∑ i ∈ s, e i ^ 2 ≤ η ^ 2 * N) :
    ∑ i ∈ s, (b i + e i) ^ 2 ≤ (β + η) ^ 2 * N := by
  have h1 : Real.sqrt (∑ i ∈ s, b i ^ 2) ≤ β * Real.sqrt N := by
    calc Real.sqrt (∑ i ∈ s, b i ^ 2) ≤ Real.sqrt (β ^ 2 * N) := Real.sqrt_le_sqrt hb
      _ = β * Real.sqrt N := by rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
  have h2 : Real.sqrt (∑ i ∈ s, e i ^ 2) ≤ η * Real.sqrt N := by
    calc Real.sqrt (∑ i ∈ s, e i ^ 2) ≤ Real.sqrt (η ^ 2 * N) := Real.sqrt_le_sqrt he
      _ = η * Real.sqrt N := by rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη]
  calc ∑ i ∈ s, (b i + e i) ^ 2
      ≤ (Real.sqrt (∑ i ∈ s, b i ^ 2) + Real.sqrt (∑ i ∈ s, e i ^ 2)) ^ 2 := sum_sq_add_le s b e
    _ ≤ (β * Real.sqrt N + η * Real.sqrt N) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (add_le_add h1 h2) 2
    _ = (β + η) ^ 2 * N := by rw [← add_mul, mul_pow, Real.sq_sqrt hN]

/-- The product with a matrix split in two parts is the sum of the products with the parts. -/
theorem sum_add_mul (t : Finset n) (b e x : n → ℝ) :
    ∑ j ∈ t, (b j + e j) * x j = ∑ j ∈ t, b j * x j + ∑ j ∈ t, e j * x j := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A matrix split as `B + E`, such as a low-rank part and the rest: a difference of two entries of
the product is the difference of the `B` parts plus at most `√(2 * N)`, where `N` bounds the sum of
the squares of the `E` part of the product. -/
theorem sub_le_of_split {s : Finset m} {yb ye : m → ℝ} {i l : m} (hi : i ∈ s)
    (hl : l ∈ s) (hil : i ≠ l) {N : ℝ} (h : ∑ p ∈ s, ye p ^ 2 ≤ N) :
    (yb i + ye i) - (yb l + ye l) ≤ (yb i - yb l) + Real.sqrt (2 * N) := by
  have := sub_le_sqrt_of_sum_sq_le hi hl hil h
  linarith

/-- A quadratic form with a factorization `A = L D Lᵀ`: `xᵀ A x = ∑ q, D q (∑ j, L j q x j)²`. -/
theorem quadForm_eq_of_ldl (t : Finset n) (r : Finset k) (A : n → n → ℝ) (L : n → k → ℝ)
    (D : k → ℝ)
    (hA : ∀ j ∈ t, ∀ l ∈ t, A j l = ∑ q ∈ r, L j q * D q * L l q) (x : n → ℝ) :
    ∑ j ∈ t, ∑ l ∈ t, x j * A j l * x l = ∑ q ∈ r, D q * (∑ j ∈ t, L j q * x j) ^ 2 := by
  have e1 : ∑ j ∈ t, ∑ l ∈ t, x j * A j l * x l
      = ∑ j ∈ t, ∑ l ∈ t, ∑ q ∈ r, D q * (L j q * x j) * (L l q * x l) := by
    refine sum_congr rfl fun j hj => sum_congr rfl fun l hl => ?_
    rw [hA j hj l hl, mul_sum, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    ring
  rw [e1]
  have e2 : ∀ q ∈ r, D q * (∑ j ∈ t, L j q * x j) ^ 2
      = ∑ j ∈ t, ∑ l ∈ t, D q * (L j q * x j) * (L l q * x l) := by
    intro q _
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    ring
  rw [sum_congr rfl e2]
  calc ∑ j ∈ t, ∑ l ∈ t, ∑ q ∈ r, D q * (L j q * x j) * (L l q * x l)
      = ∑ j ∈ t, ∑ q ∈ r, ∑ l ∈ t, D q * (L j q * x j) * (L l q * x l) :=
        sum_congr rfl fun j _ => sum_comm
    _ = ∑ q ∈ r, ∑ j ∈ t, ∑ l ∈ t, D q * (L j q * x j) * (L l q * x l) := sum_comm

/-- A certificate that a quadratic form is nonnegative: `A = L D Lᵀ` with `D ≥ 0` (an `LDLᵀ`
    factorization, which a checker can verify entry by entry with products and sums). -/
theorem quadForm_nonneg_of_ldl (t : Finset n) (r : Finset k) (A : n → n → ℝ) (L : n → k → ℝ)
    (D : k → ℝ) (hA : ∀ j ∈ t, ∀ l ∈ t, A j l = ∑ q ∈ r, L j q * D q * L l q)
    (hD : ∀ q ∈ r, 0 ≤ D q) (x : n → ℝ) :
    0 ≤ ∑ j ∈ t, ∑ l ∈ t, x j * A j l * x l := by
  rw [quadForm_eq_of_ldl t r A L D hA x]
  exact sum_nonneg fun q hq => mul_nonneg (hD q hq) (sq_nonneg _)

/-- The size of a matrix-vector product from a factorization: if `λ I - AᵀA = L D Lᵀ` with
    `D ≥ 0`, then `‖A x‖² ≤ λ ‖x‖²`, that is `σ₁(A)² ≤ λ`. -/
theorem sum_sq_mulVec_le_of_ldl [DecidableEq n] (s : Finset m) (t : Finset n) (r : Finset k)
    (A : m → n → ℝ) (L : n → k → ℝ) (D : k → ℝ) {lam : ℝ}
    (hF : ∀ j ∈ t, ∀ l ∈ t, (if j = l then lam else 0) - ∑ i ∈ s, A i j * A i l
      = ∑ q ∈ r, L j q * D q * L l q)
    (hD : ∀ q ∈ r, 0 ≤ D q) (x : n → ℝ) :
    ∑ i ∈ s, (∑ j ∈ t, A i j * x j) ^ 2 ≤ lam * ∑ j ∈ t, x j ^ 2 := by
  have h := quadForm_nonneg_of_ldl t r
    (fun j l => (if j = l then lam else 0) - ∑ i ∈ s, A i j * A i l) L D hF hD x
  rw [sum_sq_mulVec_eq_quadForm]
  have e : ∑ j ∈ t, ∑ l ∈ t, x j * ((if j = l then lam else 0) - ∑ i ∈ s, A i j * A i l) * x l
      = lam * ∑ j ∈ t, x j ^ 2 - ∑ j ∈ t, ∑ l ∈ t, x j * (∑ i ∈ s, A i j * A i l) * x l := by
    have e1 : ∀ j ∈ t, ∑ l ∈ t, x j * ((if j = l then lam else 0) - ∑ i ∈ s, A i j * A i l) * x l
        = lam * x j ^ 2 - ∑ l ∈ t, x j * (∑ i ∈ s, A i j * A i l) * x l := by
      intro j hj
      have : ∀ l, x j * ((if j = l then lam else 0) - ∑ i ∈ s, A i j * A i l) * x l
          = (if j = l then lam * x j * x l else 0) - x j * (∑ i ∈ s, A i j * A i l) * x l := by
        intro l
        split_ifs <;> ring
      simp_rw [this, sum_sub_distrib, sum_ite_eq]
      simp only [hj, ↓reduceIte]
      ring
    rw [sum_congr rfl e1, sum_sub_distrib, mul_sum]
  rw [e] at h
  linarith

end MechLib
