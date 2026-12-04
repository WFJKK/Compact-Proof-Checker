import MechLib.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.Basic

/-!
# How well a map of low rank can approximate

The lower half of the Eckart-Young theorem, in the form that needs no decomposition: if `A`
stretches every vector of some subspace `U` by at least `σ`, then no linear map `B` whose rank is
below the dimension of `U` approximates `A` to within less than `σ`. (With `U` the span of the
`k + 1` leading right singular vectors of `A` and `σ` its `(k + 1)`-th singular value, this says
that no map of rank `k` is closer to `A` than `σ`, which the truncated decomposition attains.)

* `exists_mem_ne_zero_apply_eq_zero`: a linear map whose range has smaller dimension than a
  subspace is zero at some nonzero vector of the subspace;
* `exists_le_norm_sub_apply`: the bound, for linear maps between normed spaces.

In the other direction no theorem is needed: for any split `A = B + E` the error of replacing `A`
by `B` is the size of `E`, which `MechLib/Norms.lean` bounds from sums of entries.
-/

namespace MechLib

open Module

/-- A linear map whose range has smaller dimension than a subspace `U` is zero at some nonzero
vector of `U`. -/
theorem exists_mem_ne_zero_apply_eq_zero {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (B : V →ₗ[K] W) (U : Submodule K V) [FiniteDimensional K U]
    [FiniteDimensional K (LinearMap.range B)]
    (h : finrank K (LinearMap.range B) < finrank K U) : ∃ x ∈ U, x ≠ 0 ∧ B x = 0 := by
  let f : U →ₗ[K] LinearMap.range B := B.rangeRestrict.comp U.subtype
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h
  obtain ⟨u, hu, hne⟩ := (Submodule.ne_bot_iff _).1 hker
  refine ⟨u, u.2, fun h0 => hne (Subtype.ext h0), ?_⟩
  have hfu : f u = 0 := hu
  have := congrArg Subtype.val hfu
  simpa [f] using this

/-- If `A` stretches every vector of a subspace `U` by at least `σ`, a linear map `B` of rank below
the dimension of `U` differs from `A` by at least `σ` on some nonzero vector. -/
theorem exists_le_norm_sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A B : E →ₗ[ℝ] F) (U : Submodule ℝ E)
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ (LinearMap.range B)] {σ : ℝ}
    (hU : ∀ x ∈ U, σ * ‖x‖ ≤ ‖A x‖) (hrank : finrank ℝ (LinearMap.range B) < finrank ℝ U) :
    ∃ x : E, x ≠ 0 ∧ σ * ‖x‖ ≤ ‖(A - B) x‖ := by
  obtain ⟨x, hxU, hx0, hBx⟩ := exists_mem_ne_zero_apply_eq_zero B U hrank
  refine ⟨x, hx0, ?_⟩
  rw [LinearMap.sub_apply, hBx, sub_zero]
  exact hU x hxU

end MechLib
