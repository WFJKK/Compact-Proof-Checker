import MechLib.ReLU
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.Module.Defs

/-!
# Positively homogeneous maps and cones

A map is positively homogeneous when scaling its input by `c > 0` scales its output by `c`
(`PosHomogeneous`). Linear maps are (`posHomogeneous_linearMap`), and so are ReLU
(`posHomogeneous_relu`), ReLU on every coordinate (`posHomogeneous_pi_relu`), the larger of two such
maps (`PosHomogeneous.max`), sums, scalar multiples and compositions: a ReLU network without
biases is positively homogeneous.

A cone is a set that keeps `c • x` whenever it keeps `x` and `c > 0` (`IsPosCone`). Cones are closed
under intersection, union and complement; the points where one positively homogeneous function is
below another form a cone (`isPosCone_setOf_lt`, `isPosCone_setOf_le`); preimages of cones under
positively homogeneous maps are cones (`IsPosCone.preimage`).

A decision that depends only on the order of the outputs, such as an argmax, does not change when
the outputs are scaled by `c > 0` (`order_invariant_smul`). So when the network is positively
homogeneous and the true label ignores positive scaling, the inputs on which the network is right
form a cone (`isPosCone_setOf_eq`): its probability under a distribution that depends only on the
direction of the input is a share of directions.
-/

namespace MechLib

open Set

section Defs

variable {E F G : Type*}

/-- `f` is positively homogeneous: `f (c • x) = c • f x` for every `c > 0`. -/
def PosHomogeneous [SMul ℝ E] [SMul ℝ F] (f : E → F) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = c • f x

/-- A cone: a set that contains `c • x` whenever it contains `x` and `c > 0`. -/
def IsPosCone [SMul ℝ E] (S : Set E) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ x ∈ S, c • x ∈ S

end Defs

section Maps

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

theorem posHomogeneous_linearMap (f : E →ₗ[ℝ] F) : PosHomogeneous f :=
  fun c _ x => f.map_smul c x

theorem posHomogeneous_id : PosHomogeneous (id : E → E) := fun _ _ _ => rfl

theorem posHomogeneous_zero : PosHomogeneous (fun _ : E => (0 : F)) :=
  fun c _ _ => (smul_zero c).symm

theorem PosHomogeneous.comp {g : F → G} {f : E → F} (hg : PosHomogeneous g)
    (hf : PosHomogeneous f) : PosHomogeneous (g ∘ f) := fun c hc x => by
  simp only [Function.comp_apply, hf c hc x, hg c hc (f x)]

theorem PosHomogeneous.add {f g : E → F} (hf : PosHomogeneous f) (hg : PosHomogeneous g) :
    PosHomogeneous (fun x => f x + g x) := fun c hc x => by
  simp only [hf c hc x, hg c hc x, smul_add]

theorem PosHomogeneous.sub {f g : E → F} (hf : PosHomogeneous f) (hg : PosHomogeneous g) :
    PosHomogeneous (fun x => f x - g x) := fun c hc x => by
  simp only [hf c hc x, hg c hc x, smul_sub]

theorem PosHomogeneous.const_smul {f : E → F} (hf : PosHomogeneous f) (a : ℝ) :
    PosHomogeneous (fun x => a • f x) := fun c hc x => by
  simp only [hf c hc x, smul_comm a c]

theorem PosHomogeneous.sum {ι : Type*} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, PosHomogeneous (f i)) : PosHomogeneous (fun x => ∑ i ∈ s, f i x) :=
  fun c hc x => by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => hf i hi c hc x

/-- Maps into `ι → ℝ` coordinate by coordinate. -/
theorem PosHomogeneous.pi {ι : Type*} {f : ι → E → ℝ} (hf : ∀ i, PosHomogeneous (f i)) :
    PosHomogeneous (fun x i => f i x) := fun c hc x => by
  funext i
  simp only [Pi.smul_apply, hf i c hc x]

theorem PosHomogeneous.apply {ι : Type*} {f : E → ι → ℝ} (hf : PosHomogeneous f) (i : ι) :
    PosHomogeneous (fun x => f x i) := fun c hc x => by
  simp only [hf c hc x, Pi.smul_apply]

/-- ReLU is positively homogeneous. -/
theorem posHomogeneous_relu : PosHomogeneous relu := fun c hc x => by
  simp only [relu_def, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ hc.le, mul_zero]

/-- ReLU on every coordinate is positively homogeneous. -/
theorem posHomogeneous_pi_relu {ι : Type*} : PosHomogeneous (fun (x : ι → ℝ) i => relu (x i)) :=
  fun c hc x => by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact posHomogeneous_relu c hc (x i)

theorem PosHomogeneous.relu {f : E → ℝ} (hf : PosHomogeneous f) :
    PosHomogeneous (fun x => MechLib.relu (f x)) :=
  posHomogeneous_relu.comp hf

/-- The larger of two positively homogeneous real functions is positively homogeneous. -/
theorem PosHomogeneous.max {f g : E → ℝ} (hf : PosHomogeneous f) (hg : PosHomogeneous g) :
    PosHomogeneous (fun x => max (f x) (g x)) := fun c hc x => by
  simp only [hf c hc x, hg c hc x, smul_eq_mul]
  exact (mul_max_of_nonneg _ _ hc.le).symm

theorem PosHomogeneous.min {f g : E → ℝ} (hf : PosHomogeneous f) (hg : PosHomogeneous g) :
    PosHomogeneous (fun x => min (f x) (g x)) := fun c hc x => by
  simp only [hf c hc x, hg c hc x, smul_eq_mul]
  exact (mul_min_of_nonneg _ _ hc.le).symm

end Maps

section Cones

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem isPosCone_univ : IsPosCone (univ : Set E) := fun _ _ _ _ => mem_univ _

theorem isPosCone_empty : IsPosCone (∅ : Set E) := fun _ _ _ h => h

theorem IsPosCone.inter {S T : Set E} (hS : IsPosCone S) (hT : IsPosCone T) :
    IsPosCone (S ∩ T) := fun c hc x hx => ⟨hS c hc x hx.1, hT c hc x hx.2⟩

theorem IsPosCone.union {S T : Set E} (hS : IsPosCone S) (hT : IsPosCone T) :
    IsPosCone (S ∪ T) := fun c hc x hx => hx.elim (fun h => Or.inl (hS c hc x h))
      (fun h => Or.inr (hT c hc x h))

theorem IsPosCone.iInter {ι : Type*} {S : ι → Set E} (hS : ∀ i, IsPosCone (S i)) :
    IsPosCone (⋂ i, S i) := fun c hc x hx => mem_iInter.2 fun i => hS i c hc x (mem_iInter.1 hx i)

theorem IsPosCone.iUnion {ι : Type*} {S : ι → Set E} (hS : ∀ i, IsPosCone (S i)) :
    IsPosCone (⋃ i, S i) := fun c hc x hx => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨i, hS i c hc x hi⟩

/-- The complement of a cone is a cone. -/
theorem IsPosCone.compl {S : Set E} (hS : IsPosCone S) : IsPosCone Sᶜ := fun c hc x hx hcx => by
  apply hx
  have := hS c⁻¹ (inv_pos.2 hc) (c • x) hcx
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this

theorem IsPosCone.preimage {f : E → F} {S : Set F} (hf : PosHomogeneous f) (hS : IsPosCone S) :
    IsPosCone (f ⁻¹' S) := fun c hc x hx => by
  simp only [mem_preimage, hf c hc x]
  exact hS c hc (f x) hx

/-- The points where one positively homogeneous real function is below another form a cone. -/
theorem isPosCone_setOf_lt {f g : E → ℝ} (hf : PosHomogeneous f) (hg : PosHomogeneous g) :
    IsPosCone {x | f x < g x} := fun c hc x hx => by
  simp only [mem_ofPred_eq, hf c hc x, hg c hc x, smul_eq_mul] at hx ⊢
  exact mul_lt_mul_of_pos_left hx hc

theorem isPosCone_setOf_le {f g : E → ℝ} (hf : PosHomogeneous f) (hg : PosHomogeneous g) :
    IsPosCone {x | f x ≤ g x} := fun c hc x hx => by
  simp only [mem_ofPred_eq, hf c hc x, hg c hc x, smul_eq_mul] at hx ⊢
  exact mul_le_mul_of_nonneg_left hx hc.le

/-- Scaling by `c > 0` keeps the order of the coordinates. -/
theorem smul_lt_smul_iff_of_pos {ι : Type*} {c : ℝ} (hc : 0 < c) (y : ι → ℝ) (i j : ι) :
    (c • y) i < (c • y) j ↔ y i < y j := by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_lt_mul_iff_of_pos_left hc

/-- A decision that depends only on the order of the outputs (which coordinate is larger than which,
as an argmax or a sort does) does not change when the outputs are scaled by `c > 0`. -/
theorem order_invariant_smul {ι β : Type*} {d : (ι → ℝ) → β}
    (hd : ∀ y y' : ι → ℝ, (∀ i j, y i < y j ↔ y' i < y' j) → d y = d y') {c : ℝ} (hc : 0 < c)
    (y : ι → ℝ) : d (c • y) = d y :=
  hd _ _ fun i j => smul_lt_smul_iff_of_pos hc y i j

/-- The inputs on which a positively homogeneous network is right form a cone, when its decision `d`
and the true label `ℓ` ignore positive scaling. -/
theorem isPosCone_setOf_eq {β : Type*} {f : E → F} {d : F → β} {ℓ : E → β}
    (hf : PosHomogeneous f) (hd : ∀ c : ℝ, 0 < c → ∀ y, d (c • y) = d y)
    (hl : ∀ c : ℝ, 0 < c → ∀ x, ℓ (c • x) = ℓ x) : IsPosCone {x | d (f x) = ℓ x} :=
  fun c hc x hx => by
    simp only [mem_ofPred_eq, hf c hc x, hd c hc, hl c hc] at hx ⊢
    exact hx

end Cones

end MechLib
