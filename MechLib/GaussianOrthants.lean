import MechLib.GaussianCones
import MechLib.Moments
import MechLib.NormalDensity

/-!
# Positive correlation of half-spaces and slabs under normal inputs (Harris, Slepian, Šidák)

For independent standard normal coordinates `x`.

* Harris along a direction: if a set `E` grows in the direction of a unit vector `u` (`x ∈ E` gives
  `x + t • u ∈ E` for `t ≥ 0`), then `P(b ≤ u·x) P(E) ≤ P(b ≤ u·x and x ∈ E)`
  (`stdGaussianPi_real_halfspace_mul_le_inter`). The proof turns `u` into the first axis and uses
  Chebyshev's integral inequality on the first coordinate
  (`MechLib.integral_mul_integral_le_integral_mul`).
* Slepian's inequality for upper orthants (Pitt): if the directions `w j` have pairwise
  nonnegative inner products, `∏_j P(b j ≤ w j·x) ≤ P(b j ≤ w j·x for every j)`, for any
  thresholds `b j` (`stdGaussianPi_real_prod_le_forall`). With all `b j = 0` and nonzero `w j`, a
  cone cut out by `k` such half-spaces has probability at least `2^(-k)`.
* Šidák for two slabs: for a unit vector `u`, any `v` and any `a`, `c`,
  `P(|u·x| ≤ a) P(|v·x| ≤ c) ≤ P(|u·x| ≤ a and |v·x| ≤ c)`, whatever the angle between `u` and `v`
  (`stdGaussianPi_real_slab_mul_le_inter`). The slice of the second slab is a window for a centred
  normal law, which shrinks as the slice moves away from `0`
  (`MechLib.gaussianReal_real_abs_add_le_anti`).
-/

namespace MechLib

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal InnerProductSpace

/-- Harris along a direction: if a set `E` grows in the direction of a unit vector `u` (`x ∈ E`
gives `x + t • u ∈ E` for `t ≥ 0`), the half-space `b ≤ u·x` and `E` are positively correlated
under independent standard normal coordinates:
`P(b ≤ u·x) P(E) ≤ P(b ≤ u·x and x ∈ E)`. -/
theorem stdGaussianPi_real_halfspace_mul_le_inter {ι : Type*} [Fintype ι] {u : ι → ℝ}
    (hu : ∑ i, u i ^ 2 = 1) (b : ℝ) {E : Set (ι → ℝ)} (hE : MeasurableSet E)
    (hmono : ∀ x ∈ E, ∀ t : ℝ, 0 ≤ t → x + t • u ∈ E) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | b ≤ ∑ i, u i * x i}
        * (Measure.pi fun _ : ι => gaussianReal 0 1).real E
      ≤ (Measure.pi fun _ : ι => gaussianReal 0 1).real ({x | b ≤ ∑ i, u i * x i} ∩ E) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [Fintype.card_eq_zero_iff] at h0
    have : ∑ i, u i ^ 2 = 0 := Finset.sum_of_isEmpty _
    linarith
  have hv : Orthonormal ℝ (({0} : Set (Fin (n + 1))).domRestrict
      (fun _ : Fin (n + 1) => (WithLp.toLp 2 u : EuclideanSpace ℝ ι))) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [mem_singleton_iff] at hi hj
    subst hi
    subst hj
    simp only [Set.domRestrict, if_true]
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, star_trivial]
    rw [← hu]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨bb, hbb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [hn])
  have hb0 : bb 0 = WithLp.toLp 2 u := hbb 0 (Set.mem_singleton 0)
  set e : Fin (n + 1) → ι → ℝ := fun j i => (bb j).ofLp i with he
  have horth : ∀ j k, ∑ i, e j i * e k i = if j = k then 1 else 0 := by
    intro j k
    have h := orthonormal_iff_ite.1 bb.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [dotProduct, star_trivial] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by simp only [he]; ring
  set L : (ι → ℝ) → (Fin (n + 1) → ℝ) := fun x j => ∑ i, e j i * x i with hL
  have hLm : Measurable L := measurable_pi_iff.2 fun j =>
    Finset.measurable_sum _ fun i _ => (measurable_const_mul _).comp (measurable_pi_apply i)
  have hmap := stdGaussianPi_map_orthonormal e horth
  set Mm : (Fin (n + 1) → ℝ) → (ι → ℝ) := fun y i => ∑ j, y j * e j i with hM
  have hMm : Measurable Mm := measurable_pi_iff.2 fun i =>
    Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul_const _
  have hrec : ∀ x, Mm (L x) = x := by
    intro x
    have h := bb.sum_repr' (WithLp.toLp 2 x : EuclideanSpace ℝ ι)
    funext i
    have hi := congrArg (fun z : EuclideanSpace ℝ ι => z.ofLp i) h
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [hL, he, dotProduct, star_trivial]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hL0 : ∀ x, L x 0 = ∑ i, u i * x i := by
    intro x
    simp only [hL, he, hb0, WithLp.ofLp_toLp]
  set E' := Mm ⁻¹' E with hE'def
  have hE' : MeasurableSet E' := hMm hE
  have hEL : E = L ⁻¹' E' := by
    ext x
    simp only [hE'def, mem_preimage, hrec]
  set H := {y : Fin (n + 1) → ℝ | b ≤ y 0} with hHdef
  have hH : MeasurableSet H := measurableSet_le measurable_const (measurable_pi_apply 0)
  have hHL : {x : ι → ℝ | b ≤ ∑ i, u i * x i} = L ⁻¹' H := by
    ext x
    simp only [hHdef, mem_ofPred_eq, mem_preimage, hL0]
  set P := Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1 with hP
  have htr : ∀ A, MeasurableSet A →
      (Measure.pi fun _ : ι => gaussianReal 0 1).real (L ⁻¹' A) = P.real A := by
    intro A hA
    rw [measureReal_def, measureReal_def, ← Measure.map_apply hLm hA, hmap]
  rw [hHL, hEL, ← Set.preimage_inter, htr H hH, htr E' hE', htr _ (hH.inter hE')]
  -- E' grows in the first coordinate
  have hmono' : ∀ y ∈ E', ∀ t : ℝ, 0 ≤ t → y + t • (Pi.single 0 1 : Fin (n + 1) → ℝ) ∈ E' := by
    intro y hy t ht
    have hshift : Mm (y + t • (Pi.single 0 1 : Fin (n + 1) → ℝ)) = Mm y + t • u := by
      funext i
      simp only [hM, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single 0]
      · simp [he, hb0]
      · intro j _ hj
        simp [Pi.single_apply, hj]
      · simp
    show Mm (y + t • (Pi.single 0 1 : Fin (n + 1) → ℝ)) ∈ E
    rw [hshift]
    exact hmono _ hy t ht
  -- split off the first coordinate
  set φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with hφ
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0
  set Q := (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1) with hQ
  have htr2 : ∀ A, MeasurableSet A → P.real A = Q.real (φ.symm ⁻¹' A) := by
    intro A hA
    have hpre : φ ⁻¹' (φ.symm ⁻¹' A) = A := by
      ext y
      simp only [mem_preimage, MeasurableEquiv.symm_apply_apply]
    rw [measureReal_def, measureReal_def, ← hmp.measure_preimage
      (φ.symm.measurable hA).nullMeasurableSet, hpre]
  rw [htr2 H hH, htr2 E' hE', htr2 _ (hH.inter hE')]
  have hsymm0 : ∀ p : ℝ × (Fin n → ℝ), (φ.symm p) 0 = p.1 := by
    intro p
    simp [hφ, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hshift' : ∀ (t t' : ℝ) (r : Fin n → ℝ),
      φ.symm (t', r) = φ.symm (t, r) + (t' - t) • (Pi.single 0 1 : Fin (n + 1) → ℝ) := by
    intro t t' r
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [hφ, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · simp [hφ, MeasurableEquiv.piFinSuccAbove_symm_apply, Pi.single_apply]
  set S := φ.symm ⁻¹' E' with hSdef
  have hS : MeasurableSet S := φ.symm.measurable hE'
  set h : ℝ → ℝ := fun t => (Measure.pi fun _ : Fin n => gaussianReal 0 1).real (Prod.mk t ⁻¹' S)
    with hh
  have hhmono : Monotone h := by
    intro t t' htt'
    refine measureReal_mono (fun r hr => ?_)
    simp only [hSdef, mem_preimage] at hr ⊢
    rw [hshift' t t' r]
    exact hmono' _ hr _ (sub_nonneg.2 htt')
  have hHsec : φ.symm ⁻¹' H = {p : ℝ × (Fin n → ℝ) | b ≤ p.1} := by
    ext p
    simp only [mem_preimage, hHdef, mem_ofPred_eq, hsymm0]
  have hint : φ.symm ⁻¹' (H ∩ E') = {p : ℝ × (Fin n → ℝ) | b ≤ p.1} ∩ S := by
    rw [Set.preimage_inter, hHsec]
  rw [hHsec, hint, measureReal_prod_eq_integral (measurableSet_le measurable_const measurable_fst),
    measureReal_prod_eq_integral hS,
    measureReal_prod_eq_integral ((measurableSet_le measurable_const measurable_fst).inter hS)]
  have hsecH : ∀ t : ℝ, (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
      (Prod.mk t ⁻¹' {p : ℝ × (Fin n → ℝ) | b ≤ p.1}) = (Ici b).indicator 1 t := by
    intro t
    by_cases hbt : b ≤ t
    · rw [indicator_of_mem (show t ∈ Ici b from hbt)]
      have : Prod.mk t ⁻¹' {p : ℝ × (Fin n → ℝ) | b ≤ p.1} = univ := by
        ext r
        simp [hbt]
      rw [this, probReal_univ, Pi.one_apply]
    · rw [indicator_of_notMem (show t ∉ Ici b from hbt)]
      have : Prod.mk t ⁻¹' {p : ℝ × (Fin n → ℝ) | b ≤ p.1} = ∅ := by
        ext r
        simp [hbt]
      rw [this, measureReal_empty]
  have hsecHS : ∀ t : ℝ, (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
      (Prod.mk t ⁻¹' ({p : ℝ × (Fin n → ℝ) | b ≤ p.1} ∩ S)) = (Ici b).indicator 1 t * h t := by
    intro t
    by_cases hbt : b ≤ t
    · rw [indicator_of_mem (show t ∈ Ici b from hbt), Pi.one_apply, one_mul]
      congr 1
      ext r
      simp [hbt]
    · rw [indicator_of_notMem (show t ∉ Ici b from hbt), zero_mul]
      have : Prod.mk t ⁻¹' ({p : ℝ × (Fin n → ℝ) | b ≤ p.1} ∩ S) = ∅ := by
        ext r
        simp [hbt]
      rw [this, measureReal_empty]
  simp_rw [hsecH, hsecHS]
  refine integral_mul_integral_le_integral_mul (C := 1) (D := 1)
    (measurable_one.indicator measurableSet_Ici) hhmono.measurable
    (fun t => ?_) (fun t => ?_) (fun x y => ?_)
  · by_cases ht : t ∈ Ici b <;> simp [indicator, ht]
  · rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  · have hind : Monotone ((Ici b).indicator (1 : ℝ → ℝ)) := by
      intro s s' hss'
      by_cases hs : s ∈ Ici b
      · have hs' : s' ∈ Ici b := le_trans hs hss'
        simp [indicator, hs, hs']
      · by_cases hs' : s' ∈ Ici b <;> simp [indicator, hs, hs']
    rcases le_total x y with hxy | hxy
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hind hxy)) (sub_nonpos.2 (hhmono hxy))
    · exact mul_nonneg (sub_nonneg.2 (hind hxy)) (sub_nonneg.2 (hhmono hxy))


/-- Slepian's inequality for upper orthants (Pitt): if the directions `w j` (`j ∈ s`) have pairwise
nonnegative inner products, the events `b j ≤ w j·x` are positively correlated under independent
standard normal inputs: `∏_j P(b j ≤ w j·x) ≤ P(b j ≤ w j·x for every j ∈ s)`. With all `b j = 0`
and nonzero `w j`, a cone cut out by such half-spaces has probability at least `2^(-|s|)`. -/
theorem stdGaussianPi_real_prod_le_forall {ι κ : Type*} [Fintype ι] (s : Finset κ)
    {w : κ → ι → ℝ} (b : κ → ℝ) (hw : ∀ j ∈ s, ∀ k ∈ s, 0 ≤ ∑ i, w j i * w k i) :
    ∏ j ∈ s, (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | b j ≤ ∑ i, w j i * x i}
      ≤ (Measure.pi fun _ : ι => gaussianReal 0 1).real
          {x | ∀ j ∈ s, b j ≤ ∑ i, w j i * x i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      setOf_true, probReal_univ, le_refl]
  | insert j0 s hj0 ih =>
    rw [Finset.prod_insert hj0]
    have ih' := ih fun j hj k hk =>
      hw j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    set P := Measure.pi fun _ : ι => gaussianReal 0 1 with hP
    have hmeas : ∀ j, MeasurableSet {x : ι → ℝ | b j ≤ ∑ i, w j i * x i} := fun j =>
      measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ =>
        (measurable_const_mul _).comp (measurable_pi_apply i))
    set E := {x : ι → ℝ | ∀ j ∈ s, b j ≤ ∑ i, w j i * x i} with hEdef
    have hE : MeasurableSet E := by
      have : E = ⋂ j ∈ s, {x : ι → ℝ | b j ≤ ∑ i, w j i * x i} := by
        ext x
        simp [hEdef]
      rw [this]
      exact Finset.measurableSet_biInter s fun j _ => hmeas j
    have hset : {x : ι → ℝ | ∀ j ∈ insert j0 s, b j ≤ ∑ i, w j i * x i}
        = {x | b j0 ≤ ∑ i, w j0 i * x i} ∩ E := by
      ext x
      simp [hEdef, Finset.forall_mem_insert]
    rw [hset]
    by_cases hw0 : ∑ i, w j0 i ^ 2 = 0
    · have hzero : ∀ i, w j0 i = 0 := by
        intro i
        have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (w j0 i)).1 hw0 i
          (Finset.mem_univ i)
        exact pow_eq_zero_iff (two_ne_zero) |>.1 h
      have hsum : ∀ x : ι → ℝ, ∑ i, w j0 i * x i = 0 := fun x => by simp [hzero]
      by_cases hb : b j0 ≤ 0
      · have hu : {x : ι → ℝ | b j0 ≤ ∑ i, w j0 i * x i} = univ := by
          ext x
          simp [hsum, hb]
        rw [hu, univ_inter, probReal_univ, one_mul]
        exact ih'
      · have he : {x : ι → ℝ | b j0 ≤ ∑ i, w j0 i * x i} = ∅ := by
          ext x
          simp only [hsum, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
          linarith
        rw [he, empty_inter, measureReal_empty, zero_mul]
    · set r := √(∑ i, w j0 i ^ 2) with hr
      have hr0 : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne
        (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hw0))
      set u : ι → ℝ := fun i => w j0 i / r with hudef
      have hu : ∑ i, u i ^ 2 = 1 := by
        simp only [hudef, div_pow, ← Finset.sum_div]
        rw [hr, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        exact div_self hw0
      have hhalf : {x : ι → ℝ | b j0 ≤ ∑ i, w j0 i * x i}
          = {x | b j0 / r ≤ ∑ i, u i * x i} := by
        ext x
        simp only [mem_ofPred_eq, hudef]
        have : ∑ i, w j0 i / r * x i = (∑ i, w j0 i * x i) / r := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, div_le_div_iff_of_pos_right hr0]
      have hmono : ∀ x ∈ E, ∀ t : ℝ, 0 ≤ t → x + t • u ∈ E := by
        intro x hx t ht j hj
        have h1 : ∑ i, w j i * (x + t • u) i
            = ∑ i, w j i * x i + t / r * ∑ i, w j i * w j0 i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hudef, mul_add,
            Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
        have h2 : 0 ≤ t / r * ∑ i, w j i * w j0 i :=
          mul_nonneg (div_nonneg ht hr0.le)
            (hw j (Finset.mem_insert_of_mem hj) j0 (Finset.mem_insert_self j0 s))
        rw [h1]
        linarith [hx j hj]
      have key := stdGaussianPi_real_halfspace_mul_le_inter hu (b j0 / r) hE hmono
      rw [hhalf]
      calc P.real {x | b j0 / r ≤ ∑ i, u i * x i}
            * ∏ j ∈ s, P.real {x | b j ≤ ∑ i, w j i * x i}
          ≤ P.real {x | b j0 / r ≤ ∑ i, u i * x i} * P.real E :=
            mul_le_mul_of_nonneg_left ih' measureReal_nonneg
        _ ≤ P.real ({x | b j0 / r ≤ ∑ i, u i * x i} ∩ E) := key

/-- Šidák for two slabs: for a unit vector `u`, any `v` and any `a`, `c`, the slabs `|u·x| ≤ a`
and `|v·x| ≤ c` are positively correlated under independent standard normal inputs:
`P(|u·x| ≤ a) P(|v·x| ≤ c) ≤ P(|u·x| ≤ a and |v·x| ≤ c)`. -/
theorem stdGaussianPi_real_slab_mul_le_inter {ι : Type*} [Fintype ι] {u : ι → ℝ}
    (hu : ∑ i, u i ^ 2 = 1) (a : ℝ) (v : ι → ℝ) (c : ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | |∑ i, u i * x i| ≤ a}
        * (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | |∑ i, v i * x i| ≤ c}
      ≤ (Measure.pi fun _ : ι => gaussianReal 0 1).real
          ({x | |∑ i, u i * x i| ≤ a} ∩ {x | |∑ i, v i * x i| ≤ c}) := by
  classical
  by_cases hcneg : c < 0
  · have hempty : {x : ι → ℝ | |∑ i, v i * x i| ≤ c} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hcneg (abs_nonneg _)
    rw [hempty, inter_empty, measureReal_empty, mul_zero]
  push Not at hcneg
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [Fintype.card_eq_zero_iff] at h0
    have : ∑ i, u i ^ 2 = 0 := Finset.sum_of_isEmpty _
    linarith
  have hv : Orthonormal ℝ (({0} : Set (Fin (n + 1))).domRestrict
      (fun _ : Fin (n + 1) => (WithLp.toLp 2 u : EuclideanSpace ℝ ι))) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [mem_singleton_iff] at hi hj
    subst hi
    subst hj
    simp only [Set.domRestrict, if_true]
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, star_trivial]
    rw [← hu]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨bb, hbb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [hn])
  have hb0 : bb 0 = WithLp.toLp 2 u := hbb 0 (Set.mem_singleton 0)
  set e : Fin (n + 1) → ι → ℝ := fun j i => (bb j).ofLp i with he
  have horth : ∀ j k, ∑ i, e j i * e k i = if j = k then 1 else 0 := by
    intro j k
    have h := orthonormal_iff_ite.1 bb.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [dotProduct, star_trivial] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by simp only [he]; ring
  set L : (ι → ℝ) → (Fin (n + 1) → ℝ) := fun x j => ∑ i, e j i * x i with hL
  have hLm : Measurable L := measurable_pi_iff.2 fun j =>
    Finset.measurable_sum _ fun i _ => (measurable_const_mul _).comp (measurable_pi_apply i)
  have hmap := stdGaussianPi_map_orthonormal e horth
  set Mm : (Fin (n + 1) → ℝ) → (ι → ℝ) := fun y i => ∑ j, y j * e j i with hM
  have hMm : Measurable Mm := measurable_pi_iff.2 fun i =>
    Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul_const _
  have hrec : ∀ x, Mm (L x) = x := by
    intro x
    have h := bb.sum_repr' (WithLp.toLp 2 x : EuclideanSpace ℝ ι)
    funext i
    have hi := congrArg (fun z : EuclideanSpace ℝ ι => z.ofLp i) h
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [hL, he, dotProduct, star_trivial]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hL0 : ∀ x, L x 0 = ∑ i, u i * x i := by
    intro x
    simp only [hL, he, hb0, WithLp.ofLp_toLp]
  set β : Fin (n + 1) → ℝ := fun j => ∑ i, v i * e j i with hβ
  have hvL : ∀ x, ∑ i, v i * x i = ∑ j, β j * L x j := by
    intro x
    calc ∑ i, v i * x i = ∑ i, v i * Mm (L x) i := by rw [hrec x]
      _ = ∑ j, β j * L x j := by
        simp only [hM, hβ, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  set U := {y : Fin (n + 1) → ℝ | |y 0| ≤ a} with hUdef
  have hU : MeasurableSet U := measurableSet_le (by fun_prop) measurable_const
  set V := {y : Fin (n + 1) → ℝ | |∑ j, β j * y j| ≤ c} with hVdef
  have hV : MeasurableSet V := measurableSet_le (by fun_prop) measurable_const
  have hUL : {x : ι → ℝ | |∑ i, u i * x i| ≤ a} = L ⁻¹' U := by
    ext x
    simp only [hUdef, mem_ofPred_eq, mem_preimage, hL0]
  have hVL : {x : ι → ℝ | |∑ i, v i * x i| ≤ c} = L ⁻¹' V := by
    ext x
    simp only [hVdef, mem_ofPred_eq, mem_preimage, hvL]
  set P := Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1 with hP
  have htr : ∀ A, MeasurableSet A →
      (Measure.pi fun _ : ι => gaussianReal 0 1).real (L ⁻¹' A) = P.real A := by
    intro A hA
    rw [measureReal_def, measureReal_def, ← Measure.map_apply hLm hA, hmap]
  rw [hUL, hVL, ← Set.preimage_inter, htr U hU, htr V hV, htr _ (hU.inter hV)]
  set φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with hφ
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0
  set Q := (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1) with hQ
  have htr2 : ∀ A, MeasurableSet A → P.real A = Q.real (φ.symm ⁻¹' A) := by
    intro A hA
    have hpre : φ ⁻¹' (φ.symm ⁻¹' A) = A := by
      ext y
      simp only [mem_preimage, MeasurableEquiv.symm_apply_apply]
    rw [measureReal_def, measureReal_def, ← hmp.measure_preimage
      (φ.symm.measurable hA).nullMeasurableSet, hpre]
  rw [htr2 U hU, htr2 V hV, htr2 _ (hU.inter hV)]
  have hsymm0 : ∀ p : ℝ × (Fin n → ℝ), (φ.symm p) 0 = p.1 := by
    intro p
    simp [hφ, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hsymmS : ∀ (p : ℝ × (Fin n → ℝ)) (k : Fin n), (φ.symm p) k.succ = p.2 k := by
    intro p k
    simp [hφ, MeasurableEquiv.piFinSuccAbove_symm_apply]
  set γ : Fin n → ℝ := fun k => β k.succ with hγ
  have hUsec : φ.symm ⁻¹' U = {p : ℝ × (Fin n → ℝ) | |p.1| ≤ a} := by
    ext p
    simp only [mem_preimage, hUdef, mem_ofPred_eq, hsymm0]
  have hVsec : φ.symm ⁻¹' V = {p : ℝ × (Fin n → ℝ) | |β 0 * p.1 + ∑ k, γ k * p.2 k| ≤ c} := by
    ext p
    simp only [mem_preimage, hVdef, mem_ofPred_eq, Fin.sum_univ_succ, hsymm0, hsymmS, hγ]
  have hUm : MeasurableSet {p : ℝ × (Fin n → ℝ) | |p.1| ≤ a} :=
    measurableSet_le (by fun_prop) measurable_const
  set S := {p : ℝ × (Fin n → ℝ) | |β 0 * p.1 + ∑ k, γ k * p.2 k| ≤ c} with hSdef
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  rw [Set.preimage_inter, hUsec, hVsec, measureReal_prod_eq_integral hUm,
    measureReal_prod_eq_integral hS, measureReal_prod_eq_integral (hUm.inter hS)]
  set Pn := Measure.pi fun _ : Fin n => gaussianReal 0 1 with hPn
  set h : ℝ → ℝ := fun t => Pn.real (Prod.mk t ⁻¹' S) with hh
  have hhm : Measurable h := (measurable_measure_prodMk_left hS).ennreal_toReal
  -- the slice of the second slab is a window for `γ·r ~ N(0, ‖γ‖²)`
  have hslice : ∀ t : ℝ, h t = (gaussianReal 0 (.mk (∑ k, γ k ^ 2)
      (Finset.sum_nonneg fun k _ => sq_nonneg (γ k)))).real {z | |β 0 * t + z| ≤ c} := by
    intro t
    have hm : Measurable (fun r : Fin n → ℝ => ∑ k, γ k * r k) :=
      Finset.measurable_sum _ fun k _ => (measurable_const_mul _).comp (measurable_pi_apply k)
    have hset : Prod.mk t ⁻¹' S = (fun r : Fin n → ℝ => ∑ k, γ k * r k) ⁻¹'
        {z | |β 0 * t + z| ≤ c} := by
      ext r
      simp only [hSdef, mem_preimage, mem_ofPred_eq]
    show Pn.real (Prod.mk t ⁻¹' S) = _
    rw [hset, measureReal_def, measureReal_def, ← Measure.map_apply hm
      (measurableSet_le (by fun_prop) measurable_const), stdGaussianPi_map_sum_mul]
  have hanti : ∀ s s' : ℝ, |s| ≤ |s'| → h s' ≤ h s := by
    intro s s' hss'
    rw [hslice, hslice]
    refine gaussianReal_real_abs_add_le_anti _ hcneg ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hss' (abs_nonneg _)
  have hsecU : ∀ t : ℝ, Pn.real (Prod.mk t ⁻¹' {p : ℝ × (Fin n → ℝ) | |p.1| ≤ a})
      = {t : ℝ | |t| ≤ a}.indicator 1 t := by
    intro t
    by_cases hta : |t| ≤ a
    · rw [indicator_of_mem (show t ∈ {t : ℝ | |t| ≤ a} from hta)]
      have : Prod.mk t ⁻¹' {p : ℝ × (Fin n → ℝ) | |p.1| ≤ a} = univ := by
        ext r
        simp [hta]
      rw [this, probReal_univ, Pi.one_apply]
    · rw [indicator_of_notMem (show t ∉ {t : ℝ | |t| ≤ a} from hta)]
      have : Prod.mk t ⁻¹' {p : ℝ × (Fin n → ℝ) | |p.1| ≤ a} = ∅ := by
        ext r
        simp [hta]
      rw [this, measureReal_empty]
  have hsecUS : ∀ t : ℝ, Pn.real (Prod.mk t ⁻¹' ({p : ℝ × (Fin n → ℝ) | |p.1| ≤ a} ∩ S))
      = {t : ℝ | |t| ≤ a}.indicator 1 t * h t := by
    intro t
    by_cases hta : |t| ≤ a
    · rw [indicator_of_mem (show t ∈ {t : ℝ | |t| ≤ a} from hta), Pi.one_apply, one_mul]
      congr 1
      ext r
      simp [hta]
    · rw [indicator_of_notMem (show t ∉ {t : ℝ | |t| ≤ a} from hta), zero_mul]
      have : Prod.mk t ⁻¹' ({p : ℝ × (Fin n → ℝ) | |p.1| ≤ a} ∩ S) = ∅ := by
        ext r
        simp [hta]
      rw [this, measureReal_empty]
  simp_rw [hsecU, hsecUS]
  have hfm : Measurable ({t : ℝ | |t| ≤ a}.indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator (measurableSet_le (by fun_prop) measurable_const)
  refine integral_mul_integral_le_integral_mul (C := 1) (D := 1) hfm hhm
    (fun t => ?_) (fun t => ?_) (fun x y => ?_)
  · by_cases ht : t ∈ {t : ℝ | |t| ≤ a} <;> simp [indicator, ht]
  · rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  · have hind : ∀ s s' : ℝ, |s| ≤ |s'| → {t : ℝ | |t| ≤ a}.indicator (1 : ℝ → ℝ) s'
        ≤ {t : ℝ | |t| ≤ a}.indicator (1 : ℝ → ℝ) s := by
      intro s s' hss'
      by_cases hs' : |s'| ≤ a
      · have hs : |s| ≤ a := hss'.trans hs'
        simp [indicator, hs, hs']
      · by_cases hs : |s| ≤ a <;> simp [indicator, hs, hs']
    rcases le_total |x| |y| with hxy | hxy
    · exact mul_nonneg (sub_nonneg.2 (hind x y hxy)) (sub_nonneg.2 (hanti x y hxy))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hind y x hxy))
        (sub_nonpos.2 (hanti y x hxy))

end MechLib
