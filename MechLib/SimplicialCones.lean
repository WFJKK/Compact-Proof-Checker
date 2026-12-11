import MechLib.GaussianCones
import MechLib.TrigTaylor

/-!
# Probabilities of cones in three dimensions, from their rays

For `a b c : Fin 3 → ℝ` with `det3 a b c > 0`, `openCone3 a b c` is the set of combinations
`s • a + t • b + u • c` with `s, t, u > 0`. It is cut out by three half-spaces whose normals are
cross products (`openCone3_eq`):

    openCone3 a b c = {x | 0 < (b × c) · x ∧ 0 < (c × a) · x ∧ 0 < (a × b) · x},

so its probability under independent standard normal coordinates is `1/8` plus the sum of the three
arcsines of the cosines between those normals over `4π` (`stdGaussianPi_real_openCone3`). From
`ArcsinBound` certificates it is bounded below by `1/8 + (m₁ + m₂ + m₃)/8 + (r₁ + r₂ + r₃)/(4π)`
(`le_stdGaussianPi_real_openCone3`), and by a rational with `π` replaced by a bound
(`le_stdGaussianPi_real_openCone3_rat`). The same for three half-spaces given by their normals:
`le_stdGaussianPi_real_three_of_arcsinBound`.

Signs on a cone from its rays: a linear form that is `≥ 0` at the three rays is `≥ 0` on the cone,
and `> 0` there unless it is zero (`nonneg_of_mem_openCone3`, `pos_of_mem_openCone3`).

Disjoint cones and sums: two cones are disjoint when one nonzero linear form is `≥ 0` at the rays of
the first and `≤ 0` at the rays of the second (`disjoint_openCone3`). The cones
`openCone3 o (v i) (v (i + 1))` of a fan around `o` are pairwise disjoint when
`det3 o (v i) (v j) > 0` for all `i < j` (`pairwise_disjoint_fan`); a convex polygon of directions
with corners `v 0, ..., v k` in order is such a fan around `o = v 0`. A set's probability is at
least the sum over pairwise disjoint cones inside it (`sum_le_stdGaussianPi_real_of_openCone3`).
-/

namespace MechLib

open Real MeasureTheory ProbabilityTheory Finset

/-- The cross product of two vectors of `ℝ³`. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The determinant of three vectors of `ℝ³`: `a · (b × c)`. -/
def det3 (a b c : Fin 3 → ℝ) : ℝ := ∑ i, a i * cross3 b c i

/-- The open cone spanned by three vectors: their combinations with positive coefficients. -/
def openCone3 (a b c : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ s t u : ℝ, 0 < s ∧ 0 < t ∧ 0 < u ∧ x = s • a + t • b + u • c}

section Algebra

variable {a b c x f : Fin 3 → ℝ}

theorem det3_eq (a b c : Fin 3 → ℝ) : det3 a b c =
    a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2)
      + a 2 * (b 0 * c 1 - b 1 * c 0) := by
  simp [det3, cross3, Fin.sum_univ_three]

theorem det3_rotate (a b c : Fin 3 → ℝ) : det3 b c a = det3 a b c := by
  simp only [det3_eq]
  ring

theorem det3_swap (a b c : Fin 3 → ℝ) : det3 a c b = -det3 a b c := by
  simp only [det3_eq]
  ring

theorem det3_self_left (a b : Fin 3 → ℝ) : det3 a b a = 0 := by
  simp only [det3_eq]
  ring

theorem det3_self_right (a b : Fin 3 → ℝ) : det3 a b b = 0 := by
  simp only [det3_eq]
  ring

/-- A linear form applied to `y` through the cross product: `(a × b) · y = det3 y a b`. -/
theorem sum_cross3_mul (a b y : Fin 3 → ℝ) : ∑ i, cross3 a b i * y i = det3 y a b := by
  simp [det3_eq, cross3, Fin.sum_univ_three]
  ring

/-- Cramer: `det3 a b c • x` in the basis `a, b, c`, with coefficients from the cross products. -/
theorem det3_smul_eq (a b c x : Fin 3 → ℝ) :
    det3 a b c • x = (∑ i, cross3 b c i * x i) • a + (∑ i, cross3 c a i * x i) • b
      + (∑ i, cross3 a b i * x i) • c := by
  funext k
  fin_cases k <;> simp [det3_eq, cross3, Fin.sum_univ_three] <;> ring

/-- The dual of Cramer: a vector `f` from its values at `a, b, c`. -/
theorem det3_smul_eq_dual (a b c f : Fin 3 → ℝ) :
    det3 a b c • f = (∑ i, f i * a i) • cross3 b c + (∑ i, f i * b i) • cross3 c a
      + (∑ i, f i * c i) • cross3 a b := by
  funext k
  fin_cases k <;> simp [det3_eq, cross3, Fin.sum_univ_three] <;> ring

private theorem sum_mul_comb (f a b c : Fin 3 → ℝ) (s t u : ℝ) :
    ∑ i, f i * (s • a + t • b + u • c) i
      = s * ∑ i, f i * a i + t * ∑ i, f i * b i + u * ∑ i, f i * c i := by
  simp [Fin.sum_univ_three]
  ring

/-- A linear form that is `≥ 0` at the three rays is `≥ 0` on the cone. -/
theorem nonneg_of_mem_openCone3 (ha : 0 ≤ ∑ i, f i * a i) (hb : 0 ≤ ∑ i, f i * b i)
    (hc : 0 ≤ ∑ i, f i * c i) (hx : x ∈ openCone3 a b c) : 0 ≤ ∑ i, f i * x i := by
  obtain ⟨s, t, u, hs, ht, hu, rfl⟩ := hx
  rw [sum_mul_comb]
  positivity

/-- A nonzero linear form that is `≥ 0` at the three rays of a cone with `det3 a b c ≠ 0` is `> 0`
    on it. -/
theorem pos_of_mem_openCone3 (hdet : det3 a b c ≠ 0) (hf : f ≠ 0) (ha : 0 ≤ ∑ i, f i * a i)
    (hb : 0 ≤ ∑ i, f i * b i) (hc : 0 ≤ ∑ i, f i * c i) (hx : x ∈ openCone3 a b c) :
    0 < ∑ i, f i * x i := by
  obtain ⟨s, t, u, hs, ht, hu, rfl⟩ := hx
  rw [sum_mul_comb]
  by_contra hneg
  have h0 : s * ∑ i, f i * a i + t * ∑ i, f i * b i + u * ∑ i, f i * c i = 0 := by
    have := mul_nonneg hs.le ha
    have := mul_nonneg ht.le hb
    have := mul_nonneg hu.le hc
    linarith [not_lt.mp hneg]
  have za : ∑ i, f i * a i = 0 := by
    nlinarith [mul_nonneg hs.le ha, mul_nonneg ht.le hb, mul_nonneg hu.le hc]
  have zb : ∑ i, f i * b i = 0 := by
    nlinarith [mul_nonneg hs.le ha, mul_nonneg ht.le hb, mul_nonneg hu.le hc]
  have zc : ∑ i, f i * c i = 0 := by
    nlinarith [mul_nonneg hs.le ha, mul_nonneg ht.le hb, mul_nonneg hu.le hc]
  have hd := det3_smul_eq_dual a b c f
  rw [za, zb, zc] at hd
  simp only [zero_smul, add_zero] at hd
  exact hf ((smul_eq_zero.mp hd).resolve_left hdet)

/-- With `det3 a b c > 0`, the open cone is the intersection of three open half-spaces, with the
    cross products as normals. -/
theorem openCone3_eq (hdet : 0 < det3 a b c) :
    openCone3 a b c = {x | 0 < ∑ i, cross3 b c i * x i ∧ 0 < ∑ i, cross3 c a i * x i ∧
      0 < ∑ i, cross3 a b i * x i} := by
  ext x
  constructor
  · rintro ⟨s, t, u, hs, ht, hu, rfl⟩
    have e1 : ∑ i, cross3 b c i * (s • a + t • b + u • c) i = s * det3 a b c := by
      simp [det3_eq, cross3, Fin.sum_univ_three]
      ring
    have e2 : ∑ i, cross3 c a i * (s • a + t • b + u • c) i = t * det3 a b c := by
      simp [det3_eq, cross3, Fin.sum_univ_three]
      ring
    have e3 : ∑ i, cross3 a b i * (s • a + t • b + u • c) i = u * det3 a b c := by
      simp [det3_eq, cross3, Fin.sum_univ_three]
      ring
    simp only [Set.mem_ofPred_eq]
    rw [e1, e2, e3]
    exact ⟨mul_pos hs hdet, mul_pos ht hdet, mul_pos hu hdet⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(∑ i, cross3 b c i * x i) / det3 a b c, (∑ i, cross3 c a i * x i) / det3 a b c,
      (∑ i, cross3 a b i * x i) / det3 a b c, div_pos h1 hdet, div_pos h2 hdet, div_pos h3 hdet, ?_⟩
    have h := det3_smul_eq a b c x
    funext k
    have hk := congrFun h k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk ⊢
    field_simp
    linarith

theorem cross3_ne_zero_of_det3 (hdet : det3 a b c ≠ 0) :
    cross3 b c ≠ 0 ∧ cross3 c a ≠ 0 ∧ cross3 a b ≠ 0 := by
  refine ⟨fun h => hdet ?_, fun h => hdet ?_, fun h => hdet ?_⟩
  · simp [det3, h]
  · rw [← det3_rotate a b c, det3, h]
    simp
  · rw [← det3_rotate a b c, ← det3_rotate b c a, det3, h]
    simp

theorem measurableSet_openCone3 (hdet : 0 < det3 a b c) : MeasurableSet (openCone3 a b c) := by
  rw [openCone3_eq hdet]
  have m : ∀ w : Fin 3 → ℝ, Measurable fun x : Fin 3 → ℝ => ∑ i, w i * x i := fun w =>
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  exact ((measurableSet_lt measurable_const (m _)).inter
    ((measurableSet_lt measurable_const (m _)).inter (measurableSet_lt measurable_const (m _))))

end Algebra

section Disjoint

variable {a b c a' b' c' f : Fin 3 → ℝ}

/-- Two cones are disjoint when one nonzero linear form is `≥ 0` at the rays of the first and `≤ 0`
    at the rays of the second, whose determinant is not zero. -/
theorem disjoint_openCone3 (hdet' : det3 a' b' c' ≠ 0) (hf : f ≠ 0)
    (h : 0 ≤ ∑ i, f i * a i ∧ 0 ≤ ∑ i, f i * b i ∧ 0 ≤ ∑ i, f i * c i)
    (h' : ∑ i, f i * a' i ≤ 0 ∧ ∑ i, f i * b' i ≤ 0 ∧ ∑ i, f i * c' i ≤ 0) :
    Disjoint (openCone3 a b c) (openCone3 a' b' c') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have p := nonneg_of_mem_openCone3 h.1 h.2.1 h.2.2 hx
  have neg : ∀ y : Fin 3 → ℝ, ∑ i, (-f) i * y i = -∑ i, f i * y i := fun y => by
    simp [Finset.sum_neg_distrib]
  have q := pos_of_mem_openCone3 (f := -f) hdet' (neg_ne_zero.mpr hf)
    (by rw [neg]; linarith [h'.1]) (by rw [neg]; linarith [h'.2.1])
    (by rw [neg]; linarith [h'.2.2]) hx'
  rw [neg] at q
  linarith

/-- The cones of a fan around `o` with rays `v 0, ..., v k` are pairwise disjoint when
    `det3 o (v i) (v j) > 0` for all `i < j ≤ k`. -/
theorem pairwise_disjoint_fan (o : Fin 3 → ℝ) (v : ℕ → Fin 3 → ℝ) (k : ℕ)
    (h : ∀ i j, i < j → j ≤ k → 0 < det3 o (v i) (v j)) :
    ((Finset.range k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun i => openCone3 o (v i) (v (i + 1)) := by
  -- for `i < j`, the form `y ↦ det3 o (v (i + 1)) y` is `≤ 0` at the rays of cone `i` and `≥ 0`
  -- at those of cone `j`
  have key : ∀ i j, i < j → j < k →
      Disjoint (openCone3 o (v j) (v (j + 1))) (openCone3 o (v i) (v (i + 1))) := by
    intro i j hij hj
    set f := cross3 o (v (i + 1)) with hfdef
    have hfy : ∀ y, ∑ l, f l * y l = det3 o (v (i + 1)) y := fun y => by
      simp [hfdef, det3_eq, cross3, Fin.sum_univ_three]
      ring
    have hi : det3 o (v (i + 1)) (v i) < 0 := by
      rw [det3_swap]
      linarith [h i (i + 1) (by lia) (by lia)]
    have hf : f ≠ 0 := by
      intro h0
      have := hfy (v i)
      rw [h0] at this
      simp at this
      linarith
    have hdet : det3 o (v i) (v (i + 1)) ≠ 0 := (h i (i + 1) (by lia) (by lia)).ne'
    refine disjoint_openCone3 hdet hf ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
    · rw [hfy, det3_self_left]
    · rw [hfy]
      rcases (Nat.lt_or_ge (i + 1) j) with hlt | hge
      · exact (h (i + 1) j hlt hj.le).le
      · have : j = i + 1 := by lia
        rw [this, det3_self_right]
    · rw [hfy]
      exact (h (i + 1) (j + 1) (by lia) (by lia)).le
    · rw [hfy, det3_self_left]
    · rw [hfy]
      exact hi.le
    · rw [hfy, det3_self_right]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact (key i j hlt hj).symm
  · exact key j i hgt hi

end Disjoint

section Measure

variable {a b c : Fin 3 → ℝ}

/-- The probability of an open cone of `ℝ³` with `det3 a b c > 0` under independent standard normal
    coordinates: `1/8` plus the three arcsines of the cosines between the normals `b × c`, `c × a`,
    `a × b`, over `4π`. -/
theorem stdGaussianPi_real_openCone3 (hdet : 0 < det3 a b c) :
    (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).real (openCone3 a b c)
      = 1 / 8 + (arcsin ((∑ i, cross3 b c i * cross3 c a i) /
            (√(∑ i, cross3 b c i ^ 2) * √(∑ i, cross3 c a i ^ 2)))
          + arcsin ((∑ i, cross3 b c i * cross3 a b i) /
            (√(∑ i, cross3 b c i ^ 2) * √(∑ i, cross3 a b i ^ 2)))
          + arcsin ((∑ i, cross3 c a i * cross3 a b i) /
            (√(∑ i, cross3 c a i ^ 2) * √(∑ i, cross3 a b i ^ 2)))) / (4 * π) := by
  obtain ⟨h1, h2, h3⟩ := cross3_ne_zero_of_det3 hdet.ne'
  rw [openCone3_eq hdet]
  exact stdGaussianPi_real_three h1 h2 h3

/-- Three half-spaces through the origin, bounded below by `ArcsinBound` certificates:
    `1/8 + (m₁ + m₂ + m₃)/8 + (r₁ + r₂ + r₃)/(4π)`. -/
theorem le_stdGaussianPi_real_three_of_arcsinBound {ι : Type*} [Fintype ι] {u v w : ι → ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) {m₁ m₂ m₃ : ℤ} {r₁ r₂ r₃ : ℝ}
    (h₁ : ArcsinBound (∑ i, u i * v i) (∑ i, u i ^ 2) (∑ i, v i ^ 2) m₁ r₁)
    (h₂ : ArcsinBound (∑ i, u i * w i) (∑ i, u i ^ 2) (∑ i, w i ^ 2) m₂ r₂)
    (h₃ : ArcsinBound (∑ i, v i * w i) (∑ i, v i ^ 2) (∑ i, w i ^ 2) m₃ r₃) :
    1 / 8 + ((m₁ + m₂ + m₃ : ℤ) : ℝ) / 8 + (r₁ + r₂ + r₃) / (4 * π) ≤
      (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | 0 < ∑ i, u i * x i ∧ 0 < ∑ i, v i * x i ∧ 0 < ∑ i, w i * x i} := by
  rw [stdGaussianPi_real_three hu hv hw]
  have e₁ := le_arcsin_corr_of_arcsinBound hu hv h₁
  have e₂ := le_arcsin_corr_of_arcsinBound hu hw h₂
  have e₃ := le_arcsin_corr_of_arcsinBound hv hw h₃
  have hπ : 0 < π := Real.pi_pos
  have key : ((m₁ + m₂ + m₃ : ℤ) : ℝ) / 8 + (r₁ + r₂ + r₃) / (4 * π)
      = ((m₁ : ℝ) * (π / 2) + r₁ + ((m₂ : ℝ) * (π / 2) + r₂) + ((m₃ : ℝ) * (π / 2) + r₃))
          / (4 * π) := by
    push_cast
    field_simp
    ring
  rw [add_assoc, key]
  gcongr

/-- An open cone of `ℝ³` with `det3 a b c > 0`, bounded below by `ArcsinBound` certificates for the
    cosines between its normals. -/
theorem le_stdGaussianPi_real_openCone3 (hdet : 0 < det3 a b c) {m₁ m₂ m₃ : ℤ} {r₁ r₂ r₃ : ℝ}
    (h₁ : ArcsinBound (∑ i, cross3 b c i * cross3 c a i) (∑ i, cross3 b c i ^ 2)
      (∑ i, cross3 c a i ^ 2) m₁ r₁)
    (h₂ : ArcsinBound (∑ i, cross3 b c i * cross3 a b i) (∑ i, cross3 b c i ^ 2)
      (∑ i, cross3 a b i ^ 2) m₂ r₂)
    (h₃ : ArcsinBound (∑ i, cross3 c a i * cross3 a b i) (∑ i, cross3 c a i ^ 2)
      (∑ i, cross3 a b i ^ 2) m₃ r₃) :
    1 / 8 + ((m₁ + m₂ + m₃ : ℤ) : ℝ) / 8 + (r₁ + r₂ + r₃) / (4 * π) ≤
      (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).real (openCone3 a b c) := by
  obtain ⟨n1, n2, n3⟩ := cross3_ne_zero_of_det3 hdet.ne'
  rw [openCone3_eq hdet]
  exact le_stdGaussianPi_real_three_of_arcsinBound n1 n2 n3 h₁ h₂ h₃

/-- `le_stdGaussianPi_real_openCone3` with a rational left side: `π` replaced by a bound. -/
theorem le_stdGaussianPi_real_openCone3_rat (hdet : 0 < det3 a b c) {m₁ m₂ m₃ : ℤ}
    {r₁ r₂ r₃ : ℝ}
    (h₁ : ArcsinBound (∑ i, cross3 b c i * cross3 c a i) (∑ i, cross3 b c i ^ 2)
      (∑ i, cross3 c a i ^ 2) m₁ r₁)
    (h₂ : ArcsinBound (∑ i, cross3 b c i * cross3 a b i) (∑ i, cross3 b c i ^ 2)
      (∑ i, cross3 a b i ^ 2) m₂ r₂)
    (h₃ : ArcsinBound (∑ i, cross3 c a i * cross3 a b i) (∑ i, cross3 c a i ^ 2)
      (∑ i, cross3 a b i ^ 2) m₃ r₃) :
    1 / 8 + ((m₁ + m₂ + m₃ : ℤ) : ℝ) / 8 + (r₁ + r₂ + r₃) /
        (4 * (if 0 ≤ r₁ + r₂ + r₃ then (3.141593 : ℝ) else 3.141592)) ≤
      (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).real (openCone3 a b c) :=
  le_trans (by linarith [div_four_pi_ge (r₁ + r₂ + r₃)])
    (le_stdGaussianPi_real_openCone3 hdet h₁ h₂ h₃)

/-- A set's probability is at least the sum over pairwise disjoint open cones inside it. -/
theorem sum_le_stdGaussianPi_real_of_openCone3 {κ : Type*} {s : Finset κ}
    {a b c : κ → Fin 3 → ℝ} {S : Set (Fin 3 → ℝ)}
    (hdet : ∀ k ∈ s, 0 < det3 (a k) (b k) (c k))
    (hd : (s : Set κ).PairwiseDisjoint fun k => openCone3 (a k) (b k) (c k))
    (hS : ∀ k ∈ s, openCone3 (a k) (b k) (c k) ⊆ S) :
    ∑ k ∈ s, (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).real (openCone3 (a k) (b k) (c k))
      ≤ (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).real S := by
  rw [← measureReal_biUnion_finset hd fun k hk => measurableSet_openCone3 (hdet k hk)]
  exact measureReal_mono (Set.iUnion₂_subset hS)

end Measure

end MechLib
