import CompactCheck.GeneralSound
import CompactCheck.SemanticsReal
import CompactCheck.GeneralRealDef

/-!
# Networks on real inputs: the rule for a box

The general checker of `General.lean` already computes with interval tensors and takes any interval tensor as
its input. So it gives a rule for real inputs for nothing: start it from a box, one interval per position, and
apply the margin test to the output (`realBox`, GeneralRealDef.lean). Every real input of the box then has its
strict maximum at the tested output (`realBox_correct`): the proof is the general checker's, operation by
operation, with the input's case replaced.
-/

namespace CompactCheck

/-! ## The general checker on an interval input -/

/-- Each operation keeps the relation between the checker's values and the real values, when the checker's
    input is an interval tensor that encloses the real input. -/
theorem gevalOpIn_sim {g : Graph} {w : Weights ℚ} {dw : DWeights} (hdw : dweights w = some dw)
    {u : DT} {inp : Tensor ℝ} (hu : u.Encl inp) {vals : Array GVal} {rvals : Array (Tensor ℝ)}
    {op : Op} (hr : ArgsRel g [] vals rvals op.args) {v : GVal}
    (h : gevalOp g dw (.dt u) vals op = some v) :
    ∃ t, semOpIn g (realWeights w) inp rvals op = some t ∧ GRel g [] v t := by
  cases op <;> first
    | exact gevalOp_sim hdw (x := []) (input := GVal.box [])
        (show InputRel g [] (GVal.box []) from rfl) hr h
    | (simp only [gevalOp, Option.some.injEq] at h
       subst h
       exact ⟨inp, rfl, hu⟩)

theorem gevalOpsIn_sim {g : Graph} {w : Weights ℚ} {dw : DWeights} (hdw : dweights w = some dw)
    {u : DT} {inp : Tensor ℝ} (hu : u.Encl inp) :
    ∀ {ops : List Op} {vals vals' : Array GVal} {rvals : Array (Tensor ℝ)},
      ARel (GRel g []) vals rvals → gevalOps g dw (.dt u) ops vals = some vals' →
      ∃ rvals', semOpsIn g (realWeights w) inp ops rvals = some rvals' ∧
        ARel (GRel g []) vals' rvals'
  | [], vals, vals', rvals, hr, h => by
    simp only [gevalOps, Option.some.injEq] at h
    subst h
    exact ⟨rvals, rfl, hr⟩
  | op :: ops, vals, vals', rvals, hr, h => by
    simp only [gevalOps] at h
    cases hv : gevalOp g dw (.dt u) vals op with
    | none => simp [hv] at h
    | some v =>
      simp only [hv] at h
      obtain ⟨t, ht, hvt⟩ := gevalOpIn_sim hdw hu (hr.args _) hv
      obtain ⟨rvals', h', hr'⟩ := gevalOpsIn_sim hdw hu (hr.push hvt) h
      exact ⟨rvals', by simp only [semOpsIn, ht]; exact h', hr'⟩

/-- The logits the checker computes from an interval input enclose the real logits of every real input the
    interval input encloses. -/
theorem gevalGraphIn_sim {g : Graph} {w : Weights ℚ} {dw : DWeights} (hdw : dweights w = some dw)
    {u : DT} {inp : Tensor ℝ} (hu : u.Encl inp) {out : DT}
    (h : gevalGraph g dw (.dt u) = some out) :
    ∃ t, semGraphIn g (realWeights w) inp = some t ∧ out.Encl t := by
  unfold gevalGraph at h
  cases hv : gevalOps g dw (.dt u) g.nodes #[] with
  | none => simp [hv] at h
  | some vals =>
    simp only [hv] at h
    obtain ⟨rvals, hrv, hr⟩ := gevalOpsIn_sim hdw hu (ARel.empty _) hv
    obtain ⟨t, ht, henc⟩ := tensor_sim hr h
    exact ⟨t, by simp only [semGraphIn, hrv, ht], henc⟩

/-! ## A box of real inputs -/

theorem DT.ofRat_exact {t : Tensor ℚ} {v : DT} (h : DT.ofRat t = some v) : v.exact = true := by
  unfold DT.ofRat at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  subst h
  rfl

/-- The box's interval tensor encloses every real input of the box. -/
theorem boxDT_encl {lo hi : Array ℚ} {u : DT} (h : boxDT lo hi = some u) {x : Array ℝ}
    (hx : x.size = lo.size)
    (hb : ∀ i < lo.size, ((lo.getD i 0 : ℚ) : ℝ) ≤ x.getD i 0 ∧ x.getD i 0 ≤ ((hi.getD i 0 : ℚ) : ℝ)) :
    u.Encl (numbersTensor x) := by
  unfold boxDT at h
  split_ifs at h with hsz
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  have henc := DT.ofRat_encl hv
  have hex := DT.ofRat_exact hv
  have hval : ∀ j, ((⟨[lo.size + hi.size], lo ++ hi⟩ : Tensor ℚ).map fun q : ℚ => (q : ℝ)).get j =
      dv (mget v.lo j) v.e := fun j => henc.eq_of_exact hex j
  have hn : shapeSize [1, lo.size, 1] = lo.size := by simp [shapeSize]
  refine DT.Encl.mk (by simp [numbersTensor, hx]) (by simp [numbersTensor, hn, hx]) (by simp [hn])
    (by simp [hn]) (by simp) ?_
  intro j hj
  simp only [hn] at hj
  simp only [mget_map_range _ _ hj]
  rw [← hval j, ← hval (lo.size + j)]
  have e1 : ((⟨[lo.size + hi.size], lo ++ hi⟩ : Tensor ℚ).map fun q : ℚ => (q : ℝ)).get j =
      ((lo.getD j 0 : ℚ) : ℝ) := by
    simp [Tensor.map, Tensor.get, Array.getD_eq_getD_getElem?, Array.getElem?_append, hj]
  have e2 : ((⟨[lo.size + hi.size], lo ++ hi⟩ : Tensor ℚ).map fun q : ℚ => (q : ℝ)).get (lo.size + j) =
      ((hi.getD j 0 : ℚ) : ℝ) := by
    have hj2 : j < hi.size := by omega
    simp [Tensor.map, Tensor.get, Array.getD_eq_getD_getElem?, hj2]
  rw [e1, e2]
  exact hb j hj

/-- **Every real input of a box the rule accepts has its strict maximum at output `l`.** -/
theorem realBox_correct {g : Graph} {w : Weights ℚ} {dw : DWeights} (hdw : dweights w = some dw)
    {lo hi : Array ℚ} {l : ℕ} (h : realBox g dw lo hi l = some true) {x : Array ℝ}
    (hx : x.size = lo.size)
    (hb : ∀ i < lo.size, ((lo.getD i 0 : ℚ) : ℝ) ≤ x.getD i 0 ∧ x.getD i 0 ≤ ((hi.getD i 0 : ℚ) : ℝ)) :
    ∃ out : Tensor ℝ, semGraphIn g (realWeights w) (numbersTensor x) = some out ∧
      out.shape = [1, out.data.size] ∧ l < out.data.size ∧
      ∀ j < out.data.size, j ≠ l → out.get j < out.get l := by
  unfold realBox at h
  cases hu : boxDT lo hi with
  | none => simp [hu] at h
  | some u =>
    cases ho : gevalGraph g dw (.dt u) with
    | none => simp [hu, ho] at h
    | some out =>
      simp only [hu, ho, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨t, ht, henc⟩ := gevalGraphIn_sim hdw (boxDT_encl hu hx hb) ho
      obtain ⟨hs, hl, hlt⟩ := marginTest_correct henc h
      exact ⟨t, ht, hs, hl, hlt⟩

end CompactCheck
