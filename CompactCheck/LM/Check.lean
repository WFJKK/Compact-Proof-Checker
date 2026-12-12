import CompactCheck.LM.IVSound
import CompactCheck.LM.Rel
import CompactCheck.LM.Spec

/-!
# Certified bounds on a language model's loss

`lossBounds` runs the forward pass and the loss over fixed-point intervals (`LM/IV.lean`) on every
sequence of the dataset and returns rational bounds `(lo, hi)` on the total loss.
`lossBounds_sound`: then the weights and the dataset are well formed and
`lo ≤ realTotalLoss ≤ hi`, the loss of the spec (`LM/Spec.lean`), over the reals. This is brute
force: one forward pass per sequence, with no use of what the model does.

The proof is short because the interval forward pass and the real one are the same code over two
number types (`LM/Model.lean`): every operation on intervals encloses the real one
(`respects_encl`, from `LM/IVSound.lean`), so the whole forward pass does (`totalLoss_rel`,
`LM/Rel.lean`).
-/

namespace CompactCheck.LM

/-- Intervals enclose: every operation carries `Encl`. -/
theorem respects_encl : Respects (α := IV) (β := ℝ) Encl where
  zero := by
    change Encl (IV.iv 0 0) 0
    rw [IV.encl_iv]
    simp
  add := fun h1 h2 => IV.encl_add h1 h2
  mul := fun h1 h2 => IV.encl_mul h1 h2
  neg := fun h => IV.encl_neg h
  ofRat := fun q => IV.encl_ofRat q
  dot := fun h1 h2 => IV.encl_dot h1 h2
  larger := fun h1 h2 => IV.encl_larger h1 h2
  exp := fun h => IV.encl_exp h
  log := fun h => IV.encl_log h
  rsqrt := fun h => IV.encl_rsqrt h
  div := fun h1 h2 => IV.encl_div h1 h2
  tanh := fun h => IV.encl_tanh h
  geluC := IV.encl_geluC

/-- The weights as fixed-point intervals, each rounded outwards. -/
def ivParams (P : Params ℚ) : Params IV := P.map IV.ofRat

/-- The total loss over intervals: what `lossBounds` computes. -/
def ivTotalLoss (cfg : Config) (P : Params ℚ) (data : List (List ℕ)) : IV :=
  totalLoss cfg (ivParams P) data

/-- Bounds `(lo, hi)` on the total loss, if the weights and the dataset are well formed and the
    intervals stay finite. -/
def lossBounds (cfg : Config) (P : Params ℚ) (data : List (List ℕ)) : Option (ℚ × ℚ) :=
  if WellFormed cfg P data then
    match (ivTotalLoss cfg P data).val with
    | some (l, h) => some ((l : ℚ) / 2 ^ lmPrec, (h : ℚ) / 2 ^ lmPrec)
    | none => none
  else none

/-- The interval total loss encloses the real one. -/
theorem encl_ivTotalLoss (cfg : Config) (P : Params ℚ) (data : List (List ℕ)) :
    Encl (ivTotalLoss cfg P data) (realTotalLoss cfg P data) :=
  totalLoss_rel respects_encl cfg (paramsRel_map (g := fun q : ℚ => (q : ℝ))
    (fun q => IV.encl_ofRat q) P) data

theorem lossBounds_sound {cfg : Config} {P : Params ℚ} {data : List (List ℕ)} {lo hi : ℚ}
    (h : lossBounds cfg P data = some (lo, hi)) :
    WellFormed cfg P data ∧ (lo : ℝ) ≤ realTotalLoss cfg P data ∧
      realTotalLoss cfg P data ≤ hi := by
  unfold lossBounds at h
  split_ifs at h with hw
  have he := encl_ivTotalLoss cfg P data
  revert he h
  generalize ivTotalLoss cfg P data = r
  obtain ⟨_ | ⟨l, u⟩⟩ := r
  · intro h; simp at h
  intro h he
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨h1, h2⟩ := he
  have hU := IV.U_pos
  refine ⟨hw, ?_, ?_⟩
  · push_cast
    rw [div_le_iff₀ hU]
    exact h1
  · push_cast
    rw [le_div_iff₀ hU]
    exact h2

/-- The claim of a run on a language model: the weights and the dataset are well formed and the
    total loss is at most `B`. -/
theorem loss_le_of_lossBounds {cfg : Config} {P : Params ℚ} {data : List (List ℕ)} {lo hi : ℚ}
    (h : lossBounds cfg P data = some (lo, hi)) :
    WellFormed cfg P data ∧ realTotalLoss cfg P data ≤ hi :=
  ⟨(lossBounds_sound h).1, (lossBounds_sound h).2.2⟩

end CompactCheck.LM
