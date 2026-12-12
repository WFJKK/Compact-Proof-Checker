import CompactCheck.LM.IVSound
import CompactCheck.LM.Rel
import CompactCheck.LM.Spec

/-!
# Certified bounds on a language model's loss

`lossBounds F` runs the forward pass and the loss over fixed-point intervals at precision `F`
(`LM/IV.lean`) on every sequence of the dataset and returns rational bounds `(lo, hi)` on the total
loss. Large models keep their matrices packed instead (`LM/Packed.lean`).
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
theorem respects_encl {F : ℕ} : Respects (α := IV F) (β := ℝ) Encl where
  zero := by
    change Encl (IV.iv 0 0 : IV F) 0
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

/-- The weights as fixed-point intervals at precision `F`, each rounded outwards. -/
def ivParams (F : ℕ) (P : QParams) : Params (IV F) (List (List (IV F))) :=
  P.map IV.ofRat (·.map (·.map IV.ofRat))

/-- The total loss over intervals: what `lossBounds` computes. -/
def ivTotalLoss (F : ℕ) (cfg : Config) (P : QParams) (data : List (List ℕ)) : IV F :=
  totalLoss cfg (ivParams F P) data

/-- Bounds `(lo, hi)` on the total loss, if the weights and the dataset are well formed and the
    intervals stay finite. -/
def lossBounds (F : ℕ) (cfg : Config) (P : QParams) (data : List (List ℕ)) : Option (ℚ × ℚ) :=
  if WellFormed cfg P data then
    match (ivTotalLoss F cfg P data).val with
    | some (l, h) => some ((l : ℚ) / 2 ^ F, (h : ℚ) / 2 ^ F)
    | none => none
  else none

/-- The interval total loss encloses the real one. -/
theorem encl_ivTotalLoss (F : ℕ) (cfg : Config) (P : QParams) (data : List (List ℕ)) :
    Encl (ivTotalLoss F cfg P data) (realTotalLoss cfg P data) := by
  have hP : ParamsRel Encl (List.Forall₂ (List.Forall₂ Encl)) (ivParams F P) (realParams P) :=
    paramsRel_map (fun q => IV.encl_ofRat q)
      (fun W => forall₂_rows_of (fun q => IV.encl_ofRat q) W) P
  exact totalLoss_rel respects_encl (listMat_respects respects_encl) cfg hP data

theorem lossBounds_sound {F : ℕ} {cfg : Config} {P : QParams} {data : List (List ℕ)} {lo hi : ℚ}
    (h : lossBounds F cfg P data = some (lo, hi)) :
    WellFormed cfg P data ∧ (lo : ℝ) ≤ realTotalLoss cfg P data ∧
      realTotalLoss cfg P data ≤ hi := by
  unfold lossBounds at h
  split_ifs at h with hw
  have he := encl_ivTotalLoss F cfg P data
  revert he h
  generalize ivTotalLoss F cfg P data = r
  obtain ⟨_ | ⟨l, u⟩⟩ := r
  · intro h; simp at h
  intro h he
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨h1, h2⟩ := he
  have hU := (IV.U_pos (F := F))
  refine ⟨hw, ?_, ?_⟩
  · push_cast
    rw [div_le_iff₀ hU]
    exact h1
  · push_cast
    rw [le_div_iff₀ hU]
    exact h2

/-- The claim of a run on a language model: the weights and the dataset are well formed and the
    total loss is at most `B`. -/
theorem loss_le_of_lossBounds {F : ℕ} {cfg : Config} {P : QParams} {data : List (List ℕ)}
    {lo hi : ℚ} (h : lossBounds F cfg P data = some (lo, hi)) :
    WellFormed cfg P data ∧ realTotalLoss cfg P data ≤ hi :=
  ⟨(lossBounds_sound h).1, (lossBounds_sound h).2.2⟩

end CompactCheck.LM
