import Mathlib.Data.List.Forall2
import Mathlib.Algebra.BigOperators.Group.List.Basic
import CompactCheck.SemanticsReal
import CompactCheck.Spec
import CompactCheck.CorrectReal

/-!
# The checker kit: what the graph computes

What every operation of a graph returns, stated once, for any number type. A tensor is written as
`Tensor.ofFn s F`: the tensor of shape `s` whose entry at multi-index `i` is `F i` (the form in
which `Semantics.lean` defines every operation). `InBounds s i` says that `i` is a multi-index of
shape `s`.

- Multi-indices: `ravel` and `unravel` are inverse on multi-indices of a shape and on positions
  below its size (`unravel_ravel`, `ravel_unravel`, `ravel_lt`, `inBounds_unravel`).
- Tensors: an entry of `Tensor.ofFn s F` is `F` at that multi-index (`entry_ofFn`, `get_ofFn`);
  two `ofFn` agree when their functions agree on multi-indices (`ofFn_congr`); every tensor whose
  size fits its shape is the `ofFn` of its entries (`ofFn_entry`); `map` acts on the function
  (`map_ofFn`).
- Operations on `ofFn` arguments return an `ofFn` with the formula of `Semantics.lean`, the
  arguments read at multi-indices that are in bounds: entrywise operations with broadcasting
  (`broadcastOp_ofFn`; `broadcastOp_ofFn_same` for one shape), `matmulOp` of two matrices and of
  a batch of matrices by a matrix (`matmulOp_ofFn_two`, `matmulOp_ofFn_batch`), indexing
  (`indexOp_ofFn`), the transpose (`transposeOp_ofFn`), softmax (`softmaxOp_ofFn`), and the
  inputs (`numbersTensor_eq_ofFn`, `oneHotInput_eq_ofFn`).
- Running a graph: one operation at a time (`semOps_cons`, `semOpsIn_cons`), what each operation
  reads from the earlier results (`semOp_binary`, `semOp_matmul`, ...), and the output
  (`semGraph_eq`, `semGraphIn_eq`).
- Right answers: `Correct` and `CorrectAt` from the output and the margins of the label's logit
  (`correct_of_output`, `correctAt_of_output`, `correctAt_of_logits`).

Theorems only: nothing here is a counted operation, and nothing names a network.
-/

namespace CompactCheck.Kit

open CompactCheck

/-! ## Multi-indices -/

/-- `i` is a multi-index of a tensor of shape `s`: one index per dimension, each below it. -/
def InBounds (s i : List Nat) : Prop := List.Forall₂ (· < ·) i s

theorem inBounds_nil : InBounds [] [] := List.Forall₂.nil

theorem inBounds_cons {d k : Nat} {s i : List Nat} :
    InBounds (d :: s) (k :: i) ↔ k < d ∧ InBounds s i :=
  List.forall₂_cons

theorem InBounds.length_eq {s i : List Nat} (h : InBounds s i) : i.length = s.length :=
  List.Forall₂.length_eq h

theorem inBounds_two {a b i j : Nat} : InBounds [a, b] [i, j] ↔ i < a ∧ j < b := by
  simp [InBounds]

theorem inBounds_three {a b c i j k : Nat} :
    InBounds [a, b, c] [i, j, k] ↔ i < a ∧ j < b ∧ k < c := by
  simp [InBounds]

theorem shapeSize_nil : shapeSize [] = 1 := rfl

theorem shapeSize_cons (d : Nat) (s : List Nat) : shapeSize (d :: s) = d * shapeSize s := rfl

theorem ravel_nil (i : List Nat) : ravel [] i = 0 := by
  simp [ravel, strides]

theorem ravel_cons (d k : Nat) (s i : List Nat) :
    ravel (d :: s) (k :: i) = shapeSize s * k + ravel s i := by
  simp [ravel, strides, List.zipWith_cons_cons, List.sum_cons]

theorem unravel_nil (j : Nat) : unravel [] j = [] := by
  simp [unravel, strides]

theorem unravel_cons (d : Nat) (s : List Nat) (j : Nat) :
    unravel (d :: s) j = (j / shapeSize s % d) :: unravel s j := by
  simp [unravel, strides]

/-- Only the position modulo the size matters. -/
theorem unravel_mod (s : List Nat) (j : Nat) : unravel s (j % shapeSize s) = unravel s j := by
  induction s generalizing j with
  | nil => simp [unravel_nil]
  | cons d s ih =>
    rw [unravel_cons, unravel_cons, shapeSize_cons]
    congr 1
    · rw [Nat.mul_comm d, Nat.mod_mul_right_div_self, Nat.mod_mod]
    · rw [← ih (j % (d * shapeSize s)), ← ih j,
        Nat.mod_mod_of_dvd _ (Dvd.intro_left d rfl)]

theorem ravel_lt {s i : List Nat} (h : InBounds s i) : ravel s i < shapeSize s := by
  induction h with
  | nil => simp [ravel_nil, shapeSize_nil]
  | @cons k d i s hk _ ih =>
    rw [ravel_cons, shapeSize_cons]
    have h1 : shapeSize s * (k + 1) ≤ shapeSize s * d := Nat.mul_le_mul_left _ hk
    nlinarith

theorem unravel_ravel {s i : List Nat} (h : InBounds s i) : unravel s (ravel s i) = i := by
  induction h with
  | nil => simp [unravel_nil]
  | @cons k d i s hk hrest ih =>
    have hr := ravel_lt hrest
    rw [ravel_cons, unravel_cons]
    congr 1
    · have : (shapeSize s * k + ravel s i) / shapeSize s = k :=
        Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
      rw [this, Nat.mod_eq_of_lt hk]
    · rw [← unravel_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, ih]

theorem inBounds_unravel {s : List Nat} {j : Nat} (h : j < shapeSize s) :
    InBounds s (unravel s j) := by
  induction s generalizing j with
  | nil => simpa [unravel_nil] using inBounds_nil
  | cons d s ih =>
    rw [shapeSize_cons] at h
    have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have hS : 0 < shapeSize s := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    rw [unravel_cons, ← unravel_mod s j]
    exact inBounds_cons.mpr ⟨Nat.mod_lt _ hd, ih (Nat.mod_lt _ hS)⟩

theorem ravel_unravel {s : List Nat} {j : Nat} (h : j < shapeSize s) :
    ravel s (unravel s j) = j := by
  induction s generalizing j with
  | nil =>
    simp only [shapeSize_nil, Nat.lt_one_iff] at h
    simp [h, ravel_nil, unravel_nil]
  | cons d s ih =>
    rw [shapeSize_cons] at h
    have hS : 0 < shapeSize s := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    rw [unravel_cons, ravel_cons, ← unravel_mod s j, ih (Nat.mod_lt _ hS)]
    have hq : j / shapeSize s < d := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)
    rw [Nat.mod_eq_of_lt hq, Nat.div_add_mod]

/-! ## Tensors as functions of their multi-indices -/

section Tensors

variable {α β : Type}

@[simp] theorem shape_ofFn (s : List Nat) (F : List Nat → α) : (Tensor.ofFn s F).shape = s := rfl

@[simp] theorem size_ofFn (s : List Nat) (F : List Nat → α) :
    (Tensor.ofFn s F).data.size = shapeSize s := by
  simp [Tensor.ofFn]

@[simp] theorem wellFormed_ofFn (s : List Nat) (F : List Nat → α) :
    (Tensor.ofFn s F).wellFormed = true := by
  simp [Tensor.wellFormed]

theorem get_ofFn [Zero α] {s : List Nat} {j : Nat} (F : List Nat → α) (h : j < shapeSize s) :
    (Tensor.ofFn s F).get j = F (unravel s j) := by
  simp [Tensor.get, Tensor.ofFn, h]

/-- The entry of `Tensor.ofFn s F` at a multi-index of `s` is `F` there. -/
theorem entry_ofFn [Zero α] {s i : List Nat} (F : List Nat → α) (h : InBounds s i) :
    (Tensor.ofFn s F).entry i = F i := by
  rw [Tensor.entry, shape_ofFn, get_ofFn F (ravel_lt h), unravel_ravel h]

/-- Two `ofFn` of one shape are equal when their functions agree on its multi-indices. -/
theorem ofFn_congr {s : List Nat} {F G : List Nat → α} (h : ∀ i, InBounds s i → F i = G i) :
    Tensor.ofFn s F = Tensor.ofFn s G := by
  unfold Tensor.ofFn
  congr 1
  apply Array.ext (by simp)
  intro j hj _
  simp only [Array.getElem_map, Array.getElem_range]
  exact h _ (inBounds_unravel (by simpa using hj))

/-- A tensor whose size fits its shape is the `ofFn` of its entries. -/
theorem ofFn_entry [Zero α] {t : Tensor α} (h : t.data.size = shapeSize t.shape) :
    Tensor.ofFn t.shape t.entry = t := by
  cases t with
  | mk s data =>
    simp only at h
    unfold Tensor.ofFn
    congr 1
    apply Array.ext (by simp [h])
    intro j hj hj'
    simp only [Array.getElem_map, Array.getElem_range, Tensor.entry, Tensor.get]
    rw [ravel_unravel (by simpa using hj)]
    simp [hj']

/-- A tensor built from the data of an `ofFn` of the same shape is that `ofFn`. -/
theorem mk_ofFn_data (s : List Nat) (F : List Nat → α) :
    (⟨s, (Tensor.ofFn s F).data⟩ : Tensor α) = Tensor.ofFn s F := rfl

/-- `map` acts on the function. -/
theorem map_ofFn (g : α → β) (s : List Nat) (F : List Nat → α) :
    (Tensor.ofFn s F).map g = Tensor.ofFn s (fun i => g (F i)) := by
  simp [Tensor.map, Tensor.ofFn, Array.map_map, Function.comp_def]

end Tensors

/-! ## Broadcasting -/

section Broadcast

variable {α : Type}

private theorem mapM_option_some {β γ : Type} {f : β → Option γ} :
    ∀ {l : List β} {u : List γ}, l.mapM f = some u →
      u.length = l.length ∧ ∀ k (hk : k < l.length) (hu : k < u.length), f l[k] = some u[k]
  | [], u, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | a :: l, u, h => by
    simp only [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hfa, hl] at h
      | some bs =>
        simp only [hfa, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hall⟩ := mapM_option_some hl
        refine ⟨by simp [hlen], fun k hk hu => ?_⟩
        cases k with
        | zero => simpa using hfa
        | succ k => simpa using hall k (by simpa using hk) (by simpa using hu)

private theorem pair_spec {a b c : Nat}
    (h : (if a = b then some a else if a = 1 then some b else if b = 1 then some a else none) =
      some c) : (a ≠ 1 → c = a) ∧ (b ≠ 1 → c = b) := by
  split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq] at h <;>
    constructor <;> intro <;> omega

/-- What `broadcastShape` gives: as many dimensions as the longer shape, and, aligned at the end,
    each dimension of either shape that is not 1. -/
theorem broadcastShape_spec {s t u : List Nat} (h : broadcastShape s t = some u) :
    u.length = max s.length t.length ∧
    (∀ m (hm : m < s.length) (hm' : u.length - s.length + m < u.length),
      s[m] ≠ 1 → u[u.length - s.length + m] = s[m]) ∧
    (∀ m (hm : m < t.length) (hm' : u.length - t.length + m < u.length),
      t[m] ≠ 1 → u[u.length - t.length + m] = t[m]) := by
  unfold broadcastShape at h
  obtain ⟨hlen, hall⟩ := mapM_option_some h
  have hn : u.length = max s.length t.length := by simp [hlen]
  have key : ∀ k (hk : k < u.length),
      ((List.replicate (max s.length t.length - s.length) 1 ++ s)[k]'(by
          simp only [List.length_append, List.length_replicate]; omega) ≠ 1 →
        u[k] = (List.replicate (max s.length t.length - s.length) 1 ++ s)[k]'(by
          simp only [List.length_append, List.length_replicate]; omega)) ∧
      ((List.replicate (max s.length t.length - t.length) 1 ++ t)[k]'(by
          simp only [List.length_append, List.length_replicate]; omega) ≠ 1 →
        u[k] = (List.replicate (max s.length t.length - t.length) 1 ++ t)[k]'(by
          simp only [List.length_append, List.length_replicate]; omega)) := by
    intro k hk
    have hk' := hall k
      (by simp only [List.length_zip, List.length_append, List.length_replicate]; omega) hk
    rw [List.getElem_zip] at hk'
    exact pair_spec hk'
  refine ⟨hn, fun m hm hm' hs => ?_, fun m hm hm' ht => ?_⟩
  · have e : (List.replicate (max s.length t.length - s.length) 1 ++ s)[u.length - s.length + m]'(by
        simp only [List.length_append, List.length_replicate]; omega) = s[m] := by
      rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
      exact getElem_congr_idx (by simp only [List.length_replicate]; omega)
    rw [← e]
    exact (key _ hm').1 (by rw [e]; exact hs)
  · have e : (List.replicate (max s.length t.length - t.length) 1 ++ t)[u.length - t.length + m]'(by
        simp only [List.length_append, List.length_replicate]; omega) = t[m] := by
      rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
      exact getElem_congr_idx (by simp only [List.length_replicate]; omega)
    rw [← e]
    exact (key _ hm').2 (by rw [e]; exact ht)

private theorem inBounds_broadcastIndex_of {s u i : List Nat} (hlen : s.length ≤ u.length)
    (hu : ∀ m (hm : m < s.length) (hm' : u.length - s.length + m < u.length),
      s[m] ≠ 1 → u[u.length - s.length + m] = s[m])
    (hi : InBounds u i) : InBounds s (broadcastIndex s i) := by
  have hil : i.length = u.length := hi.length_eq
  have hget := (List.forall₂_iff_get.mp hi).2
  unfold broadcastIndex
  rw [InBounds, List.forall₂_iff_get]
  refine ⟨by simp; omega, fun m h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_zipWith, List.getElem_drop]
  split_ifs with hs1
  · rw [hs1]
    exact Nat.one_pos
  · have hm : m < s.length := h2
    have hlt := hget (i.length - s.length + m) (by omega) (by omega)
    simp only [List.get_eq_getElem] at hlt
    rw [← hu m hm (by omega) hs1]
    simpa [hil] using hlt

/-- The multi-index broadcasting reads from the left argument is in bounds. -/
theorem inBounds_broadcastIndex_left {s t u i : List Nat} (h : broadcastShape s t = some u)
    (hi : InBounds u i) : InBounds s (broadcastIndex s i) := by
  obtain ⟨hn, hs, -⟩ := broadcastShape_spec h
  exact inBounds_broadcastIndex_of (by omega) hs hi

/-- The multi-index broadcasting reads from the right argument is in bounds. -/
theorem inBounds_broadcastIndex_right {s t u i : List Nat} (h : broadcastShape s t = some u)
    (hi : InBounds u i) : InBounds t (broadcastIndex t i) := by
  obtain ⟨hn, -, ht⟩ := broadcastShape_spec h
  exact inBounds_broadcastIndex_of (by omega) ht hi

/-- An entrywise operation with broadcasting, on `ofFn` arguments. -/
theorem broadcastOp_ofFn [Zero α] (f : α → α → α) {s t u : List Nat} (F G : List Nat → α)
    (h : broadcastShape s t = some u) :
    broadcastOp f (Tensor.ofFn s F) (Tensor.ofFn t G) =
      some (Tensor.ofFn u fun i => f (F (broadcastIndex s i)) (G (broadcastIndex t i))) := by
  simp only [broadcastOp, wellFormed_ofFn, Bool.and_self, ite_true, shape_ofFn, h, Option.map_some]
  congr 1
  apply ofFn_congr
  intro i hi
  rw [entry_ofFn F (inBounds_broadcastIndex_left h hi),
    entry_ofFn G (inBounds_broadcastIndex_right h hi)]

theorem broadcastShape_self (s : List Nat) : broadcastShape s s = some s := by
  unfold broadcastShape
  simp only [max_self, Nat.sub_self, List.replicate_zero, List.nil_append]
  induction s with
  | nil => rfl
  | cons a s ih => simp [ih]

theorem broadcastIndex_of_inBounds {s i : List Nat} (h : InBounds s i) :
    broadcastIndex s i = i := by
  unfold broadcastIndex
  rw [h.length_eq, Nat.sub_self, List.drop_zero]
  induction h with
  | nil => rfl
  | @cons k d i s hk _ ih =>
    rw [List.zipWith_cons_cons, ih]
    congr 1
    split_ifs with hd
    · omega
    · rfl

/-- An entrywise operation on two arguments of one shape. -/
theorem broadcastOp_ofFn_same [Zero α] (f : α → α → α) (s : List Nat) (F G : List Nat → α) :
    broadcastOp f (Tensor.ofFn s F) (Tensor.ofFn s G) =
      some (Tensor.ofFn s fun i => f (F i) (G i)) := by
  rw [broadcastOp_ofFn f F G (broadcastShape_self s)]
  congr 1
  apply ofFn_congr
  intro i hi
  rw [broadcastIndex_of_inBounds hi]

end Broadcast

/-! ## Products, indexing, transposes, softmax -/

section Ops

variable {α : Type}

private theorem inBounds_two_iff {m n : Nat} {i : List Nat} :
    InBounds [m, n] i ↔ ∃ a b, i = [a, b] ∧ a < m ∧ b < n := by
  constructor
  · intro h
    match i, h with
    | [a, b], h => exact ⟨a, b, rfl, inBounds_two.mp h⟩
  · rintro ⟨a, b, rfl, ha, hb⟩
    exact inBounds_two.mpr ⟨ha, hb⟩

private theorem inBounds_three_iff {l m n : Nat} {i : List Nat} :
    InBounds [l, m, n] i ↔ ∃ a b c, i = [a, b, c] ∧ a < l ∧ b < m ∧ c < n := by
  constructor
  · intro h
    match i, h with
    | [a, b, c], h => exact ⟨a, b, c, rfl, inBounds_three.mp h⟩
  · rintro ⟨a, b, c, rfl, ha, hb, hc⟩
    exact inBounds_three.mpr ⟨ha, hb, hc⟩

/-- `matmulOp` of an `m × k` matrix by a `k × n` matrix. -/
theorem matmulOp_ofFn_two [Zero α] [Add α] [Mul α] (m k n : Nat) (A B : List Nat → α) :
    matmulOp (Tensor.ofFn [m, k] A) (Tensor.ofFn [k, n] B) =
      some (Tensor.ofFn [m, n] fun i =>
        ((List.range k).map fun t => A [i.getD 0 0, t] * B [t, i.getD 1 0]).sum) := by
  have hs : matmulShape [m, k] [k, n] =
      some ⟨[m, k], [k, n], m, k, n, [], [], [], [m, n]⟩ := by
    simp [matmulShape, padRow, padCol, keepDim, broadcastShape]
  simp only [matmulOp, wellFormed_ofFn, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false,
    shape_ofFn, hs, Option.map_some, List.nil_append, mk_ofFn_data]
  congr 1
  apply ofFn_congr
  intro i hi
  obtain ⟨a, b, rfl, ha, hb⟩ := inBounds_two_iff.mp hi
  simp only [List.length_nil, List.take_zero, Nat.zero_add, List.getD_cons_zero,
    List.getD_cons_succ]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have ht' : t < k := List.mem_range.mp ht
  simp only [broadcastIndex, List.zipWith_nil_left, List.nil_append]
  rw [entry_ofFn A (inBounds_two.mpr ⟨ha, ht'⟩), entry_ofFn B (inBounds_two.mpr ⟨ht', hb⟩)]

/-- `matmulOp` of a batch of `m × k` matrices by one `k × n` matrix. -/
theorem matmulOp_ofFn_batch [Zero α] [Add α] [Mul α] (b m k n : Nat) (A B : List Nat → α) :
    matmulOp (Tensor.ofFn [b, m, k] A) (Tensor.ofFn [k, n] B) =
      some (Tensor.ofFn [b, m, n] fun i =>
        ((List.range k).map fun t => A [i.getD 0 0, i.getD 1 0, t] * B [t, i.getD 2 0]).sum) := by
  have hb1 : broadcastShape [b] [] = some [b] := by
    unfold broadcastShape
    by_cases h : b = 1 <;> simp [h]
  have hs : matmulShape [b, m, k] [k, n] =
      some ⟨[b, m, k], [k, n], m, k, n, [b], [], [b], [b, m, n]⟩ := by
    simp [matmulShape, padRow, padCol, keepDim, hb1]
  simp only [matmulOp, wellFormed_ofFn, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false,
    shape_ofFn, hs, Option.map_some, List.cons_append, List.nil_append, mk_ofFn_data]
  congr 1
  apply ofFn_congr
  intro i hi
  obtain ⟨a, c, d, rfl, ha, hc, hd⟩ := inBounds_three_iff.mp hi
  have bi : broadcastIndex [b] (List.take 1 [a, c, d]) = [a] := by
    simp only [List.take_succ_cons, List.take_zero]
    exact broadcastIndex_of_inBounds (inBounds_cons.mpr ⟨ha, inBounds_nil⟩)
  have bj : broadcastIndex [] (List.take 1 [a, c, d]) = [] := by simp [broadcastIndex]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, List.getD_cons_zero,
    List.getD_cons_succ, bi, bj, List.cons_append, List.nil_append]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have ht' : t < k := List.mem_range.mp ht
  rw [entry_ofFn A (inBounds_three.mpr ⟨ha, hc, ht'⟩), entry_ofFn B (inBounds_two.mpr ⟨ht', hd⟩)]

/-- The transpose of a matrix. -/
theorem transposeOp_ofFn [Zero α] (m n : Nat) (F : List Nat → α) :
    transposeOp (Tensor.ofFn [m, n] F) =
      some (Tensor.ofFn [n, m] fun i => F [i.getD 1 0, i.getD 0 0]) := by
  simp only [transposeOp, shape_ofFn, wellFormed_ofFn, ite_true]
  congr 1
  apply ofFn_congr
  intro i hi
  obtain ⟨a, b, rfl, ha, hb⟩ := inBounds_two_iff.mp hi
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  exact entry_ofFn F (inBounds_two.mpr ⟨hb, ha⟩)

/-- Indexing reads `F` at a multi-index in bounds. -/
theorem inBounds_sourceIndex : ∀ {s : List Nat} {items : List IndexItem} {i : List Nat},
    items.length ≤ s.length →
    (List.zipWith IndexItem.fits (s.take items.length) items).all id = true →
    InBounds ((List.zipWith IndexItem.dims (s.take items.length) items).flatten ++
      s.drop items.length) i →
    InBounds s (sourceIndex items i)
  | s, [], i, _, _, hi => by simpa [sourceIndex] using hi
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | d :: s, it :: items, i, hl, hfit, hi => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hl
    simp only [List.length_cons, List.take_succ_cons, List.zipWith_cons_cons, List.all_cons,
      Bool.and_eq_true, id_eq] at hfit
    obtain ⟨hf, hfit⟩ := hfit
    simp only [List.length_cons, List.take_succ_cons, List.zipWith_cons_cons, List.flatten_cons,
      List.drop_succ_cons, List.append_assoc] at hi
    cases it with
    | all =>
      simp only [IndexItem.dims, List.singleton_append] at hi
      match i, hi with
      | k :: i, hi =>
        obtain ⟨hk, hi⟩ := inBounds_cons.mp hi
        exact inBounds_cons.mpr ⟨hk, inBounds_sourceIndex hl hfit hi⟩
    | one j =>
      simp only [IndexItem.dims, List.nil_append] at hi
      simp only [IndexItem.fits, decide_eq_true_eq] at hf
      exact inBounds_cons.mpr ⟨hf, inBounds_sourceIndex hl hfit hi⟩
    | range a b =>
      simp only [IndexItem.dims, List.singleton_append] at hi
      simp only [IndexItem.fits, Bool.and_eq_true, decide_eq_true_eq] at hf
      match i, hi with
      | k :: i, hi =>
        obtain ⟨hk, hi⟩ := inBounds_cons.mp hi
        refine inBounds_cons.mpr ⟨?_, inBounds_sourceIndex hl hfit hi⟩
        simp only [List.headD_cons]
        omega

/-- Indexing `t[items]` of an `ofFn`, where the items fit. -/
theorem indexOp_ofFn [Zero α] {s : List Nat} {items : List IndexItem} (F : List Nat → α)
    (hl : items.length ≤ s.length)
    (hfit : (List.zipWith IndexItem.fits (s.take items.length) items).all id = true) :
    indexOp (Tensor.ofFn s F) items =
      some (Tensor.ofFn ((List.zipWith IndexItem.dims (s.take items.length) items).flatten ++
        s.drop items.length) fun i => F (sourceIndex items i)) := by
  simp only [indexOp, shape_ofFn, wellFormed_ofFn, hfit, hl, decide_true, Bool.and_true, ↓reduceIte]
  congr 1
  apply ofFn_congr
  intro i hi
  exact entry_ofFn F (inBounds_sourceIndex hl hfit hi)

theorem inBounds_set {s i : List Nat} (hi : InBounds s i) {d k : Nat} (hk : k < s.getD d 0) :
    InBounds s (i.set d k) := by
  induction hi generalizing d with
  | nil => simp at hk
  | @cons a b i s hab _ ih =>
    cases d with
    | zero => exact inBounds_cons.mpr ⟨by simpa using hk, by assumption⟩
    | succ d => exact inBounds_cons.mpr ⟨hab, ih (by simpa using hk)⟩

/-- Softmax along dimension `d` of an `ofFn`. -/
theorem softmaxOp_ofFn [Zero α] [Add α] [ExpDiv α] {s : List Nat} {dim : Int} {d : Nat}
    (F : List Nat → α) (hd : normDim dim s.length = some d) :
    softmaxOp (Tensor.ofFn s F) dim =
      some (Tensor.ofFn s fun i => ExpDiv.div (ExpDiv.exp (F i))
        ((List.range (s.getD d 0)).map fun k => ExpDiv.exp (F (i.set d k))).sum) := by
  simp only [softmaxOp, shape_ofFn, hd, wellFormed_ofFn, ite_true]
  congr 1
  apply ofFn_congr
  intro i hi
  rw [entry_ofFn F hi]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
  rw [entry_ofFn F (inBounds_set hi (List.mem_range.mp hk))]

/-- The real input as the network reads it, as an `ofFn`. -/
theorem numbersTensor_eq_ofFn [Zero α] (x : Array α) :
    numbersTensor x = Tensor.ofFn [1, x.size, 1] fun i => x.getD (i.getD 1 0) 0 := by
  have hsz : (numbersTensor x).data.size = shapeSize (numbersTensor x).shape := by
    simp [numbersTensor, shapeSize]
  rw [← ofFn_entry hsz]
  simp only [numbersTensor]
  apply ofFn_congr
  intro i hi
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := inBounds_three_iff.mp hi
  have ha0 : a = 0 := by omega
  have hc0 : c = 0 := by omega
  subst ha0 hc0
  simp [Tensor.entry, Tensor.get, ravel_cons, ravel_nil, shapeSize]


/-- The one-hot input of a token network, as an `ofFn`. -/
theorem oneHotInput_eq_ofFn [Zero α] [One α] {P V : Nat} {x : Input} (hlen : x.length = P)
    (hx : ∀ t ∈ x, t < V) :
    oneHotInput P V x = some (Tensor.ofFn [1, P, V] fun i =>
      if x.getD (i.getD 1 0) 0 = i.getD 2 0 then (1 : α) else 0) := by
  have hc : (x.length == P && x.all (· < V)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
    exact ⟨hlen, hx⟩
  simp only [oneHotInput, hc, ite_true, Tensor.ofFn, Option.some.injEq, Tensor.mk.injEq, true_and]
  have hsz : shapeSize [1, P, V] = P * V := by simp [shapeSize]
  apply Array.ext (by simp [hsz])
  intro j hj _
  simp only [Array.getElem_map, Array.getElem_range]
  have hj' : j < P * V := by simpa using hj
  have hV : 0 < V := Nat.pos_of_ne_zero fun h => by simp [h] at hj'
  have hq : j / V < P := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hj')
  simp [unravel, strides, shapeSize, Nat.mod_eq_of_lt hq]

end Ops

/-! ## Running a graph -/

section Run

variable {α : Type} [Zero α] [One α] [Add α] [Mul α] [Neg α] [ExpDiv α] [Max α]
variable {g : Graph} {w : Weights α} {x : Input} {inp : Tensor α} {vals : Array (Tensor α)}
  {op : Op} {ops : List Op} {v ta tb : Tensor α} {a b : Nat}

theorem semOps_nil : semOps g w x [] vals = some vals := rfl

/-- One operation run, then the rest. -/
theorem semOps_cons (h : semOp g w x vals op = some v) :
    semOps g w x (op :: ops) vals = semOps g w x ops (vals.push v) := by
  simp [semOps, h]

theorem semOpsIn_nil : semOpsIn g w inp [] vals = some vals := rfl

/-- One operation run on real inputs, then the rest. -/
theorem semOpsIn_cons (h : semOpIn g w inp vals op = some v) :
    semOpsIn g w inp (op :: ops) vals = semOpsIn g w inp ops (vals.push v) := by
  simp [semOpsIn, h]

/-- The output, from the results of all the operations. -/
theorem semGraph_eq {res : Array (Tensor α)} (h : semOps g w x g.nodes #[] = some res) :
    semGraph g w x = res[g.output]? := by
  simp [semGraph, h]

/-- The output on real inputs, from the results of all the operations. -/
theorem semGraphIn_eq {res : Array (Tensor α)} (h : semOpsIn g w inp g.nodes #[] = some res) :
    semGraphIn g w inp = res[g.output]? := by
  simp [semGraphIn, h]

theorem semOpIn_input : semOpIn g w inp vals .input = some inp := rfl

/-- On real inputs every operation but the input is the token semantics' operation. -/
theorem semOpIn_eq (h : op ≠ .input) : semOpIn g w inp vals op = semOp g w [] vals op := by
  cases op <;> first | exact absurd rfl h | rfl

theorem semOp_param (n : String) : semOp g w x vals (.param n) = List.lookup n w := rfl

theorem semOp_binary {f : BinOp} (ha : vals[a]? = some ta) (hb : vals[b]? = some tb) :
    semOp g w x vals (.binary f a b) = broadcastOp f.apply ta tb := by
  simp [semOp, ha, hb]

theorem semOp_neg (ha : vals[a]? = some ta) :
    semOp g w x vals (.neg a) = some (ta.map Neg.neg) := by
  simp [semOp, ha]

theorem semOp_matmul (ha : vals[a]? = some ta) (hb : vals[b]? = some tb) :
    semOp g w x vals (.matmul a b) = matmulOp ta tb := by
  simp [semOp, ha, hb]

theorem semOp_index {items : List IndexItem} (ha : vals[a]? = some ta) :
    semOp g w x vals (.index a items) = indexOp ta items := by
  simp [semOp, ha]

theorem semOp_transpose (ha : vals[a]? = some ta) :
    semOp g w x vals (.transpose a) = transposeOp ta := by
  simp [semOp, ha]

theorem semOp_unsqueeze {d : Int} (ha : vals[a]? = some ta) :
    semOp g w x vals (.unsqueeze a d) = unsqueezeOp ta d := by
  simp [semOp, ha]

theorem semOp_exp (ha : vals[a]? = some ta) :
    semOp g w x vals (.exp a) = some (ta.map ExpDiv.exp) := by
  simp [semOp, ha]

theorem semOp_softmax {d : Int} (ha : vals[a]? = some ta) :
    semOp g w x vals (.softmax a d) = softmaxOp ta d := by
  simp [semOp, ha]

theorem semOp_relu (ha : vals[a]? = some ta) :
    semOp g w x vals (.relu a) = some (ta.map fun v => max v 0) := by
  simp [semOp, ha]

theorem semOp_input : semOp g w x vals .input = oneHotInput g.positions g.values x := rfl

end Run

/-! ## Right answers from the logits -/

section Answers

/-- Logit `j` of an output of shape `[1, n]` written as an `ofFn`. -/
theorem get_ofFn_row {α : Type} [Zero α] {n j : Nat} (L : List Nat → α) (hj : j < n) :
    (Tensor.ofFn [1, n] L).get j = L [0, j] := by
  rw [get_ofFn L (by simpa [shapeSize] using hj)]
  have hn : 0 < n := by omega
  simp [unravel, strides, shapeSize, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

/-- `Correct` from the output and the margins of the label's logit. -/
theorem correct_of_output {g : Graph} {w : Weights ℚ} {task : Task} {x : Input} {out : Tensor ℝ}
    (ho : realOutput g w x = some out) (hs : out.shape = [1, out.data.size])
    (hl : task.label x < out.data.size)
    (hm : ∀ j < out.data.size, j ≠ task.label x → out.get j < out.get (task.label x)) :
    Correct g w task x :=
  ⟨out, ho, hs, hl, hm⟩

/-- `CorrectAt` from the output and the margins of the label's logit. -/
theorem correctAt_of_output {g : Graph} {w : Weights ℚ} {task : RTask} {x : List ℝ}
    {out : Tensor ℝ} (hlen : x.length = task.positions)
    (ho : semGraphIn g (realWeights w) (numbersTensor x.toArray) = some out)
    (hs : out.shape = [1, out.data.size]) (hl : task.label x < out.data.size)
    (hm : ∀ j < out.data.size, j ≠ task.label x → out.get j < out.get (task.label x)) :
    CorrectAt g w task x :=
  ⟨hlen, out, ho, hs, hl, hm⟩

/-- `CorrectAt` for an output written as an `ofFn` of shape `[1, n]`: the label's logit
    `L [0, label]` is larger than every other `L [0, j]`. -/
theorem correctAt_of_logits {g : Graph} {w : Weights ℚ} {task : RTask} {x : List ℝ} {n : Nat}
    {L : List Nat → ℝ} (hlen : x.length = task.positions)
    (ho : semGraphIn g (realWeights w) (numbersTensor x.toArray) = some (Tensor.ofFn [1, n] L))
    (hl : task.label x < n) (hm : ∀ j < n, j ≠ task.label x → L [0, j] < L [0, task.label x]) :
    CorrectAt g w task x := by
  have hsz : (Tensor.ofFn [1, n] L).data.size = n := by simp [shapeSize]
  refine correctAt_of_output hlen ho (by simp [hsz]) (by rw [hsz]; exact hl) fun j hj hne => ?_
  rw [hsz] at hj
  rw [get_ofFn_row L hj, get_ofFn_row L hl]
  exact hm j hj hne

end Answers

end CompactCheck.Kit
