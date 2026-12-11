import CompactCheck.CountedOps
import CompactCheck.ExpSound

/-!
# The checker kit: what a counted computation returns, and what it adds to the bill

A soundness proof follows the checker step by step: what each operation returns, and so what the
count means. Every proof the open lane has accepted built the same tools for that first, under its
own names: a predicate "every result satisfies `P`", rules for `pure`, `>>=` and `if`, one rule per
operation of the counting interpreter, rules for loops. This file proves them once.

- `Sat env m P`: every result of `m`, run on `env` from any bill, satisfies `P`. The service's
  hypothesis names one run of the checker,
  `CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost)`; `Sat.exec` turns a `Sat` of the
  checker into `P n`.
- `Bill env m k`: `m`, run on `env`, adds at most `k` to the bill's total.
- Rules for `pure`, `>>=`, `<$>`, `if` and `bif`, weakening, conjunction, and `for x in xs do` over
  a list (`Sat.forIn_list`, `Bill.forIn_list`).
- For every operation of the counting interpreter, what it returns (`sat_add`, `sat_weight`, ...)
  and what it charges (`bill_add`, ...). They are stated for `Interp.counting.add` and its like, the
  form a checker takes when it is given the counting interpreter; `exact` and `refine` also take
  them for `CostM.qadd` and its like, which are the same functions.

How to use them: unfold the checker, `dsimp only` (it removes the `have`s that `do` notation
leaves), then `refine Sat.bind (sat_add ..) fun v hv => ?_` step by step. `refine`, not `apply`:
the goal fixes the terms the rule is about. `CompactCheck/Kit/Example.lean` shows two checkers with
loops and their proofs.

Theorems only: nothing here is a counted operation, so what a checker may call and what it is
charged do not change. A checker's own code may not name this file's definitions; its soundness
proof may.
-/

namespace CompactCheck.Kit

open CompactCheck

variable {α β σ : Type} {env : Env}

/-- Every result of `m`, run on `env` from any bill, satisfies `P`. -/
def Sat (env : Env) (m : CostM α) (P : α → Prop) : Prop :=
  ∀ c a c', m.run env c = some (a, c') → P a

/-- `m`, run on `env`, adds at most `k` to the bill's total. -/
def Bill (env : Env) (m : CostM α) (k : Nat) : Prop :=
  ∀ c a c', m.run env c = some (a, c') → c'.total ≤ c.total + k

/-! ## Running a bind -/

/-- A run of `x >>= f` that gives a result is a run of `x`, then a run of `f` on its result. -/
theorem run_bind_eq_some {x : CostM α} {f : α → CostM β} {c c' : Cost} {b : β}
    (h : (x >>= f).run env c = some (b, c')) :
    ∃ a c1, x.run env c = some (a, c1) ∧ (f a).run env c1 = some (b, c') := by
  rw [CostM.run_bind] at h
  split at h
  · rename_i a c1 hx
    exact ⟨a, c1, hx, h⟩
  · cases h

/-- When `x` gives `a`, `x >>= f` runs as `f a` from the bill `x` left. -/
theorem run_bind_of_run {x : CostM α} {f : α → CostM β} {c c1 : Cost} {a : α}
    (hx : x.run env c = some (a, c1)) : (x >>= f).run env c = (f a).run env c1 := by
  rw [CostM.run_bind, hx]

/-- The checker's run, from an empty bill. -/
theorem exec_eq_run (x : CostM α) : x.exec env = x.run env [] := rfl

/-! ## Every result satisfies `P` -/

namespace Sat

/-- From a `Sat` of the checker and the run the service names: what the count satisfies. -/
theorem exec {m : CostM α} {P : α → Prop} (h : Sat env m P) {a : α} {c : Cost}
    (hrun : m.exec env = some (a, c)) : P a :=
  h [] a c hrun

theorem mono {m : CostM α} {P Q : α → Prop} (h : Sat env m P) (hPQ : ∀ a, P a → Q a) :
    Sat env m Q :=
  fun c a c' hr => hPQ a (h c a c' hr)

theorem and {m : CostM α} {P Q : α → Prop} (hP : Sat env m P) (hQ : Sat env m Q) :
    Sat env m fun a => P a ∧ Q a :=
  fun c a c' hr => ⟨hP c a c' hr, hQ c a c' hr⟩

theorem of_forall {m : CostM α} {P : α → Prop} (h : ∀ a, P a) : Sat env m P :=
  fun _ a _ _ => h a

theorem triv (m : CostM α) : Sat env m fun _ => True :=
  of_forall fun _ => trivial

theorem pure {a : α} {P : α → Prop} (h : P a) : Sat env (Pure.pure a : CostM α) P := by
  intro c b c' hr
  rw [CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at hr
  exact hr.1 ▸ h

theorem pure_iff {a : α} {P : α → Prop} : Sat env (Pure.pure a : CostM α) P ↔ P a :=
  ⟨fun h => h [] a [] (CostM.run_pure a env []), pure⟩

theorem bind {m : CostM α} {f : α → CostM β} {Q : α → Prop} {P : β → Prop}
    (hm : Sat env m Q) (hf : ∀ a, Q a → Sat env (f a) P) : Sat env (m >>= f) P := by
  intro c b c' hr
  obtain ⟨a, c1, h1, h2⟩ := run_bind_eq_some hr
  exact hf a (hm c a c1 h1) c1 b c' h2

/-- `bind` when the first step's result needs no property. -/
theorem bind' {m : CostM α} {f : α → CostM β} {P : β → Prop} (hf : ∀ a, Sat env (f a) P) :
    Sat env (m >>= f) P :=
  bind (triv m) fun a _ => hf a

theorem map {m : CostM α} {f : α → β} {P : β → Prop} (h : Sat env m fun a => P (f a)) :
    Sat env (f <$> m) P := by
  intro c b c' hr
  have hr' : (m >>= fun a => Pure.pure (f a)).run env c = some (b, c') := hr
  obtain ⟨a, c1, h1, h2⟩ := run_bind_eq_some hr'
  rw [CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h2
  exact h2.1 ▸ h c a c1 h1

theorem ite {p : Prop} [Decidable p] {x y : CostM α} {P : α → Prop} (hx : p → Sat env x P)
    (hy : ¬p → Sat env y P) : Sat env (if p then x else y) P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem cond (b : Bool) {x y : CostM α} {P : α → Prop} (hx : b = true → Sat env x P)
    (hy : b = false → Sat env y P) : Sat env (bif b then x else y) P := by
  cases b
  · exact hy rfl
  · exact hx rfl

/-- A run that fails gives nothing, so every result of it satisfies anything. -/
theorem fail {P : α → Prop} : Sat env (CostM.fail : CostM α) P := by
  intro c a c' hr
  cases hr

/-- A `for` loop over a list, with an invariant on the elements done and the state: it holds
    before the loop, and each step keeps it (a step that stops the loop, `break` or `return`,
    makes it hold for the whole list). -/
theorem forIn_list {xs : List α} {init : σ} {f : α → σ → CostM (ForInStep σ)}
    (Inv : List α → σ → Prop) (h0 : Inv [] init)
    (hstep : ∀ pre x post s, xs = pre ++ x :: post → Inv pre s →
      Sat env (f x s) fun r => match r with
        | .yield s' => Inv (pre ++ [x]) s'
        | .done s' => Inv xs s') :
    Sat env (forIn xs init f) (Inv xs) := by
  suffices key : ∀ (post pre : List α) (s : σ), xs = pre ++ post → Inv pre s →
      Sat env (forIn post s f) (Inv xs) from key xs [] init rfl h0
  intro post
  induction post with
  | nil =>
    intro pre s hxs hs
    rw [List.append_nil] at hxs
    rw [List.forIn_nil]
    exact pure (hxs ▸ hs)
  | cons x post ih =>
    intro pre s hxs hs
    rw [List.forIn_cons]
    refine bind (hstep pre x post s hxs hs) fun r hr => ?_
    cases r with
    | done s' => exact pure hr
    | yield s' =>
      exact ih (pre ++ [x]) s' (by rw [hxs, List.append_assoc, List.singleton_append]) hr

/-- A `for` loop over a list whose state keeps a property, whatever the elements. -/
theorem forIn_list_const {xs : List α} {init : σ} {f : α → σ → CostM (ForInStep σ)}
    (Inv : σ → Prop) (h0 : Inv init)
    (hstep : ∀ x ∈ xs, ∀ s, Inv s → Sat env (f x s) fun r => Inv r.value) :
    Sat env (forIn xs init f) Inv := by
  have h := forIn_list (xs := xs) (init := init) (f := f) (env := env) (fun _ s => Inv s) h0
    fun pre x post s hxs hs => mono (hstep x (by rw [hxs]; simp) s hs) fun r hr => by
      cases r <;> exact hr
  exact h

end Sat

/-! ## What a computation adds to the bill -/

namespace Bill

theorem mono {m : CostM α} {k k' : Nat} (h : Bill env m k) (hk : k ≤ k') : Bill env m k' :=
  fun c a c' hr => Nat.le_trans (h c a c' hr) (Nat.add_le_add_left hk _)

theorem pure (a : α) : Bill env (Pure.pure a : CostM α) 0 := by
  intro c b c' hr
  rw [CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at hr
  rw [← hr.2]
  exact Nat.le_add_right _ _

theorem bind {m : CostM α} {f : α → CostM β} {k₁ k₂ : Nat} (hm : Bill env m k₁)
    (hf : ∀ a, Bill env (f a) k₂) : Bill env (m >>= f) (k₁ + k₂) := by
  intro c b c' hr
  obtain ⟨a, c1, h1, h2⟩ := run_bind_eq_some hr
  have := hm c a c1 h1
  have := hf a c1 b c' h2
  omega

/-- `bind` with a bound on the second step that holds only for the first step's results. -/
theorem bind_sat {m : CostM α} {f : α → CostM β} {Q : α → Prop} {k₁ k₂ : Nat}
    (hm : Bill env m k₁) (hQ : Sat env m Q) (hf : ∀ a, Q a → Bill env (f a) k₂) :
    Bill env (m >>= f) (k₁ + k₂) := by
  intro c b c' hr
  obtain ⟨a, c1, h1, h2⟩ := run_bind_eq_some hr
  have := hm c a c1 h1
  have := hf a (hQ c a c1 h1) c1 b c' h2
  omega

theorem map {m : CostM α} {f : α → β} {k : Nat} (h : Bill env m k) : Bill env (f <$> m) k := by
  have h' : Bill env (m >>= fun a => Pure.pure (f a)) (k + 0) := bind h fun a => pure (f a)
  exact h'

theorem ite {p : Prop} [Decidable p] {x y : CostM α} {k : Nat} (hx : p → Bill env x k)
    (hy : ¬p → Bill env y k) : Bill env (if p then x else y) k := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem cond (b : Bool) {x y : CostM α} {k : Nat} (hx : Bill env x k) (hy : Bill env y k) :
    Bill env (bif b then x else y) k := by
  cases b
  · exact hy
  · exact hx

theorem fail (k : Nat) : Bill env (CostM.fail : CostM α) k := by
  intro c a c' hr
  cases hr

/-- A `for` loop over a list adds at most its length times what one step adds. -/
theorem forIn_list {xs : List α} {init : σ} {f : α → σ → CostM (ForInStep σ)} {k : Nat}
    (hstep : ∀ x s, Bill env (f x s) k) : Bill env (forIn xs init f) (xs.length * k) := by
  induction xs generalizing init with
  | nil =>
    rw [List.forIn_nil]
    exact mono (pure init) (Nat.zero_le _)
  | cons x xs ih =>
    rw [List.forIn_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine bind (hstep x init) fun r => ?_
    cases r with
    | done s' => exact mono (pure s') (Nat.zero_le _)
    | yield s' => exact ih

end Bill

/-! ## The operations of the counting interpreter: what each returns -/

section Ops

variable (cat : String)

/-- The step every rule below takes: a run of an operation that always gives `v` and adds `n`. -/
private theorem sat_of_run {m : CostM α} {v : α} (n : Nat)
    (hm : ∀ c, m.run env c = some (v, c.add cat n)) {P : α → Prop} (h : P v) :
    Sat env m P := by
  intro c a c' hr
  rw [hm c, Option.some.injEq, Prod.mk.injEq] at hr
  exact hr.1 ▸ h

private theorem bill_of_run {m : CostM α} {v : α} (n : Nat)
    (hm : ∀ c, m.run env c = some (v, c.add cat n)) : Bill env m n := by
  intro c a c' hr
  rw [hm c, Option.some.injEq, Prod.mk.injEq] at hr
  rw [← hr.2, Cost.total_add]

theorem sat_lit (n : Nat) : Sat env (Interp.counting.lit cat n) fun r => r.val = (n : ℚ) :=
  sat_of_run cat 1 (fun _ => rfl) rfl

theorem sat_add (a b : Q) : Sat env (Interp.counting.add cat a b) fun r => r.val = a.val + b.val :=
  sat_of_run cat 1 (fun _ => rfl) rfl

theorem sat_sub (a b : Q) : Sat env (Interp.counting.sub cat a b) fun r => r.val = a.val - b.val :=
  sat_of_run cat 1 (fun _ => rfl) rfl

theorem sat_muladd (acc a b : Q) :
    Sat env (Interp.counting.muladd cat acc a b) fun r => r.val = acc.val + a.val * b.val :=
  sat_of_run cat 1 (fun _ => rfl) rfl

theorem sat_neg (a : Q) : Sat env (Interp.counting.neg cat a) fun r => r.val = -a.val :=
  sat_of_run cat 1 (fun _ => rfl) rfl

theorem sat_min (a b : Q) :
    Sat env (Interp.counting.min cat a b) fun r => r.val = min a.val b.val :=
  sat_of_run cat 1 (fun _ => rfl) rfl

theorem sat_max (a b : Q) :
    Sat env (Interp.counting.max cat a b) fun r => r.val = max a.val b.val :=
  sat_of_run cat 1 (fun _ => rfl) rfl

theorem sat_lt (a b : Q) :
    Sat env (Interp.counting.lt cat a b) fun r => r = decide (a.val < b.val) :=
  sat_of_run cat 1 (fun _ => rfl) rfl

theorem sat_le (a b : Q) :
    Sat env (Interp.counting.le cat a b) fun r => r = decide (a.val ≤ b.val) :=
  sat_of_run cat 1 (fun _ => rfl) rfl

theorem sat_eq (a b : Q) :
    Sat env (Interp.counting.eq cat a b) fun r => r = decide (a.val = b.val) :=
  sat_of_run cat 1 (fun _ => rfl) rfl

/-- A comparison that comes out true: the inequality holds. -/
theorem sat_lt_true (a b : Q) :
    Sat env (Interp.counting.lt cat a b) fun r => r = true → a.val < b.val :=
  (sat_lt cat a b).mono fun _r hr ht => of_decide_eq_true (hr ▸ ht)

theorem sat_le_true (a b : Q) :
    Sat env (Interp.counting.le cat a b) fun r => r = true → a.val ≤ b.val :=
  (sat_le cat a b).mono fun _r hr ht => of_decide_eq_true (hr ▸ ht)

theorem sat_selectV (b : Bool) (x y : Q) :
    Sat env (Interp.counting.selectV cat b x y) fun r => r = cond b x y :=
  sat_of_run cat 1 (fun _ => rfl) rfl

theorem sat_bnot (b : Bool) : Sat env (Interp.counting.bnot cat b) fun r => r = !b :=
  sat_of_run cat 1 (fun _ => rfl) rfl

theorem sat_band (a b : Bool) : Sat env (Interp.counting.band cat a b) fun r => r = (a && b) :=
  sat_of_run cat 1 (fun _ => rfl) rfl

theorem sat_bor (a b : Bool) : Sat env (Interp.counting.bor cat a b) fun r => r = (a || b) :=
  sat_of_run cat 1 (fun _ => rfl) rfl

/-- Bounds on `exp a`: the lower one below it, the upper one above (`expInterval_spec`). -/
theorem sat_exp (a : Q) : Sat env (Interp.counting.exp cat a) fun r =>
    (r.1.val : ℝ) ≤ Real.exp (a.val : ℝ) ∧ Real.exp (a.val : ℝ) ≤ (r.2.val : ℝ) := by
  intro c r c' hr
  change (match expInterval a.val with
    | some (lo, hi) => some ((⟨lo⟩, ⟨hi⟩), c.add cat 3)
    | none => none) = some (r, c') at hr
  split at hr
  · rename_i lo hi he
    rw [Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.1]
    exact expInterval_spec he
  · cases hr

/-- Entry `i` of a weight, read in row-major order: `t.get i`. -/
theorem sat_weight {name : String} {t : Tensor ℚ}
    (ht : List.lookup name env.weights = some t) (i : Nat) :
    Sat env (Interp.counting.weight name i) fun v => v.val = t.get i :=
  fun _ _ _ hr => (CostM.weight_run_get ht hr).1

/-- Number `i` of the certificate. -/
theorem sat_cert (i : Nat) : Sat env (Interp.counting.cert i) fun v => v.val = env.cert[i]! :=
  fun _ _ _ hr => (CostM.cert_run_get hr).1

/-- The shape of a weight. -/
theorem sat_weightShape {name : String} {t : Tensor ℚ}
    (ht : List.lookup name env.weights = some t) :
    Sat env (Interp.counting.weightShape name) fun s => s = t.shape := by
  intro c s c' hr
  change (match List.lookup name env.weights with
    | some t => some (t.shape, c)
    | none => none) = some (s, c') at hr
  rw [ht, Option.some.injEq, Prod.mk.injEq] at hr
  exact hr.1.symm

/-- The number of entries of a weight. -/
theorem sat_weightSize {name : String} {t : Tensor ℚ}
    (ht : List.lookup name env.weights = some t) :
    Sat env (Interp.counting.weightSize name) fun n => n = t.data.size := by
  intro c n c' hr
  obtain ⟨t', ht', hn, -⟩ := CostM.weightSize_spec hr
  rw [ht, Option.some.injEq] at ht'
  rw [← hn, ht']

/-- How many numbers the certificate holds. -/
theorem sat_certSize : Sat env Interp.counting.certSize fun n => n = env.cert.size := by
  intro c n c' hr
  change some (env.cert.size, c) = some (n, c') at hr
  rw [Option.some.injEq, Prod.mk.injEq] at hr
  exact hr.1.symm

/-- The single rule's verdict: true only when the forward pass is right on the input. -/
theorem sat_single (g : Graph) (task : Task) (x : Input) :
    Sat env (Interp.counting.single g task x) fun b =>
      b = true → singleOk g env.weights task x = true := by
  intro c b c' hr hb
  subst hb
  exact CostM.single_spec hr

/-! ## The operations of the counting interpreter: what each charges -/

theorem bill_lit (n : Nat) : Bill env (Interp.counting.lit cat n) 1 :=
  bill_of_run cat 1 fun _ => rfl
theorem bill_add (a b : Q) : Bill env (Interp.counting.add cat a b) 1 :=
  bill_of_run cat 1 fun _ => rfl
theorem bill_sub (a b : Q) : Bill env (Interp.counting.sub cat a b) 1 :=
  bill_of_run cat 1 fun _ => rfl
theorem bill_muladd (acc a b : Q) : Bill env (Interp.counting.muladd cat acc a b) 1 :=
  bill_of_run cat 1 fun _ => rfl
theorem bill_neg (a : Q) : Bill env (Interp.counting.neg cat a) 1 := bill_of_run cat 1 fun _ => rfl
theorem bill_min (a b : Q) : Bill env (Interp.counting.min cat a b) 1 :=
  bill_of_run cat 1 fun _ => rfl
theorem bill_max (a b : Q) : Bill env (Interp.counting.max cat a b) 1 :=
  bill_of_run cat 1 fun _ => rfl
theorem bill_lt (a b : Q) : Bill env (Interp.counting.lt cat a b) 1 :=
  bill_of_run cat 1 fun _ => rfl
theorem bill_le (a b : Q) : Bill env (Interp.counting.le cat a b) 1 :=
  bill_of_run cat 1 fun _ => rfl
theorem bill_eq (a b : Q) : Bill env (Interp.counting.eq cat a b) 1 :=
  bill_of_run cat 1 fun _ => rfl
theorem bill_selectV (b : Bool) (x y : Q) : Bill env (Interp.counting.selectV cat b x y) 1 :=
  bill_of_run cat 1 fun _ => rfl
theorem bill_bnot (b : Bool) : Bill env (Interp.counting.bnot cat b) 1 :=
  bill_of_run cat 1 fun _ => rfl
theorem bill_band (a b : Bool) : Bill env (Interp.counting.band cat a b) 1 :=
  bill_of_run cat 1 fun _ => rfl
theorem bill_bor (a b : Bool) : Bill env (Interp.counting.bor cat a b) 1 :=
  bill_of_run cat 1 fun _ => rfl
theorem bill_charge (n : Nat) : Bill env (Interp.counting.charge cat n) n :=
  bill_of_run (α := Unit) cat n fun _ => rfl

theorem bill_exp (a : Q) : Bill env (Interp.counting.exp cat a) 3 := by
  intro c r c' hr
  change (match expInterval a.val with
    | some (lo, hi) => some ((⟨lo⟩, ⟨hi⟩), c.add cat 3)
    | none => none) = some (r, c') at hr
  split at hr
  · rw [Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.2, Cost.total_add]
  · cases hr

end Ops

/-- Reads are free: the weights and the certificate are charged once per proof. -/
theorem bill_weight (name : String) (i : Nat) : Bill env (Interp.counting.weight name i) 0 := by
  intro c v c' hr
  obtain ⟨_, _, _, _, hc⟩ := CostM.weight_spec hr
  rw [hc]
  exact Nat.le_add_right _ _

theorem bill_cert (i : Nat) : Bill env (Interp.counting.cert i) 0 := by
  intro c v c' hr
  obtain ⟨_, _, hc⟩ := CostM.cert_spec hr
  rw [hc]
  exact Nat.le_add_right _ _

theorem bill_weightShape (name : String) : Bill env (Interp.counting.weightShape name) 0 := by
  intro c s c' hr
  change (match List.lookup name env.weights with
    | some t => some (t.shape, c)
    | none => none) = some (s, c') at hr
  split at hr
  · rw [Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.2]
    exact Nat.le_add_right _ _
  · cases hr

theorem bill_weightSize (name : String) : Bill env (Interp.counting.weightSize name) 0 := by
  intro c n c' hr
  obtain ⟨_, _, _, hc⟩ := CostM.weightSize_spec hr
  rw [hc]
  exact Nat.le_add_right _ _

theorem bill_certSize : Bill env Interp.counting.certSize 0 := by
  intro c n c' hr
  change some (env.cert.size, c) = some (n, c') at hr
  rw [Option.some.injEq, Prod.mk.injEq] at hr
  rw [← hr.2]
  exact Nat.le_add_right _ _

end CompactCheck.Kit
