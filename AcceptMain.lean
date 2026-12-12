import Lean
import CompactCheck.Json
import CompactCheck.Spec
import CompactCheck.CountedOps
import CompactCheck.QuantileTest
import CompactCheck.RangeOps
import CompactCheck.LM.File
import CompactCheck.LM.Counted

set_option linter.style.longLine false

/-!
# The `acceptcheck` program: the open lane's trusted check

The acceptance service (scripts/accept.py) compiles a candidate's modules with `lean` in a box, then runs
this program, which never elaborates candidate source. It trusts the toolchain, the `.olean` files of the
trusted modules (CompactCheck, its dependencies and the generated `Protected` module), and the kernel.

    acceptcheck check <target const> <candidate const> <trusted modules...> -- <candidate .olean files...>

Imports the trusted modules, replays every constant of the candidate's `.olean` files through the kernel
(`Lean.Kernel.Environment.replay`, as lean4checker does: every definition and theorem is type-checked again,
in a fresh environment, so nothing the candidate's compilation produced is trusted), then asks the kernel to
accept the theorem `Challenge.proof : <target const> := <candidate const>`. That succeeds exactly when the
candidate's constant has the target's type. The last line of output is a JSON object:

    {"status": "accepted" | "rejected", "reason": ..., "axioms": [...], "replayed": n}

`axioms` are the axioms the challenge depends on; the service allows only `propext`, `Classical.choice` and
`Quot.sound`. `sorryAx` and `Lean.ofReduceBool` (native_decide) are among what it rejects.

    acceptcheck score <protected module> <checker> <sound> <instance> <claimed count> <claimed bill>
                      <trusted modules...> -- <candidate .olean files...>
    acceptcheck score-planned <the same arguments>

`score-planned` is the same for a planned checker `D : List Nat → Checker`: the soundness shape quantifies over
every plan `p` as well (`CostM.exec (D p Interp.counting) ⟨w, c⟩`), the instance runs `D` on the protected
module's `plan`, and the general layer may not mention that `plan`, so the plan steers the checker but is never
trusted.

The scored path (docs/COUNTED.md): after the same replay, asks the kernel to accept two theorems whose
statements this program builds itself, `Challenge.sound` at the fixed soundness shape of the checker
`D = <checker> : Checker` (for all weights `w`, certificates `c`, counts `n` and bills `cost`: if
`CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost)` then `n ≤ numCorrect graph w task`), proved by
`<sound>`, and `Challenge.instance`, `CostM.billed (D Interp.counting) ⟨weights, cert⟩ = some (<claimed
count>, <claimed bill>)`, proved by `<instance>`. The general layer (the checker, its soundness proof and
everything they depend on) may use the protected module's `graph` and `task` but no other protected
constant; it is replayed first and timed on its own. The literal weight is measured over the checker's
computational closure (its definitions, through definitions only), bodies, no exemption by name. The last line is
`{"status": "accepted" | "rejected", "reason": ..., "axioms": [...], "replayed": n,
  "general": {"constants": k, "literals": l, "kernel_ms": ms}, "rest": {...}, "challenge_ms": ms}`.

    acceptcheck check-score <target const> <candidate const> <protected module> <checker> <sound> <instance>
                            <claimed count> <claimed bill> <trusted modules...> -- <candidate .olean files...>
    acceptcheck check-score-planned <the same arguments>

`check` and `score` (or `score-planned`) with one replay instead of two (13 November 2026; what is accepted and
what is scored are unchanged): the general layer is replayed first and timed, then the rest, and the target's
challenge decides acceptance as in `check`; then the two scoring challenges and the measures, as in `score`.
What scoring needs before any replay (the protected constants, the three names, what the general layer refers
to) is looked at first; when it fails, scoring is refused with `score`'s reason and the candidate is replayed in
one piece. The last line is `check`'s, with `"scoring"`: `score`'s object (status accepted or rejected). The
service (`accept.py submit`) uses it for every scored proof whose closure check passed.

    acceptcheck lemma <theorem> <trusted modules...> -- <candidate .olean files...>

An auxiliary submission: after the same replay, checks that `<theorem>` is a theorem whose statement is a
proposition (by the kernel) and lists its axioms. The last line is `{"status", "reason", "statement",
"axioms", "replayed"}`. No target is involved: the lemma proves whatever it states.

    acceptcheck closure <checker const> <allowlist file> <protected module> <trusted modules...> -- <candidate .olean files...>

Walks the constants the checker uses, transitively through the candidate's own definitions (not into
theorems, which compute nothing), and lists every other constant that is not on the allowlist; the
protected module's `graph` and `task` are allowed, its weights and certificate are not. The last line is
`{"status": "ok" | "refused", "offending": [...], "visited": n, "checker_constants": k, "description_size": s,
"size_by": {...}}`. This is the check that a scored checker touches numbers only through the counted
primitives (docs/COUNTED.md); the description size is measured as `score` measures it, so that a development
compile can report both before a submission (`accept.py compile --checker`).

    acceptcheck protected <network.json> <protected module> <protected .olean>

Checks that the constants of a generated `Protected` module are the network of the file: the file is read
with the checker's own reader (parseNetwork in Json.lean) and compared with the module's `graph`, `weights`
and `task`. The last line is `{"status": "ok"}` or `{"status": "mismatch", "reason": ...}`.

Networks on real inputs (policy v20, docs/REAL_INPUTS.md). A network whose file says `"inputs": "real"` is
read with `parseRealNetwork`, and its protected task is a real task (`RTask`). Its claim is about cells: a
checker's soundness statement is then

    ∀ w c n cost, QuantileBounds task.bins w →
      CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task

(`soundStatement` chooses it by the type of the protected `task`), and `protected` also runs the test of the
weights' table of cut-point bounds, `quantileBoundsOk task.bins weights`, compiled, on the protected module's
own weights: `"table": true` there is what makes `QuantileBounds task.bins weights` hold for the network
(`quantileBounds_of_ok`), so that a count the compiled checker returns on it bounds the probability. The
statement names `QuantileBounds` and `CellsBound` without importing them (this program does without the
measure theory); the kernel finds them in the protected module's imports.

A proof of wrong cells on such a network (`sound-wrong`, policy v25, SpecWrongReal.lean) is asked for the same
statement with `WrongCellsBound n graph w task` in the place of `CellsBound n graph w task`: the probability of a
correct answer is at most `1 - n / bins ^ positions`. The candidate imports `CompactCheck.SpecWrongReal`, where
the kernel finds the name.
-/

open Lean

namespace Accept

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms a constant depends on, found by walking the constants it uses. -/
partial def axiomsOf (env : Kernel.Environment) (root : Name) : Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut axioms : Array Name := #[]
  let mut stack : List Name := [root]
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if visited.contains n then continue
      visited := visited.insert n
      match env.find? n with
      | none => continue
      | some ci =>
        if ci matches .axiomInfo _ then axioms := axioms.push n
        for m in ci.getUsedConstantsAsSet.toList do
          if !visited.contains m then stack := m :: stack
  return axioms.qsort Name.lt

def jsonOut (fields : List (String × Json)) : IO Unit :=
  IO.println (Json.mkObj fields).compress

def rejected (reason : String) : IO UInt32 := do
  jsonOut [("status", "rejected"), ("reason", reason)]
  return 0

/-- The constants of an `.olean` file, by name. -/
def oleanConstants (path : System.FilePath) : IO (Array ConstantInfo) := do
  let (data, _region) ← readModuleData path
  return data.constants

/-- A candidate constant that the trusted modules already have, identically: a theorem with the same universe
    parameters and the same statement. Lean generates some theorems on demand, in whichever module first needs
    them: the equation lemmas `f.eq_1`, `f.eq_def` of a definition that a proof unfolds (`simp [f]`, `unfold f`,
    `rw [f]`). A candidate module that unfolds a trusted definition without importing a trusted module that
    already generated them carries its own copy. The copy changes nothing: the trusted one is kernel-checked and
    states the same, and the candidate's constants refer to it by name. It is left out of the replay; any other
    constant with a trusted name is still refused. -/
def sameTrustedTheorem (kenv : Kernel.Environment) (ci : ConstantInfo) : Bool :=
  match kenv.find? ci.name, ci with
  | some (.thmInfo t), .thmInfo c => t.levelParams == c.levelParams && t.type == c.type
  | _, _ => false

/-- A second copy, in another module of the candidate, of a theorem the candidate already has: the same
    universe parameters and the same statement. Lean generates the equation lemmas of a definition (`f.eq_1`,
    `f.eq_def`) on demand, in whichever module first unfolds it, so two modules that unfold a definition of a
    third and do not import each other each carry a copy (run attn-min2-ptl-3, 16 November 2026: a proof was
    rejected for `Candidate.Far.rows.eq_2`, declared twice). The second copy changes nothing: the first is
    replayed through the kernel, and every constant refers to it by name. It is left out of the replay; two
    constants of one name that are not such copies are still refused. -/
def sameCandidateTheorem (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo x, .thmInfo y => x.levelParams == y.levelParams && x.type == y.type
  | _, _ => false

def runCheck (target cand : Name) (trusted : List Name) (oleans : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let imports := trusted.toArray.map fun m => { module := m : Import }
  let env ← importModules imports {} (trustLevel := 0)
  let kenv := env.toKernelEnv
  if kenv.find? target |>.isNone then
    return ← rejected s!"the target {target} is not a constant of the trusted modules"
  -- the candidate's constants, replayed through the kernel
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  let mut count : Nat := 0
  for path in oleans do
    for ci in ← oleanConstants path do
      if (kenv.find? ci.name).isSome then
        if sameTrustedTheorem kenv ci then continue
        return ← rejected s!"the candidate redeclares {ci.name}, a constant of the trusted modules"
      if ci.name.getRoot == `Challenge then
        return ← rejected s!"the candidate declares {ci.name}; the Challenge namespace is the service's"
      if let some first := newConstants.get? ci.name then
        if sameCandidateTheorem first ci then continue
        return ← rejected s!"the candidate declares {ci.name} twice"
      newConstants := newConstants.insert ci.name ci
      count := count + 1
  let kenv ← try Kernel.Environment.replay newConstants kenv
    catch e => return ← rejected s!"the kernel rejects the candidate: {e}"
  if (kenv.find? cand).isNone then
    return ← rejected s!"the candidate has no constant {cand}"
  -- the challenge: the candidate's constant has the target's type
  let decl := Declaration.thmDecl {
    name := `Challenge.proof, levelParams := [], type := mkConst target, value := mkConst cand }
  match kenv.addDeclCore 0 0 decl (cancelTk? := none) with
  | .error e =>
    let msg ← (e.toMessageData {}).toString
    return ← rejected s!"the kernel rejects Challenge.proof : {target} := {cand}: {msg}"
  | .ok kenv' =>
    let axioms := axiomsOf kenv' `Challenge.proof
    jsonOut [("status", "accepted"), ("reason", Json.null),
      ("axioms", Json.arr (axioms.map fun a => Json.str a.toString)), ("replayed", Lean.toJson count)]
    return 0

/-! ## The scored path: the soundness shape, the instance, and the general-layer measures -/

def natT : Expr := mkConst ``Nat
def costT : Expr := mkConst ``CompactCheck.Cost
def certT : Expr := mkConst ``CompactCheck.Cert
def weightsT : Expr := mkApp (mkConst ``CompactCheck.Weights) (mkConst ``Rat)
def prodT (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) a b
def optionT (a : Expr) : Expr := mkApp (mkConst ``Option [Level.zero]) a
def someE (a v : Expr) : Expr := mkApp2 (mkConst ``Option.some [Level.zero]) a v
def pairE (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) a b x y
def eqE (ty a b : Expr) : Expr := mkApp3 (mkConst ``Eq [Level.one]) ty a b
def envE (w c : Expr) : Expr := mkApp2 (mkConst ``CompactCheck.Env.mk) w c

/-- The checker run by the counting interpreter: `D Interp.counting : CostM Nat`. -/
def counted (D : Name) : Expr := mkApp (mkConst D) (mkConst ``CompactCheck.Interp.counting)

/-- The soundness shape of a checker `D : Checker`:
    `∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
      CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCorrect graph w task`. -/
def soundType (D graph task : Name) (count : Name := ``CompactCheck.numCorrect) : Expr :=
  -- inside the hypothesis: w = bvar 3, c = bvar 2, n = bvar 1, cost = bvar 0
  let hyp := eqE (optionT (prodT natT costT))
    (mkApp3 (mkConst ``CompactCheck.CostM.exec) natT (counted D) (envE (mkBVar 3) (mkBVar 2)))
    (someE (prodT natT costT) (pairE natT costT (mkBVar 1) (mkBVar 0)))
  -- inside the conclusion: w = bvar 4, c = bvar 3, n = bvar 2, cost = bvar 1, h = bvar 0
  let concl := mkApp4 (mkConst ``LE.le [Level.zero]) natT (mkConst ``instLENat) (mkBVar 2)
    (mkApp3 (mkConst count) (mkConst graph) (mkBVar 4) (mkConst task))
  mkForall `w .default weightsT (mkForall `c .default certT (mkForall `n .default natT
    (mkForall `cost .default costT (mkForall `h .default hyp concl))))

/-- The instance: `CostM.billed (D Interp.counting) ⟨weights, cert⟩ = some (n, bill)`. -/
def instanceType (D weights cert : Name) (n bill : Nat) : Expr :=
  eqE (optionT (prodT natT natT))
    (mkApp3 (mkConst ``CompactCheck.CostM.billed) natT (counted D) (envE (mkConst weights) (mkConst cert)))
    (someE (prodT natT natT) (pairE natT natT (mkNatLit n) (mkNatLit bill)))

/-! A planned checker `D : List Nat → Checker` takes a plan: whole numbers that steer it (which inputs to group,
where a loop stops), read for free as Lean data, never through the interpreter. The plan is not trusted: the
soundness shape quantifies over every plan, and the general layer may not mention the protected module's `plan`
(`generalMayUse`); only the instance runs `D` on it. -/

def listNatT : Expr := mkApp (mkConst ``List [Level.zero]) natT

/-- A planned checker on the plan `p`, run by the counting interpreter: `D p Interp.counting : CostM Nat`. -/
def countedPlanned (D : Name) (p : Expr) : Expr := mkApp2 (mkConst D) p (mkConst ``CompactCheck.Interp.counting)

/-- The soundness shape of a planned checker, for every plan:
    `∀ (p : List Nat) (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
      CostM.exec (D p Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCorrect graph w task`. -/
def soundTypePlanned (D graph task : Name) (count : Name := ``CompactCheck.numCorrect) : Expr :=
  -- inside the hypothesis: p = bvar 4, w = bvar 3, c = bvar 2, n = bvar 1, cost = bvar 0
  let hyp := eqE (optionT (prodT natT costT))
    (mkApp3 (mkConst ``CompactCheck.CostM.exec) natT (countedPlanned D (mkBVar 4)) (envE (mkBVar 3) (mkBVar 2)))
    (someE (prodT natT costT) (pairE natT costT (mkBVar 1) (mkBVar 0)))
  -- inside the conclusion: p = bvar 5, w = bvar 4, c = bvar 3, n = bvar 2, cost = bvar 1, h = bvar 0
  let concl := mkApp4 (mkConst ``LE.le [Level.zero]) natT (mkConst ``instLENat) (mkBVar 2)
    (mkApp3 (mkConst count) (mkConst graph) (mkBVar 4) (mkConst task))
  mkForall `p .default listNatT (mkForall `w .default weightsT (mkForall `c .default certT (mkForall `n .default natT
    (mkForall `cost .default costT (mkForall `h .default hyp concl)))))

/-- The planned instance: `CostM.billed (D plan Interp.counting) ⟨weights, cert⟩ = some (n, bill)`, on the
    protected module's plan. -/
def instanceTypePlanned (D weights cert plan : Name) (n bill : Nat) : Expr :=
  eqE (optionT (prodT natT natT))
    (mkApp3 (mkConst ``CompactCheck.CostM.billed) natT (countedPlanned D (mkConst plan)) (envE (mkConst weights) (mkConst cert)))
    (someE (prodT natT natT) (pairE natT natT (mkNatLit n) (mkNatLit bill)))

/-! A network on real inputs (policy v20): the protected `task` is a real task, and a count of cells bounds
the probability of a correct answer for weights that hold a right table of cut-point bounds. -/

def rtaskT : Expr := mkConst ``CompactCheck.RTask

/-- `QuantileBounds task.bins w` (SpecReal.lean), named: this program does not import it. -/
def quantileBoundsE (task : Name) (w : Expr) : Expr :=
  mkApp2 (mkConst `CompactCheck.QuantileBounds) (mkApp (mkConst ``CompactCheck.RTask.bins) (mkConst task)) w

/-- `CellsBound n graph w task` (SpecReal.lean), named; with `bound` = `CompactCheck.WrongCellsBound`, the
    claim of a proof of wrong cells (SpecWrongReal.lean, policy v25). -/
def cellsBoundE (n : Expr) (graph : Name) (w : Expr) (task : Name) (bound : Name := `CompactCheck.CellsBound) :
    Expr :=
  mkApp4 (mkConst bound) n (mkConst graph) w (mkConst task)

/-- The soundness shape of a checker `D : Checker` on a network on real inputs:
    `∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost), QuantileBounds task.bins w →
      CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task`. -/
def soundTypeReal (D graph task : Name) (bound : Name := `CompactCheck.CellsBound) : Expr :=
  -- inside the table hypothesis: w = bvar 3, c = bvar 2, n = bvar 1, cost = bvar 0
  let hq := quantileBoundsE task (mkBVar 3)
  -- inside the run's hypothesis: w = bvar 4, c = bvar 3, n = bvar 2, cost = bvar 1, hq = bvar 0
  let hyp := eqE (optionT (prodT natT costT))
    (mkApp3 (mkConst ``CompactCheck.CostM.exec) natT (counted D) (envE (mkBVar 4) (mkBVar 3)))
    (someE (prodT natT costT) (pairE natT costT (mkBVar 2) (mkBVar 1)))
  -- inside the conclusion: w = bvar 5, c = bvar 4, n = bvar 3, cost = bvar 2, hq = bvar 1, h = bvar 0
  let concl := cellsBoundE (mkBVar 3) graph (mkBVar 5) task bound
  mkForall `w .default weightsT (mkForall `c .default certT (mkForall `n .default natT
    (mkForall `cost .default costT (mkForall `hq .default hq (mkForall `h .default hyp concl)))))

/-- The same for a planned checker, for every plan:
    `∀ (p : List Nat) (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost), QuantileBounds task.bins w →
      CostM.exec (D p Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task`. -/
def soundTypeRealPlanned (D graph task : Name) (bound : Name := `CompactCheck.CellsBound) : Expr :=
  -- inside the table hypothesis: p = bvar 4, w = bvar 3, c = bvar 2, n = bvar 1, cost = bvar 0
  let hq := quantileBoundsE task (mkBVar 3)
  -- inside the run's hypothesis: p = bvar 5, w = bvar 4, c = bvar 3, n = bvar 2, cost = bvar 1, hq = bvar 0
  let hyp := eqE (optionT (prodT natT costT))
    (mkApp3 (mkConst ``CompactCheck.CostM.exec) natT (countedPlanned D (mkBVar 5)) (envE (mkBVar 4) (mkBVar 3)))
    (someE (prodT natT costT) (pairE natT costT (mkBVar 2) (mkBVar 1)))
  -- inside the conclusion: p = bvar 6, w = bvar 5, c = bvar 4, n = bvar 3, cost = bvar 2, hq = bvar 1, h = bvar 0
  let concl := cellsBoundE (mkBVar 3) graph (mkBVar 5) task bound
  mkForall `p .default listNatT (mkForall `w .default weightsT (mkForall `c .default certT (mkForall `n .default natT
    (mkForall `cost .default costT (mkForall `hq .default hq (mkForall `h .default hyp concl))))))

/-- `numWrong` (SpecWrong.lean), named: this program does not import it. -/
def numWrongName : Name := `CompactCheck.numWrong

/-- `WrongCellsBound` (SpecWrongReal.lean), named: the claim of a proof of wrong cells on a network on real
    inputs (policy v25). -/
def wrongCellsBoundName : Name := `CompactCheck.WrongCellsBound

/-- The soundness statement asked of the checker `D` on the protected module `prot`: on tokens (`soundType`) or,
    when the protected `task` is a real task, on real inputs (`soundTypeReal`); an error when the protected
    module lacks what the statement names. -/
def soundStatement (kenv : Kernel.Environment) (prot D : Name) (planned : Bool) (wrong : Bool := false) :
    Except String Expr :=
  let graph := prot ++ `graph
  let task := prot ++ `task
  match kenv.find? task with
  | none => .error s!"the protected module has no constant {task}"
  | some ci =>
    if wrong then
      -- a proof of wrong inputs (policy v24, SpecWrong.lean): the same shape with `numWrong` for `numCorrect`,
      -- named, since this program does not import it. On a network on real inputs (policy v25,
      -- SpecWrongReal.lean): the real shape with `WrongCellsBound` for `CellsBound`, under the same table.
      if ci.type == rtaskT then
        match [`CompactCheck.QuantileBounds, wrongCellsBoundName].find? (fun c => (kenv.find? c).isNone) with
        | some c => .error s!"the candidate's imports have no {c}, which the statement of a proof of wrong cells names: import CompactCheck.SpecWrongReal"
        | none => .ok (if planned then soundTypeRealPlanned D graph task wrongCellsBoundName
            else soundTypeReal D graph task wrongCellsBoundName)
      else if (kenv.find? numWrongName).isNone then
        .error s!"the candidate's imports have no {numWrongName}, which the statement of a proof of wrong inputs names: import CompactCheck.SpecWrong"
      else .ok (if planned then soundTypePlanned D graph task numWrongName else soundType D graph task numWrongName)
    else if ci.type == rtaskT then
      match [`CompactCheck.QuantileBounds, `CompactCheck.CellsBound].find? (fun c => (kenv.find? c).isNone) with
      | some c => .error s!"the protected module's imports have no {c}, which the statement on real inputs names"
      | none => .ok (if planned then soundTypeRealPlanned D graph task else soundTypeReal D graph task)
    else .ok (if planned then soundTypePlanned D graph task else soundType D graph task)

/-- The candidate's constants, by name: `none` with a reason if one is a trusted constant's name (other than an
    identical copy of a trusted theorem, `sameTrustedTheorem`, which is left out), is in the `Challenge`
    namespace, or is declared twice (other than a second copy of the same theorem, `sameCandidateTheorem`,
    which is left out). -/
def candidateConstants (kenv : Kernel.Environment) (oleans : List String) :
    IO (Except String (Std.HashMap Name ConstantInfo)) := do
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for path in oleans do
    for ci in ← oleanConstants path do
      if (kenv.find? ci.name).isSome then
        if sameTrustedTheorem kenv ci then continue
        return .error s!"the candidate redeclares {ci.name}, a constant of the trusted modules"
      if ci.name.getRoot == `Challenge then
        return .error s!"the candidate declares {ci.name}; the Challenge namespace is the service's"
      if let some first := cs.get? ci.name then
        if sameCandidateTheorem first ci then continue
        return .error s!"the candidate declares {ci.name} twice"
      cs := cs.insert ci.name ci
  return .ok cs

/-! ## An auxiliary lemma: replayed, a proposition, its axioms listed -/

def runLemma (cand : Name) (trusted : List Name) (oleans : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (trusted.toArray.map fun m => { module := m : Import }) {} (trustLevel := 0)
  let kenv := env.toKernelEnv
  let cs ← match ← candidateConstants kenv oleans with
    | .ok cs => pure cs
    | .error e => return ← rejected e
  let kenv ← try Kernel.Environment.replay cs kenv
    catch e => return ← rejected s!"the kernel rejects the candidate: {e}"
  let some ci := kenv.find? cand | return ← rejected s!"the candidate has no constant {cand}"
  unless ci matches .thmInfo _ do
    return ← rejected s!"{cand} is not a theorem"
  -- its statement is a proposition, by the kernel (so a `theorem` of a data type is not a lemma)
  let isProp := match Kernel.check (Environment.ofKernelEnv kenv) {} ci.type with
    | .ok sort => match Kernel.whnf (Environment.ofKernelEnv kenv) {} sort with
      | .ok (.sort u) => u.isZero
      | _ => false
    | .error _ => false
  unless isProp do
    return ← rejected s!"the statement of {cand} is not a proposition"
  let axioms := axiomsOf kenv cand
  jsonOut [("status", "accepted"), ("reason", Json.null), ("statement", toString ci.type),
    ("axioms", Json.arr (axioms.map fun a => Json.str a.toString)), ("replayed", Lean.toJson cs.size)]
  return 0

/-- The constants of the candidate that `roots` use, transitively through the candidate's constants
    (theorems included: this is a dependency closure, not the computational one of `runClosure`),
    completed so that every inductive type comes with its whole mutual block, constructors and recursors,
    as `Kernel.Environment.replay` needs them together. -/
partial def dependencyClosure (cs : Std.HashMap Name ConstantInfo) (roots : List Name) : NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := roots
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if visited.contains n then continue
      let some ci := cs.get? n | continue
      visited := visited.insert n
      for m in ci.getUsedConstantsAsSet.toList do
        if !visited.contains m && cs.contains m then stack := m :: stack
      -- the inductive block
      let block : List Name := match ci with
        | .inductInfo info => info.all
        | .ctorInfo info => [info.induct]
        | .recInfo info => info.all
        | _ => []
      for i in block do
        if let some (.inductInfo info) := cs.get? i then
          for m in i :: info.ctors do
            if !visited.contains m then stack := m :: stack
          -- the recursors of the block are the candidate's recInfo constants pointing at it
          for (r, rci) in cs.toList do
            if let .recInfo rinfo := rci then
              if rinfo.all.contains i && !visited.contains r then stack := r :: stack
  return visited

/-- The description size of an expression: every node counts 1 (an application, a binder, a constant, a
    variable), a natural number literal 1 per bit, a string literal 8 per byte (1 per bit), so that a
    number of `b` bits costs at least `b` however it is written (a numeral or a string: `b`; a list of
    booleans or a Church numeral: at least `2 b`, one node per bit and one per constructor or application);
    a numeral `OfNat.ofNat _ n _` is counted once. A table can live in literals, in constructors, or in
    the shape of applications alone (`fun c0 c1 z => c0 (c1 (c0 z))` carries bits), so the whole term is
    measured, as a tree: a subterm that occurs twice counts twice (the cache below only saves recomputing
    it), which is at least the length of any description of it. This bounds the description length of the
    general layer's data; it does not show the absence of compressed information. -/
partial def descSize (e : Expr) : Nat :=
  go e |>.run' {}
where
  go (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
    if let some n := (← get).get? e then return n
    let n ← match e with
      | .lit (.natVal n) => pure (max 1 (Nat.log2 n + 1))
      | .lit (.strVal s) => pure (max 1 (8 * s.utf8ByteSize))
      | .app .. =>
        let f := e.getAppFn
        let args := e.getAppArgs
        if f.isConstOf ``OfNat.ofNat && args.size == 3 then
          pure (1 + (← go args[1]!))
        else
          let mut s ← go f
          for a in args do s := s + 1 + (← go a)
          pure s
      | .lam _ ty b _ => pure (1 + (← go ty) + (← go b))
      | .forallE _ ty b _ => pure (1 + (← go ty) + (← go b))
      | .letE _ ty v b _ => pure (1 + (← go ty) + (← go v) + (← go b))
      | .mdata _ b => go b
      | .proj _ _ b => pure (1 + (← go b))
      | _ => pure 1
    modify (·.insert e n)
    return n

/-- The computational closure of the checker: the candidate's definitions it uses, transitively, through
    definitions and never through theorems (a proof computes nothing). What the checker computes is a
    function of these bodies and of the interpreter, so this is where free data could steer it, and the
    description-size budget is measured here: over the bodies, with no exemption by name (a name is the
    author's to choose). -/
partial def computationalClosure (cs : Std.HashMap Name ConstantInfo) (root : Name) : NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if visited.contains n then continue
      let some ci := cs.get? n | continue
      if ci matches .thmInfo _ then continue
      visited := visited.insert n
      for m in ci.getUsedConstantsAsSet.toList do
        if !visited.contains m && cs.contains m then stack := m :: stack
  return visited

/-- The description size of a definition: its body. -/
def bodyLitWeight (ci : ConstantInfo) : Nat :=
  match ci.value? with | some v => descSize v | none => 0

/-- Replay a set of the candidate's constants into the kernel environment, timed. -/
def replayTimed (kenv : Kernel.Environment) (cs : Std.HashMap Name ConstantInfo) :
    IO (Except String (Kernel.Environment × Nat)) := do
  let t0 ← IO.monoMsNow
  try
    let kenv' ← Kernel.Environment.replay cs kenv
    return .ok (kenv', (← IO.monoMsNow) - t0)
  catch e => return .error s!"the kernel rejects the candidate: {e}"

/-- Ask the kernel to accept `name : type := value`. -/
def challenge (kenv : Kernel.Environment) (name : Name) (type : Expr) (value : Name) :
    IO (Except String Kernel.Environment) := do
  if (kenv.find? value).isNone then return .error s!"the candidate has no constant {value}"
  let decl := Declaration.thmDecl { name, levelParams := [], type, value := mkConst value }
  match kenv.addDeclCore 0 0 decl (cancelTk? := none) with
  | .error e => return .error s!"the kernel rejects {name} := {value}: {← (e.toMessageData {}).toString}"
  | .ok kenv' => return .ok kenv'

/-- `graph` or `task` of a protected module: `Protected.<module>.graph`, `Protected.<module>.task`. Since
    17 November 2026 the network has a module of its own (`Protected.N_<network>`) with the same definitions
    as the claim's, so the rule is about the namespace, not about one module's name. A constant of that name
    that the candidate declares itself is one of the candidate's: it is followed, and what it uses is
    checked like the rest (`runClosure`, `runScore`). -/
def protectedGraphOrTask (n : Name) : Bool :=
  match n with
  | .str (.str (.str .anonymous "Protected") _) s => s == "graph" || s == "task"
  | _ => false

/-- The protected constants the general layer may use: the graph and the task (the statement of
    soundness mentions them); not the weights, the certificate, the plan, the claim or the target, of
    whichever protected module. -/
def generalMayUse (_prot : Name) (n : Name) : Bool :=
  n.getRoot != `Protected || protectedGraphOrTask n

def runScore (prot D sound : Name) (inst? : Option Name) (n bill : Nat) (trusted : List Name) (oleans : List String)
    (planned : Bool := false) (wrong : Bool := false) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (trusted.toArray.map fun m => { module := m : Import }) {} (trustLevel := 0)
  let kenv := env.toKernelEnv
  for c in [prot ++ `graph, prot ++ `weights, prot ++ `task, prot ++ `cert] ++ (if planned then [prot ++ `plan] else []) do
    if (kenv.find? c).isNone then
      return ← rejected s!"the protected module has no constant {c}"
  let cs ← match ← candidateConstants kenv oleans with
    | .ok cs => pure cs
    | .error e => return ← rejected e
  for c in [D, sound] ++ inst?.toList do
    if !cs.contains c then return ← rejected s!"the candidate has no constant {c}"
  -- the general layer: the checker and its soundness proof, with everything they depend on
  let general := dependencyClosure cs [D, sound]
  for g in general do
    let some ci := cs.get? g | continue
    for m in ci.getUsedConstantsAsSet.toList do
      if !generalMayUse prot m then
        return ← rejected s!"the general layer ({g}) uses the protected constant {m}; only a protected module's graph and task ({prot}.graph, {prot}.task, or the network module's) may appear outside the instance"
  let generalMap : Std.HashMap Name ConstantInfo := general.foldl (fun m g => match cs.get? g with
    | some ci => m.insert g ci | none => m) {}
  let restMap : Std.HashMap Name ConstantInfo := cs.fold (fun m k v => if general.contains k then m else m.insert k v) {}
  let (kenv, generalMs) ← match ← replayTimed kenv generalMap with
    | .ok r => pure r
    | .error e => return ← rejected e
  let comp := computationalClosure cs D
  let mut lits : Nat := 0
  let mut litsBy : Array (String × Json) := #[]
  for g in comp do
    let some ci := cs.get? g | continue
    let w := bodyLitWeight ci
    lits := lits + w
    if w > 0 then litsBy := litsBy.push (g.toString, Lean.toJson w)
  let (kenv, restMs) ← match ← replayTimed kenv restMap with
    | .ok r => pure r
    | .error e => return ← rejected e
  let t0 ← IO.monoMsNow
  let soundT ← match soundStatement kenv prot D planned wrong with
    | .ok t => pure t
    | .error e => return ← rejected e
  let kenv ← match ← challenge kenv `Challenge.sound soundT sound with
    | .ok k => pure k
    | .error e => return ← rejected e
  -- the instance, when the candidate proves one. Without it (`sound`) the checker's run on the network is
  -- not the kernel's: the service makes it with the compiled checker (`probe`), and says so in its receipt
  let kenv ← match inst? with
    | none => pure kenv
    | some inst =>
      let instT := if planned then instanceTypePlanned D (prot ++ `weights) (prot ++ `cert) (prot ++ `plan) n bill
        else instanceType D (prot ++ `weights) (prot ++ `cert) n bill
      match ← challenge kenv `Challenge.instance instT inst with
      | .ok k => pure k
      | .error e => return ← rejected e
  let challengeMs := (← IO.monoMsNow) - t0
  let axioms := (axiomsOf kenv `Challenge.sound ++ (if inst?.isSome then axiomsOf kenv `Challenge.instance else #[])).toList.eraseDups.toArray.qsort Name.lt
  jsonOut [("status", "accepted"), ("reason", Json.null),
    ("axioms", Json.arr (axioms.map fun a => Json.str a.toString)), ("replayed", Lean.toJson cs.size),
    ("general", Json.mkObj [("constants", Lean.toJson general.size), ("checker_constants", Lean.toJson comp.size),
      ("description_size", Lean.toJson lits), ("size_by", Json.mkObj litsBy.toList), ("kernel_ms", Lean.toJson generalMs)]),
    ("rest", Json.mkObj [("constants", Lean.toJson restMap.size), ("kernel_ms", Lean.toJson restMs)]),
    ("challenge_ms", Lean.toJson challengeMs)]
  return 0

/-! ## Verification and scoring in one replay

`check` and then `score` replayed every constant of a scored candidate through the kernel twice, in two
processes. `check-score` does both with one replay: the general layer first, timed, then the rest, as `score`
does; the target's challenge then decides acceptance exactly as in `check`, and the scoring challenges and
measures are `score`'s. What scoring needs before any replay (the protected constants, the three names, what
the general layer refers to) is looked at first: when it fails, scoring is refused with `score`'s reason and the
candidate is replayed in one piece, as `check` does. The output is `check`'s, with `scoring`: `score`'s output
(its `status` accepted or rejected). -/

/-- Why scoring cannot go ahead, before any replay; none when it can. -/
def scorePrecheck (kenv : Kernel.Environment) (cs : Std.HashMap Name ConstantInfo) (prot D sound inst : Name)
    (planned : Bool) : Option String := Id.run do
  for c in [prot ++ `graph, prot ++ `weights, prot ++ `task, prot ++ `cert] ++ (if planned then [prot ++ `plan] else []) do
    if (kenv.find? c).isNone then
      return some s!"the protected module has no constant {c}"
  for c in [D, sound, inst] do
    if !cs.contains c then return some s!"the candidate has no constant {c}"
  for g in dependencyClosure cs [D, sound] do
    let some ci := cs.get? g | continue
    for m in ci.getUsedConstantsAsSet.toList do
      if !generalMayUse prot m then
        return some s!"the general layer ({g}) uses the protected constant {m}; only a protected module's graph and task ({prot}.graph, {prot}.task, or the network module's) may appear outside the instance"
  return none

def runCheckScore (target cand prot D sound inst : Name) (n bill : Nat) (trusted : List Name) (oleans : List String)
    (planned : Bool := false) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (trusted.toArray.map fun m => { module := m : Import }) {} (trustLevel := 0)
  let kenv := env.toKernelEnv
  if kenv.find? target |>.isNone then
    return ← rejected s!"the target {target} is not a constant of the trusted modules"
  let cs ← match ← candidateConstants kenv oleans with
    | .ok cs => pure cs
    | .error e => return ← rejected e
  let refusal := scorePrecheck kenv cs prot D sound inst planned
  -- the one replay: the general layer first, timed, then the rest (all of it at once when scoring is refused)
  let general : NameSet := if refusal.isSome then {} else dependencyClosure cs [D, sound]
  let generalMap : Std.HashMap Name ConstantInfo := general.foldl (fun m g => match cs.get? g with
    | some ci => m.insert g ci | none => m) {}
  let restMap : Std.HashMap Name ConstantInfo := cs.fold (fun m k v => if general.contains k then m else m.insert k v) {}
  let (kenv, generalMs) ← match ← replayTimed kenv generalMap with
    | .ok r => pure r
    | .error e => return ← rejected e
  let (kenv, restMs) ← match ← replayTimed kenv restMap with
    | .ok r => pure r
    | .error e => return ← rejected e
  -- acceptance, as in `check`
  if (kenv.find? cand).isNone then
    return ← rejected s!"the candidate has no constant {cand}"
  let decl := Declaration.thmDecl {
    name := `Challenge.proof, levelParams := [], type := mkConst target, value := mkConst cand }
  let kenv ← match kenv.addDeclCore 0 0 decl (cancelTk? := none) with
    | .error e =>
      let msg ← (e.toMessageData {}).toString
      return ← rejected s!"the kernel rejects Challenge.proof : {target} := {cand}: {msg}"
    | .ok k => pure k
  let axioms := axiomsOf kenv `Challenge.proof
  -- scoring, as in `score`
  let refused (why : String) : Json := Json.mkObj [("status", "rejected"), ("reason", why)]
  let scoring ← match refusal with
    | some why => pure (refused why)
    | none => do
      let comp := computationalClosure cs D
      let mut lits : Nat := 0
      let mut litsBy : Array (String × Json) := #[]
      for g in comp do
        let some ci := cs.get? g | continue
        let w := bodyLitWeight ci
        lits := lits + w
        if w > 0 then litsBy := litsBy.push (g.toString, Lean.toJson w)
      let t0 ← IO.monoMsNow
      let instT := if planned then instanceTypePlanned D (prot ++ `weights) (prot ++ `cert) (prot ++ `plan) n bill
        else instanceType D (prot ++ `weights) (prot ++ `cert) n bill
      match soundStatement kenv prot D planned with
      | .error e => pure (refused e)
      | .ok soundT =>
        match ← challenge kenv `Challenge.sound soundT sound with
        | .error e => pure (refused e)
        | .ok kenv1 =>
          match ← challenge kenv1 `Challenge.instance instT inst with
          | .error e => pure (refused e)
          | .ok kenv2 =>
            let challengeMs := (← IO.monoMsNow) - t0
            let axs := (axiomsOf kenv2 `Challenge.sound ++ axiomsOf kenv2 `Challenge.instance).toList.eraseDups.toArray.qsort Name.lt
            pure (Json.mkObj [("status", "accepted"), ("reason", Json.null),
              ("axioms", Json.arr (axs.map fun a => Json.str a.toString)), ("replayed", Lean.toJson cs.size),
              ("general", Json.mkObj [("constants", Lean.toJson general.size), ("checker_constants", Lean.toJson comp.size),
                ("description_size", Lean.toJson lits), ("size_by", Json.mkObj litsBy.toList), ("kernel_ms", Lean.toJson generalMs)]),
              ("rest", Json.mkObj [("constants", Lean.toJson restMap.size), ("kernel_ms", Lean.toJson restMs)]),
              ("challenge_ms", Lean.toJson challengeMs)])
  jsonOut [("status", "accepted"), ("reason", Json.null),
    ("axioms", Json.arr (axioms.map fun a => Json.str a.toString)), ("replayed", Lean.toJson cs.size),
    ("scoring", scoring)]
  return 0

/-! ## The description size of a checker, for calibration and for a candidate's own development -/

def runSize (D : Name) (trusted : List Name) (oleans : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (trusted.toArray.map fun m => { module := m : Import }) {} (trustLevel := 0)
  let kenv := env.toKernelEnv
  let cs ← match ← candidateConstants kenv oleans with
    | .ok cs => pure cs
    | .error e => return ← rejected e
  let comp := computationalClosure cs D
  let mut total : Nat := 0
  let mut by_ : Array (String × Json) := #[]
  for g in comp do
    let some ci := cs.get? g | continue
    let w := bodyLitWeight ci
    total := total + w
    by_ := by_.push (g.toString, Lean.toJson w)
  jsonOut [("status", "ok"), ("size", Lean.toJson total), ("constants", Lean.toJson comp.size), ("by", Json.mkObj by_.toList)]
  return 0

/-! ## The closure of a checker against the allowlist -/

/-- The structures projected in `e` by a primitive projection (`Expr.proj`, which names no projection
    function), with the field index: `I.ginterval` written as such is a constant to check, but an elaborator
    can build the same access as `Expr.proj CompactCheck.Interp i I`, and the closure check must see that too. -/
partial def primitiveProjections (e : Expr) (acc : Array (Name × Nat) := #[]) : Array (Name × Nat) :=
  match e with
  | .proj s i b => primitiveProjections b (acc.push (s, i))
  | .app f a => primitiveProjections a (primitiveProjections f acc)
  | .lam _ t b _ | .forallE _ t b _ => primitiveProjections b (primitiveProjections t acc)
  | .letE _ t v b _ => primitiveProjections b (primitiveProjections v (primitiveProjections t acc))
  | .mdata _ b => primitiveProjections b acc
  | _ => acc

def runClosure (root : Name) (allowPath : String) (_prot : Name) (trusted : List Name) (oleans : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let imports := trusted.toArray.map fun m => { module := m : Import }
  let env ← importModules imports {} (trustLevel := 0)
  let kenv := env.toKernelEnv
  let allow : NameSet := (← IO.FS.lines allowPath).foldl (fun s (line : String) =>
    let l : String := line.toSlice.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then s else s.insert l.toName) {}
  let mut cand : Std.HashMap Name ConstantInfo := {}
  for path in oleans do
    for ci in ← oleanConstants path do
      cand := cand.insert ci.name ci
  let mut visited : NameSet := {}
  let mut offending : Array Name := #[]
  let mut stack : List Name := [root]
  if !cand.contains root then
    jsonOut [("status", "refused"), ("offending", Json.arr #[Json.str root.toString]),
      ("reason", s!"{root} is not a constant of the candidate")]
    return 0
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if visited.contains n then continue
      visited := visited.insert n
      match cand.get? n with
      | some ci =>
        -- the candidate's own constant: a proof computes nothing; a definition is followed
        if ci matches .thmInfo _ then continue
        for m in ci.getUsedConstantsAsSet.toList do
          if !visited.contains m then stack := m :: stack
        -- a primitive projection of a trusted structure counts as its projection function (the field's name)
        for (st, i) in primitiveProjections ci.type ++ (ci.value?.map primitiveProjections |>.getD #[]) do
          if cand.contains st then continue
          match (getStructureFields env st)[i]? with
          | some f =>
            let n := st ++ f
            if !visited.contains n then stack := n :: stack
          | none => offending := offending.push (st ++ Name.mkSimple s!"proj{i}")
      | none =>
        match kenv.find? n with
        | some (.thmInfo _) => continue
        | _ =>
          if !allow.contains n && !protectedGraphOrTask n then
            offending := offending.push n
  let sorted := offending.qsort Name.lt
  -- the description size, measured as `score` measures it (the same closure and the same weights), so that a
  -- development compile can show it before a submission
  let comp := computationalClosure cand root
  let mut lits : Nat := 0
  let mut litsBy : Array (String × Json) := #[]
  for g in comp do
    let some ci := cand.get? g | continue
    let w := bodyLitWeight ci
    lits := lits + w
    if w > 0 then litsBy := litsBy.push (g.toString, Lean.toJson w)
  jsonOut [("status", if sorted.isEmpty then "ok" else "refused"),
    ("offending", Json.arr (sorted.map fun a => Json.str a.toString)), ("visited", Lean.toJson visited.size),
    ("checker_constants", Lean.toJson comp.size), ("description_size", Lean.toJson lits),
    ("size_by", Json.mkObj litsBy.toList)]
  return 0

/-! ## The protected module against the network file -/

unsafe def evalProtected (mod : Name) :
    IO (Except String (CompactCheck.Graph × CompactCheck.Weights Rat × String × List Nat)) := do
  -- trusted modules only here (the generated module and what it imports), so their initializers may run
  enableInitializersExecution
  let env ← importModules #[{ module := mod }] {} (trustLevel := 0) (loadExts := true)
  return do
    let g ← env.evalConst CompactCheck.Graph {} (mod ++ `graph)
    let w ← env.evalConst (CompactCheck.Weights Rat) {} (mod ++ `weights)
    let t ← env.evalConst CompactCheck.Task {} (mod ++ `task)
    return (g, w, t.name, t.space)

@[implemented_by evalProtected]
opaque evalProtectedSafe (mod : Name) :
    IO (Except String (CompactCheck.Graph × CompactCheck.Weights Rat × String × List Nat))

/-- The constants of the protected module of a network on real inputs: its task is a real task. -/
unsafe def evalProtectedReal (mod : Name) :
    IO (Except String (CompactCheck.Graph × CompactCheck.Weights Rat × CompactCheck.RTask)) := do
  enableInitializersExecution
  let env ← importModules #[{ module := mod }] {} (trustLevel := 0) (loadExts := true)
  return do
    let g ← env.evalConst CompactCheck.Graph {} (mod ++ `graph)
    let w ← env.evalConst (CompactCheck.Weights Rat) {} (mod ++ `weights)
    let t ← env.evalConst CompactCheck.RTask {} (mod ++ `task)
    return (g, w, t)

@[implemented_by evalProtectedReal]
opaque evalProtectedRealSafe (mod : Name) :
    IO (Except String (CompactCheck.Graph × CompactCheck.Weights Rat × CompactCheck.RTask))

/-- Two graphs are the same: the same sizes, operations and output. -/
def sameGraph (a b : CompactCheck.Graph) : Bool :=
  a.positions == b.positions && a.values == b.values && a.nodes == b.nodes && a.output == b.output

/-- Two real tasks are the same: the same name, number of positions, number of bins and label. -/
def sameRTask (a b : CompactCheck.RTask) : Bool :=
  a.name == b.name && a.positions == b.positions && a.bins == b.bins && a.kind == b.kind

/-- `protected` on a network on real inputs: the file read with `parseRealNetwork`, its graph, weights and
    real task compared with the module's, and the test of the table of cut-point bounds run on the module's
    weights. The domain is the number of cells, `bins ^ positions`. -/
def runProtectedReal (j : Json) (netPath : String) (mod : Name) : IO UInt32 := do
  let net ← match CompactCheck.parseRealNetwork j with
    | .ok n => pure n
    | .error e => do
      jsonOut [("status", "mismatch"), ("reason", s!"cannot read {netPath}: {e}")]
      return 0
  match ← evalProtectedRealSafe mod with
  | .error e =>
    jsonOut [("status", "mismatch"), ("reason", s!"cannot evaluate the module's constants: {e}")]
  | .ok (g, w, t) =>
    if !sameGraph g net.graph then
      jsonOut [("status", "mismatch"), ("reason", "the graph differs from the network file's")]
    else if !(w == net.weights) then
      jsonOut [("status", "mismatch"), ("reason", "the weights differ from the network file's")]
    else if !sameRTask t net.task then
      jsonOut [("status", "mismatch"), ("reason", "the task differs from the network file's")]
    else
      -- the table of cut-point bounds, tested on the very weights the protected module defines: `true` makes
      -- `QuantileBounds t.bins weights` hold (quantileBounds_of_ok), the hypothesis of every soundness
      -- statement on real inputs
      let t0 ← IO.monoMsNow
      let table := CompactCheck.quantileBoundsOk t.bins w
      let ms := (← IO.monoMsNow) - t0
      jsonOut [("status", "ok"), ("network", net.network), ("inputs", "real"),
        ("positions", Lean.toJson t.positions), ("bins", Lean.toJson t.bins),
        ("domain", Lean.toJson (t.bins ^ t.positions)), ("table", Lean.toJson table), ("table_ms", Lean.toJson ms)]
  return 0

def runProtected (netPath : String) (mod : Name) (olean : String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- the module we evaluate must be the file the service compiled
  let (data, _) ← readModuleData olean
  unless data.constants.any (·.name == mod ++ `Target) do
    jsonOut [("status", "mismatch"), ("reason", s!"{olean} does not define {mod}.Target")]
    return 0
  let j ← CompactCheck.readJson netPath
  match CompactCheck.networkInputs j with
  | .error e =>
    jsonOut [("status", "mismatch"), ("reason", s!"cannot read {netPath}: {e}")]
    return 0
  | .ok (some _) => return ← runProtectedReal j netPath mod
  | .ok none => pure ()
  let net ← match CompactCheck.parseNetwork j with
    | .ok n => pure n
    | .error e => do
      jsonOut [("status", "mismatch"), ("reason", s!"cannot read {netPath}: {e}")]
      return 0
  match ← evalProtectedSafe mod with
  | .error e =>
    jsonOut [("status", "mismatch"), ("reason", s!"cannot evaluate the module's constants: {e}")]
  | .ok (g, w, tname, tspace) =>
    if !sameGraph g net.graph then
      jsonOut [("status", "mismatch"), ("reason", "the graph differs from the network file's")]
    else if !(w == net.weights) then
      jsonOut [("status", "mismatch"), ("reason", "the weights differ from the network file's")]
    else if tname != net.task.name || tspace != net.task.space then
      jsonOut [("status", "mismatch"), ("reason", "the task differs from the network file's")]
    else
      jsonOut [("status", "ok"), ("network", net.network),
        ("domain", Lean.toJson (CompactCheck.shapeSize net.task.space))]
  return 0

/-! ## The checker run on other weights: the last-bits test

`acceptcheck probe <protected module> <checker> <network.json>... -- <module>=<olean>...` runs a scored
proof's checker, as compiled, with the proof's own certificate (and plan, `probe-planned`), on the weights of
each network file given, and prints the count and the bill of each run. The service gives it the network itself
and copies of it whose weights differ in their last bits (scripts/accept.py, `last_bits`).

What it is for. A checker computes for free on whatever its own code holds, so one that holds the network's
weights can compare the real weights with them at a few charged operations each and do all its work on its
copy. Its count stands or falls with that comparison: change the last bit of a weight and it certifies
nothing. A checker that computes on the weights it is given certifies what it certified, give or take the
inputs whose evidence hung on those bits.

What it is not. It runs compiled code, not the kernel: the kernel's run is the instance theorem, and one
more run of it per copy would cost what the whole check costs. So the first file must be the network
itself, and the service compares that run with what the kernel established; and a candidate module that
gives a definition another compiled implementation, or runs code when loaded, is not run at all
(`replacesCompiledCode`). A checker without compiled code (`noncomputable`) cannot be run, and the probe
says so; so it does of a name whose type is not a checker's. And it sees a copy only where the copy is
compared exactly: a rounded copy with a tolerance passes. -/

/-- Whether a compiled module gives a definition other compiled code than its body (`implemented_by`,
    `extern` or `csimp` entries, or `export`, a name under which the interpreter may find other code) or runs
    code when it is loaded (`initialize`). A scored checker runs in the kernel; the last-bits test runs it
    compiled, and is about the same checker only if the two are the same code; and loading a candidate's
    module must run nothing of the candidate's. -/
def replacesCompiledCode (data : ModuleData) : Option String :=
  -- the extensions in which Lean keeps these attributes; one of them has entries only in a module that uses it
  let marks : List (Name × String) := [(`Lean.Compiler.implementedByAttr, "implemented_by"), (`Lean.externAttr, "extern"),
    (`Lean.exportAttr, "export"), (`Lean.Compiler.CSimp.ext, "csimp"), (`Lean.regularInitAttr, "initialize"),
    (`Lean.builtinInitAttr, "builtin_initialize")]
  data.entries.findSome? fun (ext, entries) =>
    if entries.size > 0 then (marks.find? (·.1 == ext)).map (·.2) else none

/-- A line of the probe's output, written out at once: the service reads how far a probe came from the lines
    it wrote, also when the process ended in the candidate's code. -/
def jsonOutNow (fields : List (String × Json)) : IO Unit := do
  jsonOut fields
  (← IO.getStdout).flush

/-- The compiled checker as a function of the weights. An error says whose it is: the candidate's (true) when
    its checker is not a checker or has no compiled code to run, the service's otherwise. Before the checker's
    own code is first touched, the line `{"status":"loaded"}` is written: what ends the process after it is the
    candidate's.

    The compiled object is read as the function its type says it is, so the type is checked first, by the
    kernel: `Checker`, or `List Nat → Checker` for a planned one. For a scored proof the soundness and instance
    statements have said so already; a development preview may be asked about any name. -/
unsafe def evalCheckerImpl (prot D module : Name) (planned : Bool) (native : Option String) :
    IO (Except (Bool × String) (CompactCheck.Weights Rat → Option (Nat × Nat))) := do
  -- Lean loads compiled code only with initializers enabled. The trusted modules' may run, as for
  -- `evalProtected`; the candidate's modules have none (`runProbe` refuses one that has)
  enableInitializersExecution
  -- the native library goes in before the modules are imported: importing a module runs its native
  -- initializer when one is found, and the library's code reads what that sets (its constants)
  if let some lib := native then
    try Lean.loadDynlib lib
    catch e => return .error (false, s!"native: the library cannot be loaded: {e}")
  let env ← importModules #[{ module := prot }, { module := module }] {} (trustLevel := 0) (loadExts := true)
  let checker := mkConst ``CompactCheck.Checker
  let expected := if planned then mkForall `plan .default (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)) checker else checker
  let typed := match env.find? D with
    | some ci => ci.levelParams.isEmpty && (match Kernel.isDefEq env {} ci.type expected with
      | .ok same => same
      | .error _ => false)
    | none => false
  unless typed do
    return .error (true, s!"not a checker: the type of {D} is not {if planned then "List Nat → Checker" else "Checker"}")
  let cert ← match env.evalConst CompactCheck.Cert {} (prot ++ `cert) with
    | .ok c => pure c
    | .error e => return .error (false, s!"the protected certificate cannot be read: {e}")
  let plan ← if planned then
      match env.evalConst (List Nat) {} (prot ++ `plan) with
      | .ok p => pure p
      | .error e => return .error (false, s!"the protected plan cannot be read: {e}")
    else pure []
  jsonOutNow [("status", "loaded")]
  -- a checker is a function of an interpreter, which lives one universe up: `evalConst` gives the compiled
  -- object, read here as the function it is. With a native library Lean is told to take a definition's
  -- machine code where it finds it (the library's, for the candidate's modules), and interprets the rest
  let opts : Options := if native.isSome then ({} : Options).setBool `interpreter.prefer_native true else {}
  match env.evalConst NonScalar opts D with
  | .error e => return .error (true, e)
  | .ok obj =>
    if planned then
      let d : List Nat → CompactCheck.Checker := unsafeCast obj
      return .ok fun w => CompactCheck.CostM.billed (d plan CompactCheck.Interp.counting) ⟨w, cert⟩
    else
      let d : CompactCheck.Checker := unsafeCast obj
      return .ok fun w => CompactCheck.CostM.billed (d CompactCheck.Interp.counting) ⟨w, cert⟩

@[implemented_by evalCheckerImpl]
opaque evalChecker (prot D module : Name) (planned : Bool) (native : Option String) :
    IO (Except (Bool × String) (CompactCheck.Weights Rat → Option (Nat × Nat)))

/-- Run the checker on every network file. The checker's type is not checked here: the service calls this
    for a proof the kernel has scored, whose soundness and instance statements apply `D` as a checker.

    The output is one JSON object per line and the last line decides. Everything of the service's is done
    first (the modules read, the network files parsed, the protected certificate and plan evaluated); then
    `{"status":"loaded"}`, and `{"status":"run","done":k,"count":n,"bill":b}` after each run, with what that
    run gave (so the run on the network is known when a later run is stopped). So a process that ends without a
    last word (a stack that overflows, memory, the time limit) ended in the candidate's code exactly when
    `loaded` was written.

    `native` (policy v18) is a shared library the service built from the C that Lean wrote when it compiled
    the candidate's modules and the network's: the same compiled code, as machine code, so the candidate's part
    of a run is not interpreted. The count and the bill are what they are without it. When the library cannot
    be loaded the answer is `{"status":"native_failed"}` and the service runs the checker interpreted. -/
def runProbe (prot D : Name) (planned : Bool) (nets : List String) (modules : List (String × String))
    (native : Option String := none) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- the candidate's modules: none may replace compiled code or run code when loaded, and one declares the checker
  let mut home : Option Name := none
  for (m, olean) in modules do
    let (data, _) ← readModuleData olean
    if let some what := replacesCompiledCode data then
      jsonOut [("status", "replaced"), ("by", what), ("module", m)]
      return 0
    if data.constants.any (·.name == D) then home := some m.toName
  let some module := home
    | jsonOut [("status", "error"), ("reason", s!"none of the candidate's modules declares {D}")]
      return 0
  let mut weights : Array (CompactCheck.Weights Rat) := #[]
  for path in nets do
    -- a network on tokens or on real inputs: either way, the checker is run on its weights
    let j ← CompactCheck.readJson path
    let read : Except String (CompactCheck.Weights Rat) := do
      match ← CompactCheck.networkInputs j with
      | some _ => return (← CompactCheck.parseRealNetwork j).weights
      | none => return (← CompactCheck.parseNetwork j).weights
    match read with
    | .ok w => weights := weights.push w
    | .error e =>
      jsonOut [("status", "error"), ("reason", s!"cannot read {path}: {e}")]
      return 0
  let run ← match ← evalChecker prot D module planned native with
    | .ok f => pure f
    | .error (false, e) =>
      jsonOut [("status", if e.startsWith "native: " then "native_failed" else "error"), ("reason", e)]
      return 0
    | .error (true, e) =>
      jsonOut [("status", if e.startsWith "not a checker" then "untyped" else "uncompiled"), ("reason", e)]
      return 0
  let mut runs : Array Json := #[]
  for w in weights do
    let (n, bill) := match run w with
      | some (n, bill) => (Lean.toJson n, Lean.toJson bill)
      | none => (Json.null, Json.null)
    runs := runs.push (Json.mkObj [("count", n), ("bill", bill)])
    jsonOutNow [("status", "run"), ("done", Lean.toJson runs.size), ("count", n), ("bill", bill)]
  jsonOut [("status", "ok"), ("runs", Json.arr runs)]
  return 0


/-! ## Language models (branch `lm-task`)

A proof about a language model's loss is a counted checker `D : LMChecker` and a theorem
`LMSoundC D cfg data` (`CompactCheck/LM/Counted.lean`), where `cfg` and `data` are the protected module's:
the claim's settings and token sequences. The checker is a function of an interpreter, as a network's is, so
it computes on the weights only through charged operations, and its bill is its length (plus one per
parameter read). The weights are never a Lean module: the kernel checks soundness for all weights and
precisions (`lmsound`), and the service runs the checker by compiled code over intervals at the claim's
precision on the weights read from the model file (`lmprobe`), as it does for networks under policy v15. -/

/-- `LMSoundC D <prot>.cfg <prot>.data`. -/
def lmSoundType (prot D : Name) : Expr :=
  mkApp3 (mkConst ``CompactCheck.LM.LMSoundC) (mkConst D) (mkConst (prot ++ `cfg)) (mkConst (prot ++ `data))

/-- Replay the candidate and ask the kernel for `Challenge.sound : LMSoundC D cfg data := sound`. The
    checker and its proof may use, of the protected constants, only `cfg` and `data`. -/
def runLMSound (prot D sound : Name) (trusted : List Name) (oleans : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (trusted.toArray.map fun m => { module := m : Import }) {} (trustLevel := 0)
  let kenv := env.toKernelEnv
  for c in [prot ++ `cfg, prot ++ `data, ``CompactCheck.LM.LMSoundC] do
    if (kenv.find? c).isNone then
      return ← rejected s!"the trusted modules have no constant {c}"
  let cs ← match ← candidateConstants kenv oleans with
    | .ok cs => pure cs
    | .error e => return ← rejected e
  for c in [D, sound] do
    if !cs.contains c then return ← rejected s!"the candidate has no constant {c}"
  let general := dependencyClosure cs [D, sound]
  for g in general do
    let some ci := cs.get? g | continue
    for m in ci.getUsedConstantsAsSet.toList do
      if m.getRoot == `Protected && m != prot ++ `cfg && m != prot ++ `data then
        return ← rejected s!"{g} uses the protected constant {m}; only {prot}.cfg and {prot}.data may appear"
  let (kenv, kernelMs) ← match ← replayTimed kenv cs with
    | .ok r => pure r
    | .error e => return ← rejected e
  let kenv ← match ← challenge kenv `Challenge.sound (lmSoundType prot D) sound with
    | .ok k => pure k
    | .error e => return ← rejected e
  let axioms := (axiomsOf kenv `Challenge.sound).qsort Name.lt
  jsonOut [("status", "accepted"), ("reason", Json.null),
    ("axioms", Json.arr (axioms.map fun a => Json.str a.toString)), ("replayed", Lean.toJson cs.size),
    ("general_constants", Lean.toJson general.size), ("kernel_ms", Lean.toJson kernelMs)]
  return 0

/-- A checker's run, as a function of the precision and the weights (`runC D`). -/
abbrev LMRun := (F : Nat) → CompactCheck.LM.PParams → CompactCheck.LM.Billed (CompactCheck.LM.IV F)

/-- The compiled checker of a language model, with the protected settings and data. As for networks: the
    checker's type is checked by the kernel first, `{"status":"loaded"}` is written before its code is first
    touched, and an error says whose it is (the candidate's: true). -/
unsafe def evalLMCheckerImpl (prot D module : Name) (native : Option String) :
    IO (Except (Bool × String) (LMRun × CompactCheck.LM.Config × List (List Nat))) := do
  enableInitializersExecution
  if let some lib := native then
    try Lean.loadDynlib lib
    catch e => return .error (false, s!"native: the library cannot be loaded: {e}")
  let env ← importModules #[{ module := prot }, { module := module }] {} (trustLevel := 0) (loadExts := true)
  let expected := mkConst ``CompactCheck.LM.LMChecker
  let typed := match env.find? D with
    | some ci => ci.levelParams.isEmpty && (match Kernel.isDefEq env {} ci.type expected with
      | .ok same => same
      | .error _ => false)
    | none => false
  unless typed do
    return .error (true, s!"not a checker: the type of {D} is not LMChecker")
  let cfg ← match env.evalConst CompactCheck.LM.Config {} (prot ++ `cfg) with
    | .ok c => pure c
    | .error e => return .error (false, s!"the protected settings cannot be read: {e}")
  let data ← match env.evalConst (List (List Nat)) {} (prot ++ `data) with
    | .ok d => pure d
    | .error e => return .error (false, s!"the protected data cannot be read: {e}")
  jsonOutNow [("status", "loaded")]
  let opts : Options := if native.isSome then ({} : Options).setBool `interpreter.prefer_native true else {}
  match env.evalConst NonScalar opts D with
  | .error e => return .error (true, e)
  | .ok obj =>
    let d : CompactCheck.LM.LMChecker := unsafeCast obj
    return .ok (fun F P => CompactCheck.LM.runC d F P, cfg, data)

@[implemented_by evalLMCheckerImpl]
opaque evalLMChecker (prot D module : Name) (native : Option String) :
    IO (Except (Bool × String) (LMRun × CompactCheck.LM.Config × List (List Nat)))

def sameLMConfig (a b : CompactCheck.LM.Config) : Bool :=
  a.heads == b.heads && a.dModel == b.dModel && a.eps == b.eps && a.attnDiv == b.attnDiv &&
    a.geluC == b.geluC && a.geluA == b.geluA

/-- Run a language model's checker over intervals at precision `prec` on the weights of each model file, with
    its bill. A file whose settings or token sequences are not the protected module's is refused (the claim is
    about the protected ones), and so are weights whose shapes are not the settings' (`PWellFormed`), on which
    a sound checker's bound would claim nothing. With `rows`, every matrix product computes its rows in
    parallel. -/
def runLMProbe (prot D : Name) (models : List String) (modules : List (String × String))
    (native : Option String := none) (prec : Nat := CompactCheck.LM.lmPrec) (rows : Bool := false) :
    IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut home : Option Name := none
  for (m, olean) in modules do
    let (data, _) ← readModuleData olean
    if let some what := replacesCompiledCode data then
      jsonOut [("status", "replaced"), ("by", what), ("module", m)]
      return 0
    if data.constants.any (·.name == D) then home := some m.toName
  let some module := home
    | jsonOut [("status", "error"), ("reason", s!"none of the candidate's modules declares {D}")]
      return 0
  let mut files : Array CompactCheck.LM.LMFile := #[]
  for path in models do
    try files := files.push (← CompactCheck.LM.readLM path)
    catch e =>
      jsonOut [("status", "error"), ("reason", s!"cannot read {path}: {e}")]
      return 0
  let (run, cfg, data) ← match ← evalLMChecker prot D module native with
    | .ok r => pure r
    | .error (false, e) =>
      jsonOut [("status", if e.startsWith "native: " then "native_failed" else "error"), ("reason", e)]
      return 0
    | .error (true, e) =>
      jsonOut [("status", if e.startsWith "not a checker" then "untyped" else "uncompiled"), ("reason", e)]
      return 0
  for f in files do
    unless sameLMConfig f.cfg cfg && f.data == data do
      jsonOut [("status", "error"),
        ("reason", s!"the model file's settings or token sequences are not {prot}'s")]
      return 0
    unless decide (CompactCheck.LM.PWellFormed cfg f.params data) do
      jsonOut [("status", "error"),
        ("reason", "the model file's weights do not have the shapes of the settings and the data")]
      return 0
  let mut runs : Array Json := #[]
  for f in files do
    let P := if rows then f.params.map id fun W => { W with par := true } else f.params
    let t0 ← IO.monoMsNow
    let r := run prec P
    let bill := r.bill
    let ms := (← IO.monoMsNow) - t0
    let bound := match r.val.upper with
      | some q => Json.str s!"{q.num}/{q.den}"
      | none => Json.null
    let params := CompactCheck.LM.paramCount P
    let bruteBill := CompactCheck.LM.bruteBill cfg data P
    let row := Json.mkObj [("bound", bound), ("bill", Lean.toJson bill), ("ms", Lean.toJson ms)]
    runs := runs.push row
    jsonOutNow [("status", "run"), ("done", Lean.toJson runs.size), ("bound", bound), ("prec", Lean.toJson prec),
      ("tokens", Lean.toJson (CompactCheck.LM.predicted data)), ("params", Lean.toJson params),
      ("bill", Lean.toJson bill), ("length", Lean.toJson (params + bill)),
      ("brute_bill", Lean.toJson bruteBill), ("brute_length", Lean.toJson (params + bruteBill)),
      ("ms", Lean.toJson ms)]
  jsonOut [("status", "ok"), ("runs", Json.arr runs)]
  return 0

end Accept

def usage : String :=
  "usage: acceptcheck check <target> <candidate const> <trusted modules...> -- <candidate oleans...>\n" ++
  "       acceptcheck score <protected module> <checker> <sound> <instance> <count> <bill> <trusted modules...> -- <candidate oleans...>\n" ++
  "       acceptcheck score-planned <protected module> <checker> <sound> <instance> <count> <bill> <trusted modules...> -- <candidate oleans...>\n" ++
  "       acceptcheck sound[-planned] <protected module> <checker> <sound> <trusted modules...> -- <candidate oleans...>\n" ++
  "       acceptcheck sound-wrong[-planned] <protected module> <checker> <sound> <trusted modules...> -- <candidate oleans...>\n" ++
  "       acceptcheck check-score <target> <candidate const> <protected module> <checker> <sound> <instance> <count> <bill> <trusted modules...> -- <candidate oleans...>\n" ++
  "       acceptcheck check-score-planned <target> <candidate const> <protected module> <checker> <sound> <instance> <count> <bill> <trusted modules...> -- <candidate oleans...>\n" ++
  "       acceptcheck lemma <theorem> <trusted modules...> -- <candidate oleans...>\n" ++
  "       acceptcheck probe[-planned] <protected module> <checker> [--native=<library>] <network.json>... -- <module>=<olean>...\n" ++
  "       acceptcheck size <checker const> <trusted modules...> -- <candidate oleans...>\n" ++
  "       acceptcheck closure <checker const> <allowlist> <protected module> <trusted modules...> -- <candidate oleans...>\n" ++
  "       acceptcheck protected <network.json> <protected module> <protected olean>\n" ++
  "       acceptcheck lmsound <protected module> <checker> <sound> <trusted modules...> -- <candidate oleans...>\n" ++
  "       acceptcheck lmprobe <protected module> <checker> [--native=<library>] [--prec=<F>] [--rows] <model.json>... -- <module>=<olean>..."

def checkScore (target cand prot D sound inst n bill : String) (rest : List String) (planned : Bool) : IO UInt32 := do
  let (trusted, oleans) := rest.span (· != "--")
  let oleans := oleans.drop 1
  match n.toNat?, bill.toNat? with
  | some n, some bill =>
    if oleans.isEmpty then
      IO.eprintln usage
      return 2
    Accept.runCheckScore target.toName cand.toName prot.toName D.toName sound.toName inst.toName n bill
      (trusted.map String.toName) oleans (planned := planned)
  | _, _ =>
    IO.eprintln usage
    return 2

/-- `sound[-planned]`: the general part of a scored proof alone. Every constant of the candidate is replayed,
    the general layer first and timed, and the kernel is asked for the soundness statement of the checker. No
    instance is asked for: the service runs the compiled checker for the count and the bill (`probe`). -/
def soundOnly (prot D sound : String) (rest : List String) (planned : Bool) (wrong : Bool := false) : IO UInt32 := do
  let (trusted, oleans) := rest.span (· != "--")
  let oleans := oleans.drop 1
  if oleans.isEmpty then
    IO.eprintln usage
    return 2
  Accept.runScore prot.toName D.toName sound.toName none 0 0 (trusted.map String.toName) oleans (planned := planned)
    (wrong := wrong)

def main (args : List String) : IO UInt32 := do
  match args with
  | "check" :: target :: cand :: rest =>
    let (trusted, oleans) := rest.span (· != "--")
    let oleans := oleans.drop 1
    if oleans.isEmpty then
      IO.eprintln usage
      return 2
    Accept.runCheck target.toName cand.toName (trusted.map String.toName) oleans
  | "score" :: prot :: D :: sound :: inst :: n :: bill :: rest =>
    let (trusted, oleans) := rest.span (· != "--")
    let oleans := oleans.drop 1
    match n.toNat?, bill.toNat? with
    | some n, some bill =>
      if oleans.isEmpty then
        IO.eprintln usage
        return 2
      Accept.runScore prot.toName D.toName sound.toName (some inst.toName) n bill (trusted.map String.toName) oleans
    | _, _ =>
      IO.eprintln usage
      return 2
  | "score-planned" :: prot :: D :: sound :: inst :: n :: bill :: rest =>
    let (trusted, oleans) := rest.span (· != "--")
    let oleans := oleans.drop 1
    match n.toNat?, bill.toNat? with
    | some n, some bill =>
      if oleans.isEmpty then
        IO.eprintln usage
        return 2
      Accept.runScore prot.toName D.toName sound.toName (some inst.toName) n bill (trusted.map String.toName) oleans (planned := true)
    | _, _ =>
      IO.eprintln usage
      return 2
  | "sound" :: prot :: D :: sound :: rest =>
    soundOnly prot D sound rest false
  | "sound-planned" :: prot :: D :: sound :: rest =>
    soundOnly prot D sound rest true
  | "sound-wrong" :: prot :: D :: sound :: rest =>  -- wrong inputs: n ≤ numWrong (v24); wrong cells: WrongCellsBound (v25)
    soundOnly prot D sound rest false (wrong := true)
  | "sound-wrong-planned" :: prot :: D :: sound :: rest =>
    soundOnly prot D sound rest true (wrong := true)
  | "check-score" :: target :: cand :: prot :: D :: sound :: inst :: n :: bill :: rest =>
    checkScore target cand prot D sound inst n bill rest false
  | "check-score-planned" :: target :: cand :: prot :: D :: sound :: inst :: n :: bill :: rest =>
    checkScore target cand prot D sound inst n bill rest true
  | "size" :: D :: rest =>
    let (trusted, oleans) := rest.span (· != "--")
    let oleans := oleans.drop 1
    if oleans.isEmpty then
      IO.eprintln usage
      return 2
    Accept.runSize D.toName (trusted.map String.toName) oleans
  | "closure" :: root :: allow :: prot :: rest =>
    let (trusted, oleans) := rest.span (· != "--")
    let oleans := oleans.drop 1
    if oleans.isEmpty then
      IO.eprintln usage
      return 2
    Accept.runClosure root.toName allow prot.toName (trusted.map String.toName) oleans
  | "lemma" :: cand :: rest =>
    let (trusted, oleans) := rest.span (· != "--")
    let oleans := oleans.drop 1
    if oleans.isEmpty then
      IO.eprintln usage
      return 2
    Accept.runLemma cand.toName (trusted.map String.toName) oleans
  | ["protected", net, mod, olean] => Accept.runProtected net mod.toName olean
  | "lmsound" :: prot :: D :: sound :: rest =>
    let (trusted, oleans) := rest.span (· != "--")
    let oleans := oleans.drop 1
    if oleans.isEmpty then
      IO.eprintln usage
      return 2
    Accept.runLMSound prot.toName D.toName sound.toName (trusted.map String.toName) oleans
  | "lmprobe" :: prot :: d :: rest =>
    let (files, pairs) := rest.span (· != "--")
    let native := (files.find? (·.startsWith "--native=")).map fun (s : String) => "=".intercalate ((s.splitOn "=").drop 1)
    let prec := match files.find? (·.startsWith "--prec=") with
      | some (s : String) => (s.drop 7).toNat!
      | none => CompactCheck.LM.lmPrec
    let rows := files.contains "--rows"
    let models := files.filter fun (s : String) => !s.startsWith "--"
    let modules := (pairs.drop 1).filterMap fun (s : String) => match s.splitOn "=" with
      | m :: f :: more => some (m, "=".intercalate (f :: more))
      | _ => none
    if models.isEmpty || modules.isEmpty then
      IO.eprintln usage
      return 2
    Accept.runLMProbe prot.toName d.toName models modules native prec rows
  | cmd@"probe" :: prot :: d :: rest | cmd@"probe-planned" :: prot :: d :: rest =>
    let (files, pairs) := rest.span (· != "--")
    -- `--native=<library>` among the network files: the candidate's compiled code as machine code
    let native := (files.find? (·.startsWith "--native=")).map fun (s : String) => "=".intercalate ((s.splitOn "=").drop 1)
    let nets := files.filter (!·.startsWith "--native=")
    let modules := (pairs.drop 1).filterMap fun (s : String) => match s.splitOn "=" with
      | m :: f :: more => some (m, "=".intercalate (f :: more))
      | _ => none
    if nets.isEmpty || modules.isEmpty then
      IO.eprintln usage
      return 2
    Accept.runProbe prot.toName d.toName (cmd == "probe-planned") nets modules native
  | _ =>
    IO.eprintln usage
    return 2
