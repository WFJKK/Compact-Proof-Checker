import CompactCheck.LM.File
import CompactCheck.LM.Claim

/-!
# The `lmcheck` program

    lmcheck [--prec F] [--rows] [--list] <model.json>
        Certified bounds on the total next-token loss of the model on its dataset: one JSON line
        with the bounds as exact fractions and as decimals, the number of predicted tokens and the
        time taken, and brute force's length (bruteLength, CompactCheck/LM/Claim.lean). The
        intervals have precision 2^-F (64 by default; deep models need more).
        By default the matrices stay packed and the sequences run in parallel, one task each
        (lossBoundsPacked, CompactCheck/LM/Packed.lean); with `--rows` the rows of every matrix
        product run in parallel instead (for a few long sequences); `--list` uses lists of intervals
        (lossBounds, CompactCheck/LM/Check.lean), for small models. Both are proved:
        lo ≤ loss ≤ hi for the spec's loss over the reals.

    lmcheck seq [--prec F] <model.json>
        The same for each sequence on its own, one JSON line per sequence.

    lmcheck logits [--prec F] <model.json> <i>
        The midpoints and widths of the interval logits of sequence i, for comparing with PyTorch.
-/

open CompactCheck CompactCheck.LM
open Lean (Json)

def ratJson (q : ℚ) : Json := Json.str s!"{q.num}/{q.den}"

def ratFloat (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den

def floatJson (x : Float) : Json := Json.str (toString x)

def boundsJson (lo hi : ℚ) : List (String × Json) :=
  [("lower", ratJson lo), ("upper", ratJson hi), ("loss_lower", floatJson (ratFloat lo)),
    ("loss_upper", floatJson (ratFloat hi))]

/-- Every matrix computes the rows of its products in parallel. -/
def rowsParallel (P : PParams) : PParams := P.map id fun W => { W with par := true }

/-- The precision from `--prec F`, and the other arguments. -/
def precision : List String → Nat × List String
  | "--prec" :: f :: rest => (f.toNat!, (precision rest).2)
  | a :: rest => let r := precision rest; (r.1, a :: r.2)
  | [] => (lmPrec, [])

def main (args : List String) : IO UInt32 := do
  let (F, args) := precision args
  match args with
  | ["seq", path] =>
    let f ← readLM path
    for s in f.data do
      let t0 ← IO.monoMsNow
      let r := lossBoundsPacked F f.cfg f.params [s]
      let ms := (← IO.monoMsNow) - t0
      match r with
      | none => IO.println (Json.mkObj [("status", Json.str "no bound")]).compress
      | some (lo, hi) =>
        IO.println (Json.mkObj ([("status", Json.str "bounded"),
          ("tokens", Lean.toJson (s.length - 1))] ++ boundsJson lo hi ++
          [("ms", Lean.toJson ms)])).compress
    return 0
  | ["logits", path, i] =>
    let f ← readLM path
    let s := f.data.getD i.toNat! []
    let z := logits f.cfg (ivPParams F f.params) s
    for row in z do
      let mids := row.map fun (a : IV F) => match a.val with
        | some (l, h) =>
          Json.str (toString ((Float.ofInt l + Float.ofInt h) / 2 / Float.ofNat (2 ^ F)))
        | none => Json.null
      let widths := row.map fun (a : IV F) => match a.val with
        | some (l, h) => Lean.toJson (h - l)
        | none => Json.null
      IO.println (Json.mkObj [("mid", Json.arr mids.toArray),
        ("width", Json.arr widths.toArray)]).compress
    return 0
  | _ =>
    let list := args.contains "--list"
    let rows := args.contains "--rows"
    match args.filter fun a => a != "--list" && a != "--rows" with
    | [path] =>
      let f ← readLM path
      let f := if rows then { f with params := rowsParallel f.params } else f
      let t0 ← IO.monoMsNow
      let r := if list then lossBounds F f.cfg f.params.toQ f.data
        else lossBoundsPacked F f.cfg f.params f.data
      let ms := (← IO.monoMsNow) - t0
      let n := predicted f.data
      match r with
      | none =>
        IO.println (Json.mkObj [("status", Json.str "no bound"), ("model", Json.str f.model),
          ("prec", Lean.toJson F), ("ms", Lean.toJson ms)]).compress
        return 1
      | some (lo, hi) =>
        IO.println (Json.mkObj ([("status", Json.str "bounded"), ("model", Json.str f.model),
          ("prec", Lean.toJson F), ("sequences", Lean.toJson f.data.length),
          ("tokens", Lean.toJson n), ("params", Lean.toJson (paramCount f.params)),
          ("brute_length", Lean.toJson (bruteLength f.cfg f.params f.data))] ++ boundsJson lo hi ++
          [("mean_lower", floatJson (ratFloat lo / Float.ofNat n)),
           ("mean_upper", floatJson (ratFloat hi / Float.ofNat n)),
           ("ms", Lean.toJson ms)])).compress
        return 0
    | _ =>
      IO.eprintln ("usage: lmcheck [--prec F] [--list] <model.json> | lmcheck seq [--prec F] " ++
        "<model.json> | lmcheck logits [--prec F] <model.json> <i>")
      return 2
