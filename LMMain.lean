import CompactCheck.LM.File

/-!
# The `lmcheck` program

    lmcheck <model.json>
        Certified bounds on the total next-token loss of the model on its dataset (lossBounds,
        CompactCheck/LM/Check.lean): one JSON line with the bounds as exact fractions and as
        decimals, the number of predicted tokens and the time taken. lossBounds_sound proves
        lo ≤ loss ≤ hi for the spec's loss over the reals.

    lmcheck seq <model.json>
        The same for each sequence on its own, one JSON line per sequence.

    lmcheck logits <model.json> <i>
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

def load (path : String) : IO LMFile := do
  match parseLM (← readJson path) with
  | .ok f => pure f
  | .error e => throw (IO.userError s!"{path}: {e}")

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let f ← load path
    let t0 ← IO.monoMsNow
    let r := lossBounds f.cfg f.params f.data
    let ms := (← IO.monoMsNow) - t0
    let n := predicted f.data
    match r with
    | none =>
      IO.println (Json.mkObj [("status", Json.str "no bound"), ("model", Json.str f.model),
        ("ms", Lean.toJson ms)]).compress
      return 1
    | some (lo, hi) =>
      IO.println (Json.mkObj ([("status", Json.str "bounded"), ("model", Json.str f.model),
        ("sequences", Lean.toJson f.data.length), ("tokens", Lean.toJson n)] ++
        boundsJson lo hi ++
        [("mean_lower", floatJson (ratFloat lo / Float.ofNat n)),
         ("mean_upper", floatJson (ratFloat hi / Float.ofNat n)),
         ("ms", Lean.toJson ms)])).compress
      return 0
  | ["seq", path] =>
    let f ← load path
    for s in f.data do
      let t0 ← IO.monoMsNow
      let r := lossBounds f.cfg f.params [s]
      let ms := (← IO.monoMsNow) - t0
      match r with
      | none => IO.println (Json.mkObj [("status", Json.str "no bound")]).compress
      | some (lo, hi) =>
        IO.println (Json.mkObj ([("status", Json.str "bounded"),
          ("tokens", Lean.toJson (s.length - 1))] ++
          boundsJson lo hi ++ [("ms", Lean.toJson ms)])).compress
    return 0
  | ["logits", path, i] =>
    let f ← load path
    let s := f.data.getD i.toNat! []
    let z := logits f.cfg (ivParams f.params) s
    for row in z do
      let mids := row.map fun a => match a.val with
        | some (l, h) =>
          Json.str (toString ((Float.ofInt l + Float.ofInt h) / 2 / 18446744073709551616.0))
        | none => Json.null
      let widths := row.map fun a => match a.val with
        | some (l, h) => Lean.toJson (h - l)
        | none => Json.null
      IO.println (Json.mkObj [("mid", Json.arr mids.toArray),
        ("width", Json.arr widths.toArray)]).compress
    return 0
  | _ =>
    IO.eprintln
      "usage: lmcheck <model.json> | lmcheck seq <model.json> | lmcheck logits <model.json> <i>"
    return 2
