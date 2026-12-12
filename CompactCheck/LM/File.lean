import CompactCheck.Json
import CompactCheck.LM.Check

/-!
# Reading a language model and its dataset

The format `compactcheck-lm-v1`, written by `scripts/export_lm.py`:

    {"format": "compactcheck-lm-v1", "model": name,
     "config": {"layers": L, "heads": H, "d_model": d, "eps": [m, e], "attn_div": [m, e]},
     "weights": [{"name": ..., "shape": [...], "ints": [...], "exp": e}, ...],
     "data": [[token, ...], ...]}

Numbers are exact: `[m, e]` and every weight entry is `m * 2^e`. The weights are `wte`, `wpe`,
`ln_f.g`, `ln_f.b` and, for each block `i`, `h.i.ln_1.g`, `h.i.ln_1.b`, `h.i.attn.w`, `h.i.attn.b`,
`h.i.proj.w`, `h.i.proj.b`, `h.i.ln_2.g`, `h.i.ln_2.b`, `h.i.fc.w`, `h.i.fc.b`, `h.i.mproj.w`,
`h.i.mproj.b`. A matrix has one row per output (GPT-2's `Conv1D` weights transposed). Reading is
not part of any theorem: the theorems are about the values read here. Shapes are checked by
`WellFormed`, which is part of the claim.

This file uses only core Lean.
-/

namespace CompactCheck.LM

open Lean (Json)

/-- The format written by `scripts/export_lm.py`. -/
def lmFormat : String := "compactcheck-lm-v1"

/-- The rows of a matrix. -/
def toRows (name : String) (t : Tensor Rat) : Except String (List (List Rat)) :=
  match t.shape with
  | [r, c] => .ok ((List.range r).map fun i => (List.range c).map fun j => t.data[i * c + j]!)
  | s => .error s!"weight {name}: a matrix was expected, not shape {s}"

/-- The entries of a vector. -/
def toVec (name : String) (t : Tensor Rat) : Except String (List Rat) :=
  match t.shape with
  | [_] => .ok t.data.toList
  | s => .error s!"weight {name}: a vector was expected, not shape {s}"

/-- `[m, e]` as `m * 2^e`. -/
def parsePair (what : String) (j : Json) : Except String Rat := do
  match ← j.getArr? with
  | #[m, e] => return dyadic (← m.getInt?) (← e.getInt?)
  | _ => throw s!"{what}: [m, e] was expected"

/-- A language model and its dataset. -/
structure LMFile where
  model : String
  cfg : Config
  params : Params Rat
  data : List (List Nat)

def parseLM (j : Json) : Except String LMFile := do
  unless (← j.getObjValAs? String "format") == lmFormat do
    throw s!"the format is not {lmFormat}"
  let model ← j.getObjValAs? String "model"
  let c ← j.getObjVal? "config"
  let layers ← c.getObjValAs? Nat "layers"
  let heads ← c.getObjValAs? Nat "heads"
  let d ← c.getObjValAs? Nat "d_model"
  let eps ← parsePair "eps" (← c.getObjVal? "eps")
  let attnDiv ← parsePair "attn_div" (← c.getObjVal? "attn_div")
  let ws ← (← j.getObjValAs? (Array Json) "weights").mapM parseWeight
  let get (n : String) : Except String (Tensor Rat) :=
    match ws.find? (·.1 == n) with
    | some p => .ok p.2
    | none => .error s!"no weight {n}"
  let vec (n : String) : Except String (List Rat) := do toVec n (← get n)
  let mat (n : String) : Except String (List (List Rat)) := do toRows n (← get n)
  let blocks ← (List.range layers).mapM fun i => do
    let p := s!"h.{i}."
    return ({ ln1g := ← vec (p ++ "ln_1.g"), ln1b := ← vec (p ++ "ln_1.b"),
              attnW := ← mat (p ++ "attn.w"), attnB := ← vec (p ++ "attn.b"),
              projW := ← mat (p ++ "proj.w"), projB := ← vec (p ++ "proj.b"),
              ln2g := ← vec (p ++ "ln_2.g"), ln2b := ← vec (p ++ "ln_2.b"),
              fcW := ← mat (p ++ "fc.w"), fcB := ← vec (p ++ "fc.b"),
              mprojW := ← mat (p ++ "mproj.w"), mprojB := ← vec (p ++ "mproj.b") } : Block Rat)
  let params : Params Rat :=
    { wte := ← mat "wte", wpe := ← mat "wpe", blocks := blocks, lnfG := ← vec "ln_f.g",
      lnfB := ← vec "ln_f.b" }
  let data ← j.getObjValAs? (List (List Nat)) "data"
  return { model, cfg := { heads, dModel := d, eps, attnDiv }, params, data }

end CompactCheck.LM
