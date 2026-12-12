import CompactCheck.Json
import CompactCheck.LM.Packed

/-!
# Reading a language model and its dataset

Two formats, written by `scripts/export_lm.py`. Both give a packed model (`LM/Packed.lean`): each
matrix as integers with one exponent, each vector as rationals.

`compactcheck-lm-v2`, everything in one JSON file:

    {"format": "compactcheck-lm-v2", "model": name,
     "config": {"layers": L, "heads": H, "d_model": d, "eps": [m, e], "attn_div": [m, e],
                "gelu_c": [m, e], "gelu_a": [m, e]},
     "weights": [{"name": ..., "shape": [...], "ints": [...], "exp": e}, ...],
     "data": [[token, ...], ...]}

`compactcheck-lm-bin-v1`, for large models: the same JSON without `ints` and `exp`; each weight
has an `offset` into the binary file named by `bin` (next to the JSON file), which holds float32
values, little-endian, row-major. Every float32 is decoded exactly (`decodeF32`); infinities and
NaNs are refused.

Numbers are exact: `[m, e]` is `m * 2^e`. The weights are `wte`, `wpe`, `ln_f.g`, `ln_f.b` and, for
each block `i`, `h.i.ln_1.g`, `h.i.ln_1.b`, `h.i.attn.w`, `h.i.attn.b`, `h.i.proj.w`, `h.i.proj.b`,
`h.i.ln_2.g`, `h.i.ln_2.b`, `h.i.fc.w`, `h.i.fc.b`, `h.i.mproj.w`, `h.i.mproj.b`. A matrix has one
row per output (GPT-2's `Conv1D` weights transposed). Reading is not part of any theorem: the
theorems are about the values read here. Shapes are checked by `PWellFormed`, which gives the
claim's `WellFormed`.

This file uses only core Lean.
-/

namespace CompactCheck.LM

open Lean (Json)

def lmFormat : String := "compactcheck-lm-v2"

def lmBinFormat : String := "compactcheck-lm-bin-v1"

/-- `[m, e]` as `m * 2^e`. -/
def parsePair (what : String) (j : Json) : Except String Rat := do
  match ← j.getArr? with
  | #[m, e] => return dyadic (← m.getInt?) (← e.getInt?)
  | _ => throw s!"{what}: [m, e] was expected"

/-- One tensor, read: its shape, its integers and their common exponent. -/
structure RawTensor where
  shape : List Nat
  ints : Array Int
  exp : Int

/-- A tensor as a packed matrix. -/
def RawTensor.toPMat (name : String) (t : RawTensor) : Except String PMat :=
  match t.shape with
  | [r, c] =>
    if t.ints.size = r * c then .ok { rows := r, cols := c, ints := t.ints, exp := t.exp }
    else .error s!"weight {name}: {t.ints.size} entries for shape {t.shape}"
  | s => .error s!"weight {name}: a matrix was expected, not shape {s}"

/-- A tensor as a vector of rationals. -/
def RawTensor.toVec (name : String) (t : RawTensor) : Except String (List Rat) :=
  match t.shape with
  | [n] =>
    if t.ints.size = n then .ok (t.ints.toList.map (dyadic · t.exp))
    else .error s!"weight {name}: {t.ints.size} entries for shape {t.shape}"
  | s => .error s!"weight {name}: a vector was expected, not shape {s}"

/-- An IEEE binary32 value as `(m, e)`, the value being `m * 2^e`; `none` for an infinity or a
    NaN. -/
def decodeF32 (u : UInt32) : Option (Int × Int) :=
  let ex := ((u >>> 23) &&& 0xFF).toNat
  let fr := (u &&& 0x7FFFFF).toNat
  if ex == 255 then none else
  let m : Nat := if ex == 0 then fr else fr + 8388608
  let e : Int := if ex == 0 then -149 else (ex : Int) - 150
  some (if (u >>> 31) == 1 then -(m : Int) else m, e)

/-- The float32 at byte `off`, little-endian. -/
def f32At (b : ByteArray) (off : Nat) : UInt32 :=
  b[off]!.toUInt32 ||| (b[off + 1]!.toUInt32 <<< 8) ||| (b[off + 2]!.toUInt32 <<< 16) |||
    (b[off + 3]!.toUInt32 <<< 24)

/-- `n` float32 values from byte `off` on, as integers with their smallest exponent. -/
def decodeTensor (name : String) (b : ByteArray) (off n : Nat) :
    Except String (Array Int × Int) := do
  if b.size < off + 4 * n then throw s!"weight {name}: the binary file ends before its values"
  let mut ms : Array Int := Array.mkEmpty n
  let mut es : Array Int := Array.mkEmpty n
  let mut emin : Option Int := none
  for k in [0:n] do
    match decodeF32 (f32At b (off + 4 * k)) with
    | none => throw s!"weight {name}: entry {k} is not a finite float"
    | some (m, e) =>
      ms := ms.push m
      es := es.push e
      if m != 0 then
        emin := some (match emin with | some x => min x e | none => e)
  let e0 := emin.getD 0
  let mut ints : Array Int := Array.mkEmpty n
  for k in [0:n] do
    let m := ms[k]!
    ints := ints.push (if m == 0 then 0 else m * 2 ^ (es[k]! - e0).toNat)
  return (ints, e0)

/-- A language model and its dataset. -/
structure LMFile where
  model : String
  cfg : Config
  params : PParams
  data : List (List Nat)

/-- The model, from its JSON header and, for the binary format, the bytes of its weights. -/
def parseLMWith (j : Json) (bin : Option ByteArray) : Except String LMFile := do
  let fmt ← j.getObjValAs? String "format"
  unless fmt == lmFormat || fmt == lmBinFormat do
    throw s!"the format is neither {lmFormat} nor {lmBinFormat}"
  let model ← j.getObjValAs? String "model"
  let c ← j.getObjVal? "config"
  let layers ← c.getObjValAs? Nat "layers"
  let heads ← c.getObjValAs? Nat "heads"
  let d ← c.getObjValAs? Nat "d_model"
  let eps ← parsePair "eps" (← c.getObjVal? "eps")
  let attnDiv ← parsePair "attn_div" (← c.getObjVal? "attn_div")
  let geluC ← parsePair "gelu_c" (← c.getObjVal? "gelu_c")
  let geluA ← parsePair "gelu_a" (← c.getObjVal? "gelu_a")
  let raw ← (← j.getObjValAs? (Array Json) "weights").mapM fun w => do
    let name ← w.getObjValAs? String "name"
    let shape ← w.getObjValAs? (List Nat) "shape"
    if fmt == lmFormat then
      let e ← w.getObjValAs? Int "exp"
      let ints ← w.getObjValAs? (Array Int) "ints"
      return (name, ({ shape, ints, exp := e } : RawTensor))
    else
      let off ← w.getObjValAs? Nat "offset"
      let some b := bin | throw "the binary file was not read"
      let (ints, e) ← decodeTensor name b off (shape.foldl (· * ·) 1)
      return (name, ({ shape, ints, exp := e } : RawTensor))
  let get (n : String) : Except String RawTensor :=
    match raw.find? (·.1 == n) with
    | some p => .ok p.2
    | none => .error s!"no weight {n}"
  let vec (n : String) : Except String (List Rat) := do (← get n).toVec n
  let mat (n : String) : Except String PMat := do (← get n).toPMat n
  let blocks ← (List.range layers).mapM fun i => do
    let p := s!"h.{i}."
    return ({ ln1g := ← vec (p ++ "ln_1.g"), ln1b := ← vec (p ++ "ln_1.b"),
              attnW := ← mat (p ++ "attn.w"), attnB := ← vec (p ++ "attn.b"),
              projW := ← mat (p ++ "proj.w"), projB := ← vec (p ++ "proj.b"),
              ln2g := ← vec (p ++ "ln_2.g"), ln2b := ← vec (p ++ "ln_2.b"),
              fcW := ← mat (p ++ "fc.w"), fcB := ← vec (p ++ "fc.b"),
              mprojW := ← mat (p ++ "mproj.w"), mprojB := ← vec (p ++ "mproj.b") } :
              Block Rat PMat)
  let params : PParams :=
    { wte := ← mat "wte", wpe := ← mat "wpe", blocks := blocks, lnfG := ← vec "ln_f.g",
      lnfB := ← vec "ln_f.b" }
  let data ← j.getObjValAs? (List (List Nat)) "data"
  return { model, cfg := { heads, dModel := d, eps, attnDiv, geluC, geluA }, params, data }

/-- Read a model file, and its binary file if it has one. -/
def readLM (path : System.FilePath) : IO LMFile := do
  let j ← readJson path
  let bin ← match j.getObjValAs? String "bin" with
    | .ok name => some <$> IO.FS.readBinFile ((path.parent.getD ".") / name)
    | .error _ => pure none
  match parseLMWith j bin with
  | .ok f => pure f
  | .error e => throw (IO.userError s!"{path}: {e}")

end CompactCheck.LM
