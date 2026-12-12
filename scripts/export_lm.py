"""Write a GPT-2 model and a dataset as a file for lmcheck (CompactCheck/LM).

    python3 scripts/export_lm.py <dir> <out.json> [--bin]

Without `--bin`, one JSON file in the format `compactcheck-lm-v2`, every weight as exact integers.
With `--bin`, the format `compactcheck-lm-bin-v1` for large models: a JSON header and, next to it,
`<out>.bin` with the weights as float32 values (each weight must be a float32 exactly).

<dir> holds `model.pt` (a state dict with Hugging Face's GPT-2 names, as `scripts/lm_gpt2.py` or
`GPT2LMHeadModel.state_dict()` give), `config.json` (`n_layer`, `n_head`, `n_embd`,
`layer_norm_epsilon`) and `data.json` (a list of token sequences).

Every weight is written exactly: a float is an integer times a power of two, and a tensor is
written as integers `ints` with one exponent `exp`. `Conv1D` weights, stored input by output, are
transposed so that each row is an output. The numbers in the model's code are the floats it
holds: `eps`, `attn_div` (`d_head ** 0.5`, which Hugging Face's attention divides by), and GELU's
`gelu_c` (`math.sqrt(2 / math.pi)`) and `gelu_a` (`0.044715`).
This script is trusted: the claim is about the weights it writes. `scripts/test_lm.py` checks the
file against PyTorch's float64 loss.
"""

import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import torch

FORMAT = "compactcheck-lm-v2"
BIN_FORMAT = "compactcheck-lm-bin-v1"


def dyadic(x):
    """`[m, e]` with `x = m * 2^e` exactly."""
    f = Fraction(float(x))
    e = -(f.denominator.bit_length() - 1)
    assert f.denominator == 2 ** -e
    return [f.numerator, e]


def exact_tensor(name, t):
    """`{name, shape, ints, exp}` with every entry `ints[i] * 2^exp` exactly."""
    vals = [Fraction(float(v)) for v in t.detach().double().flatten().tolist()]
    for v, w in zip(vals, t.detach().flatten().tolist()):
        assert float(v) == float(w)
    e = min((-(v.denominator.bit_length() - 1) for v in vals), default=0)
    ints = [int(v * Fraction(2) ** -e) for v in vals]
    assert all(Fraction(i) * Fraction(2) ** e == v for i, v in zip(ints, vals))
    return {"name": name, "shape": list(t.shape), "ints": ints, "exp": e}


def tensors(sd, cfg):
    """The weights in lmcheck's names, matrices with one row per output."""
    sd = {k.removeprefix("transformer."): v.detach() for k, v in sd.items()}
    out = [("wte", sd["wte.weight"]), ("wpe", sd["wpe.weight"]), ("ln_f.g", sd["ln_f.weight"]),
           ("ln_f.b", sd["ln_f.bias"])]
    for i in range(cfg["n_layer"]):
        p = f"h.{i}."
        out += [(p + "ln_1.g", sd[p + "ln_1.weight"]), (p + "ln_1.b", sd[p + "ln_1.bias"]),
                (p + "attn.w", sd[p + "attn.c_attn.weight"].T), (p + "attn.b", sd[p + "attn.c_attn.bias"]),
                (p + "proj.w", sd[p + "attn.c_proj.weight"].T), (p + "proj.b", sd[p + "attn.c_proj.bias"]),
                (p + "ln_2.g", sd[p + "ln_2.weight"]), (p + "ln_2.b", sd[p + "ln_2.bias"]),
                (p + "fc.w", sd[p + "mlp.c_fc.weight"].T), (p + "fc.b", sd[p + "mlp.c_fc.bias"]),
                (p + "mproj.w", sd[p + "mlp.c_proj.weight"].T), (p + "mproj.b", sd[p + "mlp.c_proj.bias"])]
    return out


def config(cfg):
    d, heads = cfg["n_embd"], cfg["n_head"]
    return {"layers": cfg["n_layer"], "heads": heads, "d_model": d, "eps": dyadic(cfg["layer_norm_epsilon"]),
            "attn_div": dyadic((d // heads) ** 0.5), "gelu_c": dyadic(math.sqrt(2.0 / math.pi)),
            "gelu_a": dyadic(0.044715)}


def export(sd, cfg, data, model_name):
    """One JSON document, `compactcheck-lm-v2`."""
    return {"format": FORMAT, "model": model_name, "config": config(cfg),
            "weights": [exact_tensor(n, t) for n, t in tensors(sd, cfg)], "data": data}


def export_bin(sd, cfg, data, model_name, out):
    """`out` (a JSON header, `compactcheck-lm-bin-v1`) and `out` with `.bin` (float32 values)."""
    out = Path(out)
    out.parent.mkdir(parents=True, exist_ok=True)
    binpath = out.with_suffix(".bin")
    weights, offset = [], 0
    with open(binpath, "wb") as fh:
        for name, t in tensors(sd, cfg):
            a = t.contiguous().double().cpu().numpy()
            f = a.astype(np.float32)
            if not np.array_equal(f.astype(np.float64), a) or not np.all(np.isfinite(f)):
                raise ValueError(f"{name}: not every weight is a finite float32")
            raw = f.astype("<f4").tobytes(order="C")
            fh.write(raw)
            weights.append({"name": name, "shape": list(t.shape), "offset": offset})
            offset += len(raw)
    out.write_text(json.dumps({"format": BIN_FORMAT, "model": model_name, "bin": binpath.name,
                               "config": config(cfg), "weights": weights, "data": data}))


def main():
    args = [a for a in sys.argv[1:] if a != "--bin"]
    src, out = Path(args[0]), Path(args[1])
    cfg = json.loads((src / "config.json").read_text())
    sd = torch.load(src / "model.pt")
    data = json.loads((src / "data.json").read_text())
    if "--bin" in sys.argv:
        export_bin(sd, cfg, data, src.name, out)
    else:
        out.write_text(json.dumps(export(sd, cfg, data, src.name)))


if __name__ == "__main__":
    main()
