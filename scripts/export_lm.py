"""Write a GPT-2 model and a dataset as a `compactcheck-lm-v1` file for lmcheck (CompactCheck/LM).

    python3 scripts/export_lm.py <dir> <out.json>

<dir> holds `model.pt` (a state dict with Hugging Face's GPT-2 names, as `scripts/lm_gpt2.py` or
`GPT2LMHeadModel.state_dict()` give), `config.json` (`n_layer`, `n_head`, `n_embd`,
`layer_norm_epsilon`) and `data.json` (a list of token sequences).

Every weight is written exactly: a float is an integer times a power of two, and a tensor is
written as integers `ints` with one exponent `exp`. `Conv1D` weights, stored input by output, are
transposed so that each row is an output. `eps` is the float the model's code holds, and
`attn_div` is `d_head ** 0.5` as Python computes it, which Hugging Face's attention divides by.
This script is trusted: the claim is about the weights it writes. `scripts/test_lm.py` checks the
file against PyTorch's float64 loss.
"""

import json
import sys
from fractions import Fraction
from pathlib import Path

import torch

FORMAT = "compactcheck-lm-v1"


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


def export(sd, cfg, data, model_name):
    sd = {k.removeprefix("transformer."): v for k, v in sd.items()}
    d, heads = cfg["n_embd"], cfg["n_head"]
    w = [exact_tensor("wte", sd["wte.weight"]), exact_tensor("wpe", sd["wpe.weight"]),
         exact_tensor("ln_f.g", sd["ln_f.weight"]), exact_tensor("ln_f.b", sd["ln_f.bias"])]
    for i in range(cfg["n_layer"]):
        p = f"h.{i}."
        w += [exact_tensor(p + "ln_1.g", sd[p + "ln_1.weight"]), exact_tensor(p + "ln_1.b", sd[p + "ln_1.bias"]),
              exact_tensor(p + "attn.w", sd[p + "attn.c_attn.weight"].T),
              exact_tensor(p + "attn.b", sd[p + "attn.c_attn.bias"]),
              exact_tensor(p + "proj.w", sd[p + "attn.c_proj.weight"].T),
              exact_tensor(p + "proj.b", sd[p + "attn.c_proj.bias"]),
              exact_tensor(p + "ln_2.g", sd[p + "ln_2.weight"]), exact_tensor(p + "ln_2.b", sd[p + "ln_2.bias"]),
              exact_tensor(p + "fc.w", sd[p + "mlp.c_fc.weight"].T),
              exact_tensor(p + "fc.b", sd[p + "mlp.c_fc.bias"]),
              exact_tensor(p + "mproj.w", sd[p + "mlp.c_proj.weight"].T),
              exact_tensor(p + "mproj.b", sd[p + "mlp.c_proj.bias"])]
    return {"format": FORMAT, "model": model_name,
            "config": {"layers": cfg["n_layer"], "heads": heads, "d_model": d,
                       "eps": dyadic(cfg["layer_norm_epsilon"]), "attn_div": dyadic((d // heads) ** 0.5)},
            "weights": w, "data": data}


def main():
    src, out = Path(sys.argv[1]), Path(sys.argv[2])
    cfg = json.loads((src / "config.json").read_text())
    sd = torch.load(src / "model.pt")
    data = json.loads((src / "data.json").read_text())
    out.write_text(json.dumps(export(sd, cfg, data, src.name)))


if __name__ == "__main__":
    main()
