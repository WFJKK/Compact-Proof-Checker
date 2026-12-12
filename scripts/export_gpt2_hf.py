"""Write a Hugging Face GPT-2 model and a dataset for lmcheck, in the binary format.

    python3 scripts/export_gpt2_hf.py <model> <out.json> (--text <file> | --random-tokens) \
        [--seqs N] [--len T] [--seed S]

<model> is a name on the Hugging Face hub (`gpt2`, `gpt2-medium`, ...; this needs the internet and
`transformers`) or a folder written by `save_pretrained`. The dataset is N sequences of T tokens:
the start of the text, tokenized with the model's tokenizer and cut into pieces, or random tokens.
Writes <out.json> and <out.bin> (`compactcheck-lm-bin-v1`, `scripts/export_lm.py`) and
<out>.float64.json with PyTorch's float64 loss from the model's own logits, to compare with
lmcheck's bounds:

    .lake/build/bin/lmcheck --prec 256 --rows <out.json>

The model must compute what lmcheck's spec does: GPT-2's tanh GELU, scores divided by the square
root of the head size, no other scaling; anything else is refused.
"""

import argparse
import json
import sys
from pathlib import Path

import torch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import export_lm  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("model")
    ap.add_argument("out")
    src = ap.add_mutually_exclusive_group(required=True)
    src.add_argument("--text")
    src.add_argument("--random-tokens", action="store_true")
    ap.add_argument("--seqs", type=int, default=4)
    ap.add_argument("--len", type=int, default=32)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()

    from transformers import GPT2LMHeadModel

    model = GPT2LMHeadModel.from_pretrained(a.model, attn_implementation="eager").eval()
    c = model.config
    problems = [what for what, bad in [
        ("activation_function is not gelu_new", c.activation_function not in ("gelu_new", "gelu_pytorch_tanh")),
        ("scale_attn_weights is off", not c.scale_attn_weights),
        ("scale_attn_by_inverse_layer_idx is on", c.scale_attn_by_inverse_layer_idx),
        ("reorder_and_upcast_attn is on", c.reorder_and_upcast_attn),
        ("the sequences are longer than the context", a.len > c.n_positions)] if bad]
    if problems:
        raise SystemExit("not the model lmcheck checks: " + "; ".join(problems))
    if a.random_tokens:
        gen = torch.Generator().manual_seed(a.seed)
        data = torch.randint(0, c.vocab_size, (a.seqs, a.len), generator=gen).tolist()
    else:
        from transformers import AutoTokenizer

        ids = AutoTokenizer.from_pretrained(a.model)(Path(a.text).read_text())["input_ids"]
        if len(ids) < a.seqs * a.len:
            raise SystemExit(f"the text has {len(ids)} tokens, fewer than {a.seqs * a.len}")
        data = [ids[i * a.len:(i + 1) * a.len] for i in range(a.seqs)]
    cfg = {"n_layer": c.n_layer, "n_head": c.n_head, "n_embd": c.n_embd,
           "layer_norm_epsilon": c.layer_norm_epsilon}
    out = Path(a.out)
    export_lm.export_bin(model.state_dict(), cfg, data, Path(a.model).name, out)
    m64 = model.double()
    total = 0.0
    with torch.no_grad():
        for s in data:
            t = torch.tensor([s])
            logits = m64(t).logits[0, :-1]
            total += torch.nn.functional.cross_entropy(logits, t[0, 1:], reduction="sum").item()
    out.with_suffix(".float64.json").write_text(json.dumps(
        {"total": total, "tokens": sum(len(s) - 1 for s in data)}))
    print(json.dumps({"out": str(out), "float64_total": total, "sequences": len(data)}))


if __name__ == "__main__":
    main()
