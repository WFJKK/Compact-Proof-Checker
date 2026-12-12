"""A minimal GPT-2 in PyTorch, with Hugging Face's parameter names and layouts, and a tiny one
trained on a toy task, for testing lmcheck (CompactCheck/LM).

The module tree is that of `GPT2LMHeadModel` (`transformer.wte`, `transformer.h.0.attn.c_attn`,
..., `transformer.ln_f`, the unembedding tied to `wte`), and the computation is the same in
evaluation mode: pre-LayerNorm blocks, causal attention with scores divided by sqrt(d_head),
GPT-2's tanh GELU. `scripts/test_lm.py` checks it against `transformers`' GPT-2 when that is
installed. A state dict of either loads into the other.

    python3 scripts/lm_gpt2.py train <dir> [--steps N] [--seed S]
        Train a tiny model on arithmetic progressions mod 16 (two layers, width 32, two heads) and
        write <dir>/model.pt, <dir>/config.json and <dir>/data.json (held-out sequences).

    python3 scripts/lm_gpt2.py loss <dir>
        The total next-token loss on the held-out sequences in float64, and per sequence.
"""

import argparse
import json
import math
import sys
from pathlib import Path

import torch
from torch import nn


class Conv1D(nn.Module):
    """Hugging Face's Conv1D: `x @ weight + bias` with the weight stored input by output."""

    def __init__(self, nf, nx):
        super().__init__()
        self.weight = nn.Parameter(torch.randn(nx, nf) * 0.02)
        self.bias = nn.Parameter(torch.zeros(nf))

    def forward(self, x):
        return x @ self.weight + self.bias


def gelu_new(x):
    return 0.5 * x * (1.0 + torch.tanh(math.sqrt(2.0 / math.pi) * (x + 0.044715 * torch.pow(x, 3.0))))


class Attention(nn.Module):
    def __init__(self, d, heads):
        super().__init__()
        self.heads = heads
        self.c_attn = Conv1D(3 * d, d)
        self.c_proj = Conv1D(d, d)

    def forward(self, x):
        b, t, d = x.shape
        dh = d // self.heads
        q, k, v = self.c_attn(x).split(d, dim=2)
        q, k, v = (z.view(b, t, self.heads, dh).transpose(1, 2) for z in (q, k, v))
        att = q @ k.transpose(-1, -2) / torch.full([], dh ** 0.5, dtype=x.dtype)
        mask = torch.tril(torch.ones(t, t, dtype=torch.bool))
        att = att.masked_fill(~mask, torch.finfo(x.dtype).min)
        o = torch.softmax(att, dim=-1) @ v
        return self.c_proj(o.transpose(1, 2).reshape(b, t, d))


class MLP(nn.Module):
    def __init__(self, d, dm):
        super().__init__()
        self.c_fc = Conv1D(dm, d)
        self.c_proj = Conv1D(d, dm)

    def forward(self, x):
        return self.c_proj(gelu_new(self.c_fc(x)))


class Block(nn.Module):
    def __init__(self, d, heads, dm, eps):
        super().__init__()
        self.ln_1 = nn.LayerNorm(d, eps=eps)
        self.attn = Attention(d, heads)
        self.ln_2 = nn.LayerNorm(d, eps=eps)
        self.mlp = MLP(d, dm)

    def forward(self, x):
        x = x + self.attn(self.ln_1(x))
        return x + self.mlp(self.ln_2(x))


class Transformer(nn.Module):
    def __init__(self, cfg):
        super().__init__()
        d = cfg["n_embd"]
        self.wte = nn.Embedding(cfg["vocab_size"], d)
        self.wpe = nn.Embedding(cfg["n_positions"], d)
        self.h = nn.ModuleList(
            Block(d, cfg["n_head"], cfg["n_inner"], cfg["layer_norm_epsilon"]) for _ in range(cfg["n_layer"]))
        self.ln_f = nn.LayerNorm(d, eps=cfg["layer_norm_epsilon"])
        nn.init.normal_(self.wte.weight, std=0.02)
        nn.init.normal_(self.wpe.weight, std=0.01)

    def forward(self, toks):
        x = self.wte(toks) + self.wpe(torch.arange(toks.shape[1]))
        for blk in self.h:
            x = blk(x)
        return self.ln_f(x)


class GPT2(nn.Module):
    """`GPT2LMHeadModel`'s tree: `transformer` and the tied `lm_head`."""

    def __init__(self, cfg):
        super().__init__()
        self.cfg = cfg
        self.transformer = Transformer(cfg)

    def forward(self, toks):
        return self.transformer(toks) @ self.transformer.wte.weight.T


def total_loss(model, data):
    """The sum of the next-token losses over the sequences, in the model's dtype."""
    total = torch.zeros((), dtype=model.transformer.wte.weight.dtype)
    per = []
    with torch.no_grad():
        for s in data:
            toks = torch.tensor([s])
            logits = model(toks)[0, :-1]
            loss = torch.nn.functional.cross_entropy(logits, toks[0, 1:], reduction="sum")
            per.append(loss.item())
            total = total + loss
    return total.item(), per


def progressions(n, length, vocab, gen):
    """Arithmetic progressions mod `vocab` with a random start and a random nonzero step."""
    x0 = torch.randint(0, vocab, (n, 1), generator=gen)
    k = torch.randint(1, vocab, (n, 1), generator=gen)
    return (x0 + k * torch.arange(length)) % vocab


TINY = {"vocab_size": 16, "n_positions": 16, "n_embd": 32, "n_layer": 2, "n_head": 2, "n_inner": 128,
        "layer_norm_epsilon": 1e-5}


def train(out, steps, seed):
    torch.manual_seed(seed)
    gen = torch.Generator().manual_seed(seed)
    cfg = dict(TINY)
    model = GPT2(cfg)
    opt = torch.optim.AdamW(model.parameters(), lr=3e-3, weight_decay=0.01)
    for step in range(steps):
        toks = progressions(64, cfg["n_positions"], cfg["vocab_size"], gen)
        logits = model(toks)[:, :-1]
        loss = torch.nn.functional.cross_entropy(logits.reshape(-1, cfg["vocab_size"]), toks[:, 1:].reshape(-1))
        opt.zero_grad()
        loss.backward()
        opt.step()
        if step % 500 == 0 or step == steps - 1:
            print(f"step {step}: loss {loss.item():.4f}", file=sys.stderr)
    model.eval()
    held = progressions(32, cfg["n_positions"], cfg["vocab_size"], torch.Generator().manual_seed(seed + 1))
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    torch.save(model.state_dict(), out / "model.pt")
    (out / "config.json").write_text(json.dumps(cfg, indent=1))
    (out / "data.json").write_text(json.dumps(held.tolist()))


def load(folder):
    folder = Path(folder)
    cfg = json.loads((folder / "config.json").read_text())
    model = GPT2(cfg)
    model.load_state_dict(torch.load(folder / "model.pt"))
    model.eval()
    return model, cfg, json.loads((folder / "data.json").read_text())


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    t = sub.add_parser("train")
    t.add_argument("dir")
    t.add_argument("--steps", type=int, default=3000)
    t.add_argument("--seed", type=int, default=0)
    lo = sub.add_parser("loss")
    lo.add_argument("dir")
    a = ap.parse_args()
    if a.cmd == "train":
        train(a.dir, a.steps, a.seed)
    else:
        model, _, data = load(a.dir)
        total, per = total_loss(model.double(), data)
        print(json.dumps({"total": total, "tokens": sum(len(s) - 1 for s in data), "per": per}))


if __name__ == "__main__":
    main()
