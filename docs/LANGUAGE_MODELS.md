# Language models: certified bounds on the next-token loss

A first version, on the branch `lm-task`. The checker can now bound the loss of a GPT-2 model on a
dataset of token sequences, with a theorem behind the bound. It is brute force: one certified
forward pass per sequence. Compact proofs for language models would start from here.

## The claim

For a model (its settings `cfg` and exact weights `P`) and a dataset `data` (token sequences):

```lean
WellFormed cfg P data ∧ realTotalLoss cfg P data ≤ B
```

`realTotalLoss` is the sum, over every sequence and every position but the last, of
`-log softmax(logits)[next token]`, in nats, computed over the reals with the exact weights. The
mean loss per token is at most `B / tokens`. `WellFormed` says the weights and the data have
GPT-2's shapes (every token is in the vocabulary, every sequence fits the context, and so on).

What a reader has to trust:

1. `CompactCheck/LM/Model.lean`: GPT-2's forward pass and the loss, written once for any number
   type. It is short and follows Hugging Face's `GPT2LMHeadModel`: embeddings of the tokens and
   positions, pre-LayerNorm blocks with causal multi-head attention and an MLP with GPT-2's tanh
   GELU, a final LayerNorm, the unembedding tied to the token embeddings.
2. `CompactCheck/LM/Spec.lean`: that code over the reals (real `exp`, `log`, `√`, `tanh`), the
   claim, and `WellFormed`.
3. `scripts/export_lm.py` and `CompactCheck/LM/File.lean`: the file holds the model's weights
   exactly (each float is an integer times a power of two).
4. Lean's kernel, and its compiler for the run (as for `compactcheck`).

`scripts/test_lm.py` checks the model against PyTorch: with `transformers` installed, the
minimal GPT-2 of `scripts/lm_gpt2.py` gives the same logits as `GPT2LMHeadModel` (to 1e-9, with
random weights large enough that attention and GELU are far from linear), and the certified
bounds contain the float64 loss computed from `GPT2LMHeadModel`'s own logits.

## How the bound is computed

`lossBounds` (`CompactCheck/LM/Check.lean`) runs the same code over fixed-point intervals: a
value is known to lie in `[lo, hi] / 2^64`, with `lo` and `hi` integers (`CompactCheck/LM/IV.lean`).
Every operation rounds outwards:

- sums are exact; a product takes the smallest and largest corner products, a dot product adds
  them exactly and rounds once;
- `exp` uses the checker's existing enclosure (`Exp.lean`); `tanh x = 1 - 2 / (exp (2x) + 1)`;
- `1 / √x` uses an integer square root; a quotient uses its four corners;
- `log` takes its ends from a float and keeps them only if `exp` confirms them.

`lossBounds_sound` proves `lo ≤ realTotalLoss ≤ hi`. The proof has two parts: each interval
operation encloses the real one (`CompactCheck/LM/IVSound.lean`), and then the whole forward pass
does, because the interval run and the real one are the same code over two number types
(`CompactCheck/LM/Rel.lean`). Only Lean's three standard axioms are used.

## Use

    lake build lmcheck
    python3 scripts/lm_gpt2.py train <dir>              # a tiny model on a toy task
    python3 scripts/export_lm.py <dir> model.json       # any state dict with GPT-2's names
    .lake/build/bin/lmcheck model.json                  # bounds on the total and mean loss
    .lake/build/bin/lmcheck seq model.json              # per sequence
    python3 -m pytest scripts/test_lm.py

## Numbers

On this workspace (2 cores):

| Model | Data | Bounds on the total loss | float64 loss | Time |
| --- | --- | --- | --- | --- |
| tiny (2 layers, width 32, 2 heads, vocabulary 16), trained | 32 sequences, 480 tokens | 88.993752 to 88.993778 | 88.993765 | 16 s |
| one wide layer (width 384, 6 heads, vocabulary 256), random | 1 sequence, 7 tokens | 39.827203 to 39.827204 | 39.827204 | 11 s |

That is about 0.7 µs per multiply-add on the wide layer (1.3 µs on the tiny model, where `exp` and
LayerNorm weigh more), and about 200 bytes of memory per weight.

## What is still missing for GPT-2 itself

GPT-2 small has 124 million weights and costs about 124 million multiply-adds per token (85
million in the blocks, 39 million in the unembedding).

- **Speed.** At 0.7 µs per multiply-add a token takes about 90 s: a 64-token sequence about 1.5
  hours, a 1024-token one about a day. Brute force over a dataset is out of reach; a compact
  proof would evaluate far less. Faster arithmetic needs a kernel on machine integers (a 64 by 64
  to 128-bit product from 32-bit halves, which `bv_decide` can prove) or a trusted native kernel.
- **Memory.** Lists of exact rationals cost about 25 GB for GPT-2 small. Arrays of scaled
  integers would cost about 1 to 2 GB, with a proof that the array code computes what the list
  code does.
- **Loading.** Exact JSON for 124 million weights is a few GB; a binary file of float32 values,
  decoded exactly bit by bit, is the natural format.
- **The open lane.** A candidate's target would be the claim above, with the weights read from
  that file and the run compiled (as policy v15 allows), since the weights cannot be a Lean module
  at this size. The receipt's score would be the bound `B` (lower is better) and its length the
  operations counted as now.
