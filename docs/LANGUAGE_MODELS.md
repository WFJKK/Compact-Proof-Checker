# Language models: certified bounds on the next-token loss

On the branch `lm-task`. The checker can bound the loss of a GPT-2 model on a dataset of token
sequences, with a theorem behind the bound. Brute force is one certified forward pass per sequence.
A compact proof is a checker in the counted language for language models
(`CompactCheck/LM/Counted.lean`), whose length is its own bill, accepted and scored by the open
lane (below).

## The claim

For a model (its settings `cfg` and exact weights `P`) and a dataset `data` (token sequences):

```lean
WellFormed cfg P data ∧ realTotalLoss cfg P data ≤ B
```

`realTotalLoss` is the sum, over every sequence and every position but the last, of
`-log softmax(logits)[next token]`, in nats, computed over the reals with the exact weights. The
mean loss per token is at most `B / tokens`. `WellFormed` says the weights and the data have
GPT-2's shapes (every token in the vocabulary, every sequence within the context, and so on).

What a reader has to trust:

1. `CompactCheck/LM/Model.lean`: GPT-2's forward pass and the loss, written once for any number
   type and any representation of matrices. It follows Hugging Face's `GPT2LMHeadModel`:
   embeddings of the tokens and positions, pre-LayerNorm blocks with causal multi-head attention
   and an MLP with GPT-2's tanh GELU, a final LayerNorm, the unembedding tied to the token
   embeddings.
2. `CompactCheck/LM/Spec.lean`: that code over the reals (real `exp`, `log`, `√`, `tanh`, a matrix
   as the list of its rows), the claim, and `WellFormed`. The numbers in GPT-2's code are the
   floats it holds, as for networks: LayerNorm's `ε`, the attention divisor `√d_head`, and GELU's
   `math.sqrt(2/π)` and `0.044715`.
3. The reading: `scripts/export_lm.py` (or `scripts/export_gpt2_hf.py`) and
   `CompactCheck/LM/File.lean`. Every weight is exact: a float is an integer times a power of two.
4. Lean's kernel, and its compiler for the run (as for `compactcheck`).

`scripts/test_lm.py` checks the model against PyTorch and against `transformers`: the minimal
GPT-2 of `scripts/lm_gpt2.py` gives the same logits as `GPT2LMHeadModel` (to 1e-9, with random
weights large enough that attention and GELU are far from linear), and the certified bounds contain
the float64 loss computed from `GPT2LMHeadModel`'s own logits.

## How the bound is computed

The same code runs over fixed-point intervals: a value lies in `[lo, hi] / 2^F`, with `lo` and `hi`
integers (`CompactCheck/LM/IV.lean`). Every operation rounds outwards:

- sums are exact; a product takes the smallest and largest corner products, a dot product adds
  them exactly and rounds once;
- `exp` at precision `F` (`CompactCheck/LM/ExpP.lean`, the checker's `exp` with the precision a
  parameter, up to 4096 bits); `tanh x = 1 - 2 / (exp (2x) + 1)`;
- `1 / √x` uses an integer square root; a quotient uses its four corners;
- `log` takes its ends from a float and keeps them only if `exp` confirms them (to 2^-36, so a
  bound is never tighter than about 3e-11 per token).

Weights stay packed (`CompactCheck/LM/Packed.lean`): a matrix is its integers with one exponent,
about 8 bytes a weight, and its product with a vector walks each row once. The sequences of a
dataset run in parallel, or with `--rows` the rows of every product.

`lossBoundsPacked_sound` proves `lo ≤ realTotalLoss ≤ hi`. The proof has two parts: each interval
operation encloses the real one (`CompactCheck/LM/IVSound.lean`, at every precision), and then the
whole forward pass does, because the interval run and the real one are the same code over two
number types (`CompactCheck/LM/Rel.lean`); packed matrices enclose their rows
(`packed_respects`). Only Lean's three standard axioms are used.

## Precision and depth

Rounding errors grow with every layer: interval arithmetic adds up the absolute values of each
row's weights. On random 64-wide models with weights of trained size, one 8-token sequence:

| Layers | Width of the bound at F = 64 | at F = 192 |
| --- | --- | --- |
| 1 | 9e-10 | |
| 2 | 5e-4 | 2e-10 |
| 3 | 300 | 2e-10 |
| 4 | no bound | 2e-10 |
| 6 | | 2e-10 |

About a million-fold per layer, so a deep model needs many bits: try `--prec 256` and raise it if
the bound is wide. More bits cost little: the work is in allocating big integers, not in their
size.

## Use

    lake build lmcheck
    python3 scripts/lm_gpt2.py train <dir>                     # a tiny model on a toy task
    python3 scripts/export_lm.py <dir> model.json [--bin]      # a state dict with GPT-2's names
    python3 scripts/export_gpt2_hf.py gpt2 out/gpt2.json --text some.txt --seqs 4 --len 32
    .lake/build/bin/lmcheck [--prec F] [--rows] [--list] model.json
    .lake/build/bin/lmcheck seq [--prec F] model.json          # per sequence
    python3 -m pytest scripts/test_lm.py

`lmcheck` prints the bounds on the total and the mean loss, the number of parameters and brute
force's length (`bruteLengthC`: one unit per parameter read, and brute force's bill in the counted
language). `lmcheck --counted model.json` runs brute force in the counted language instead: the
same upper bound, with its bill, which must equal the bill the shapes alone give. `lmcheck --length model.json`
prints brute force's length from the shapes alone, without running it (for a model whose brute force takes hours).

## Numbers

On this workspace (2 cores, 7 GB):

| Model | Data | Precision | Certified total loss | float64 loss | Time |
| --- | --- | --- | --- | --- | --- |
| tiny (2 layers, width 32, vocabulary 16), trained | 32 sequences, 480 tokens | 64 | 88.993752 to 88.993778 | 88.993765 | 7 s |
| random, 4 layers, width 256 | 1 sequence, 7 tokens | 256 | width 2e-10 | inside | 24 s (18 s with `--rows`) |
| random, 1 layer, width 768, 12 heads | 1 sequence, 7 tokens | 256 | width 2e-10 | inside | 50 s |

About 0.9 µs per multiply-add on one core at 256 bits.

## GPT-2 small on a larger machine

GPT-2 small has 124 million weights and costs about 124 million multiply-adds a token (85 million
in the blocks, 39 million in the unembedding). Here the hub is out of reach, so this is for a
machine with the internet:

    python3 scripts/export_gpt2_hf.py gpt2 out/gpt2.json --text some.txt --seqs 4 --len 32
    .lake/build/bin/lmcheck --prec 256 --rows out/gpt2.json

Estimates: about 0.5 GB on disk, 2 to 3 GB of memory, and about 110 s a token on one core, so a
few minutes a token with `--rows` on 12 to 16 cores; 4 sequences of 32 tokens in roughly half an
hour to an hour. Untested here. The precision GPT-2's 12 layers need is not known yet: if the
bound is wide, raise `--prec` (512, 1024).

## The counted language

A checker is a function of an interpreter (`CompactCheck/LM/Counted.lean`), as a network's is:

    abbrev LMChecker := (I : LMInterp) → I.M I.N

Numbers, matrices and the monad are abstract, so the checker's own code never looks inside a
number. It computes on the weights only through the interpreter's operations, each charged, and
nothing it learns about the weights decides what it does next. Lists, indices, the settings, the
token sequences and the shapes are ordinary Lean and free.

The service's interpreter (`countInterp F P`) computes over intervals at precision `F` on the
packed weights and keeps the bill:

| Operation | Charge |
| --- | --- |
| `ofRat` (a number of the proof), `add`, `mul`, `neg`, `larger`, `hull` | 1 |
| `exp`, `log`, `rsqrt`, `div`, `tanh` | 3 |
| `dot`, `vsum`, `vmax`, `vadd`, `vmul`, `vshift`, `vscale` on `n` entries | `n` |
| `vexp` on `n` entries | `3n` |
| `mulVec W x` | `rows × cols` |
| the weights, rows of matrices, shapes, `zero`, `parMap` | free |

Reading the weights costs one per parameter, once (E). A proof's length is its bill plus E.

Brute force is `bruteC`: the forward pass written in this language, with its constants made once
and its loops over long vectors as vector operations. `bruteC_val` proves it computes exactly the
forward pass over intervals, so it is sound (`bruteC_sound`). Its length is measured the same way:
a checker never branches on a number, so its bill depends on the shapes only, and `shapeInterp`
computes it without the arithmetic (`bruteLengthC`). On the tiny model (32 sequences of 16 tokens)
brute force's bill is 15,961,444 and its length 15,987,940; the formula used before (cost-v4's
operation counts) gave 15,620,992.

The claim is `LMSoundC D cfg data`: at every precision and on every weights of the settings'
shapes, the upper end of the interval the checker computes is at least the real total loss.
`lmTarget_of_runC` turns a run on the actual weights into the claim about them.

## The open lane

    python3 scripts/accept_lm.py submit <candidate folder> <model.json> --repo <pipeline repo> --work <folder>

The candidate's folder holds its modules and `manifest.json`
(`{"task": "lm", "modules": [...], "checker": ..., "sound": ..., "prec": 64}`; `prec` is the
precision of the run, at most 4096, and `"rows": true` runs the rows of each product in parallel).
The service

1. writes the protected module `Protected.LM_<name>` with the model file's settings (`cfg`) and token
   sequences (`data`), and compiles it;
2. compiles the candidate's modules in the box;
3. `acceptcheck lmsound`: the kernel replays every constant of the candidate and accepts
   `LMSoundC D cfg data`; only the standard axioms pass;
4. `acceptcheck lmprobe`: the checker's run by compiled code over intervals on the weights from the model
   file, whose settings and sequences must be the protected module's and whose shapes must be the
   settings'; a module that replaces compiled code (`implemented_by`, `extern`, ...) is refused, as for
   networks. The candidate's code runs as machine code where its library builds (networks' policy v18),
   interpreted otherwise; the arithmetic on the weights is the runner's compiled code either way;
5. scores the proof (policy `lm-v1`), as networks are scored: the checker's description size must be within
   networks' budget (`acceptcheck size`; 24,576 units for any model of 4,097 parameters or more, far below
   the 635,646 bits even the tiny model's weights hold), and on two copies of the weights with their last
   bits changed (levels 20 and 16: every nonzero weight moved by about 2^-20 and 2^-16 of itself) the
   checker must still give a bound, at most a tenth above its bound on the model;
6. writes a receipt: the bound on the total loss and the mean per token, the model files' digests, the
   axioms, `run: compiled`, the length (bill, E, length, brute force's, the ratio) and the scoring.

`accept_lm.py compile <workspace> Candidate/<Name>.lean <model.json> ...` is what an agent's `lean_check`
needs: the module and the workspace modules it imports, compiled against the claim's protected module, with
Lean's messages; with `--checker`, a preview of the scoring (the description size against the budget, and one
run on the model with its bound, bill and length against brute force's), without the kernel check and the
last-bits runs, which `submit` does.

The agent pipeline (Compact-Proof-Agent-wip, its branch `lm-task`) runs agents on this lane: its sessions call
`compile` and `submit`, and its runs show `examples/open_lane/lm_brute` (brute force) as the worked example.

The size budget and the last-bits test keep out a checker that holds a copy of the weights: such a checker
could compute brute force on its copy for free and charge only a gate that checks the copy against the
weights. The copy does not fit in the budget, and the gate fails on the copies with changed last bits.

Brute force (`bruteC` with `bruteC_sound`) is accepted and scored on the tiny model in 23 s with the last-bits
runs (ratio 1; on the copies its bound moves by 3e-5 and 1.4e-4 out of 1,024.72). `scripts/test_accept_lm.py`
checks that; that a checker gated on one exact weight is accepted (it is sound) but not scored, since it gives
no bound on either copy; and that a proof with `sorry`, a soundness theorem about another checker and a
checker with replaced code are refused.
