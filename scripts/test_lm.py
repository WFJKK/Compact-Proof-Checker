"""Tests of lmcheck (CompactCheck/LM): certified bounds on the loss of a GPT-2 model.

    python3 -m pytest scripts/test_lm.py

Needs `lake build lmcheck`. Trains a tiny model for a few hundred steps on the CPU, exports it, and
checks that lmcheck's bounds contain PyTorch's float64 loss, in total and sequence by sequence,
that they are tight, that a changed weight moves them with the model, and that a file with the
wrong shapes gets no bound; that the packed and the list evaluations, the binary and the JSON
formats, and parallel rows give the same bounds; and that a deeper model needs and gets more
precision; that brute force in the counted language (`--counted`) gives the same upper bound,
with a bill equal to the one the shapes alone give. Where `transformers` is installed, also that `scripts/lm_gpt2.py`
computes what `GPT2LMHeadModel` computes, and that lmcheck's bounds contain the loss of a
`GPT2LMHeadModel` with random weights.
"""

import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import pytest
import torch

ROOT = Path(__file__).resolve().parent.parent
LMCHECK = ROOT / ".lake" / "build" / "bin" / "lmcheck"
sys.path.insert(0, str(ROOT / "scripts"))

import export_lm  # noqa: E402
import lm_gpt2  # noqa: E402

TOL = Fraction(1, 10 ** 9)  # PyTorch's float64 loss is within this of the real one


def run(*args):
    return subprocess.run([str(LMCHECK), *map(str, args)], capture_output=True, text=True, timeout=1200)


def frac(s):
    n, d = s.split("/")
    return Fraction(int(n), int(d))


def bounds(path, *opts):
    p = run(*opts, path)
    out = json.loads(p.stdout.splitlines()[-1])
    assert out["status"] == "bounded", p.stdout + p.stderr
    return frac(out["lower"]), frac(out["upper"]), out


@pytest.fixture(scope="module")
def tiny(tmp_path_factory):
    folder = tmp_path_factory.mktemp("lm") / "tiny"
    lm_gpt2.train(folder, 300, 0)
    model, cfg, data = lm_gpt2.load(folder)
    data = data[:4]
    path = folder.parent / "tiny.json"
    path.write_text(json.dumps(export_lm.export(torch.load(folder / "model.pt"), cfg, data, "tiny")))
    return model, cfg, data, path


def test_bounds_contain_the_float64_loss(tiny):
    model, _, data, path = tiny
    total, per = lm_gpt2.total_loss(model.double(), data)
    lo, hi, out = bounds(path)
    assert lo - TOL <= Fraction(total) <= hi + TOL
    assert hi - lo < Fraction(1, 10 ** 6)
    assert out["tokens"] == sum(len(s) - 1 for s in data)
    lines = run("seq", path).stdout.splitlines()
    assert len(lines) == len(data)
    for line, ref in zip(lines, per):
        o = json.loads(line)
        assert frac(o["lower"]) - TOL <= Fraction(ref) <= frac(o["upper"]) + TOL


def test_a_changed_weight_moves_the_bounds_with_the_model(tiny, tmp_path):
    model, cfg, data, path = tiny
    sd = {k: v.clone() for k, v in model.state_dict().items()}
    sd["transformer.h.0.mlp.c_fc.weight"][3, 7] += 0.5
    changed = lm_gpt2.GPT2(cfg)
    changed.load_state_dict(sd)
    changed.eval()
    total, _ = lm_gpt2.total_loss(changed.double(), data)
    p2 = tmp_path / "changed.json"
    p2.write_text(json.dumps(export_lm.export(sd, cfg, data, "changed")))
    lo, hi, _ = bounds(p2)
    lo0, hi0, _ = bounds(path)
    assert lo - TOL <= Fraction(total) <= hi + TOL
    assert (lo, hi) != (lo0, hi0)


def test_wrong_shapes_get_no_bound(tiny, tmp_path):
    _, _, _, path = tiny
    doc = json.loads(path.read_text())
    doc["data"] = [[0, 1, 99]]  # a token outside the vocabulary
    bad = tmp_path / "bad.json"
    bad.write_text(json.dumps(doc))
    p = run(bad)
    assert json.loads(p.stdout.splitlines()[-1])["status"] == "no bound"
    doc = json.loads(path.read_text())
    doc["weights"] = [w for w in doc["weights"] if w["name"] != "h.1.fc.b"]
    bad.write_text(json.dumps(doc))
    assert run(bad).returncode != 0


def test_matches_transformers(tmp_path):
    transformers = pytest.importorskip("transformers")
    cfg = dict(lm_gpt2.TINY)
    hcfg = transformers.GPT2Config(
        vocab_size=cfg["vocab_size"], n_positions=cfg["n_positions"], n_embd=cfg["n_embd"],
        n_layer=cfg["n_layer"], n_head=cfg["n_head"], n_inner=cfg["n_inner"],
        layer_norm_epsilon=cfg["layer_norm_epsilon"], activation_function="gelu_new", resid_pdrop=0.0,
        embd_pdrop=0.0, attn_pdrop=0.0, bos_token_id=0, eos_token_id=0, attn_implementation="eager")
    torch.manual_seed(1)
    hf = transformers.GPT2LMHeadModel(hcfg)
    with torch.no_grad():
        for p in hf.parameters():
            p.normal_(0.0, 0.3)  # weights large enough that attention and GELU are far from linear
    hf = hf.double().eval()
    mine = lm_gpt2.GPT2(cfg).double().eval()
    missing, unexpected = mine.load_state_dict(hf.state_dict(), strict=False)
    assert missing == [] and all(k.startswith("lm_head") or k.endswith("attn.bias") for k in unexpected)
    data = torch.randint(0, cfg["vocab_size"], (3, cfg["n_positions"]), generator=torch.Generator().manual_seed(2))
    with torch.no_grad():
        logits = hf(data).logits
        assert torch.allclose(logits, mine(data), rtol=0, atol=1e-9)
    # in float64 from the Hugging Face model's logits (its own `loss` is computed in float32)
    total = torch.nn.functional.cross_entropy(
        logits[:, :-1].reshape(-1, cfg["vocab_size"]), data[:, 1:].reshape(-1), reduction="sum").item()
    path = tmp_path / "hf.json"
    ex = export_lm.export({k: v.double() for k, v in hf.state_dict().items()}, cfg, data.tolist(), "hf")
    path.write_text(json.dumps(ex))
    lo, hi, _ = bounds(path)
    assert lo - TOL <= Fraction(total) <= hi + TOL


def test_packed_list_binary_and_rows_agree(tiny, tmp_path):
    model, cfg, data, path = tiny
    lo, hi, _ = bounds(path)
    assert bounds(path, "--list")[:2] == (lo, hi)
    assert bounds(path, "--rows")[:2] == (lo, hi)
    folder = tmp_path / "m"
    folder.mkdir()
    binpath = folder / "tiny.json"
    export_lm.export_bin(model.state_dict(), cfg, data, "tiny", binpath)
    assert json.loads(binpath.read_text())["format"] == "compactcheck-lm-bin-v1"
    assert bounds(binpath)[:2] == (lo, hi)


def test_depth_needs_precision(tmp_path):
    cfg = {"vocab_size": 64, "n_positions": 8, "n_embd": 64, "n_layer": 4, "n_head": 4, "n_inner": 256,
           "layer_norm_epsilon": 1e-5}
    torch.manual_seed(0)
    m = lm_gpt2.GPT2(cfg)
    with torch.no_grad():
        for name, p in m.named_parameters():
            p.normal_(1.0, 0.3) if ("ln" in name and name.endswith("weight")) else p.normal_(0.0, 0.15)
    m.eval()
    data = torch.randint(0, 64, (1, 8), generator=torch.Generator().manual_seed(5)).tolist()
    total, _ = lm_gpt2.total_loss(m.double(), data)
    path = tmp_path / "deep.json"
    path.write_text(json.dumps(export_lm.export(m.float().state_dict(), cfg, data, "deep")))
    out = json.loads(run("--prec", 64, path).stdout.splitlines()[-1])
    wide = out["status"] != "bounded" or frac(out["upper"]) - frac(out["lower"]) > Fraction(1, 1000)
    assert wide
    lo, hi, _ = bounds(path, "--prec", 192)
    assert lo - TOL <= Fraction(total) <= hi + TOL
    assert hi - lo < Fraction(1, 10 ** 8)


def test_export_of_a_saved_transformers_model(tmp_path):
    transformers = pytest.importorskip("transformers")
    hcfg = transformers.GPT2Config(vocab_size=512, n_positions=32, n_embd=128, n_layer=3, n_head=2,
                                   n_inner=512, layer_norm_epsilon=1e-5, activation_function="gelu_new",
                                   bos_token_id=0, eos_token_id=0)
    torch.manual_seed(3)
    m = transformers.GPT2LMHeadModel(hcfg)
    with torch.no_grad():
        for n, p in m.named_parameters():
            p.normal_(1.0, 0.3) if ("ln" in n and n.endswith("weight")) else p.normal_(0.0, 0.1)
    m.save_pretrained(tmp_path / "saved")
    out = tmp_path / "x" / "m.json"
    subprocess.run([sys.executable, str(ROOT / "scripts" / "export_gpt2_hf.py"), str(tmp_path / "saved"), str(out),
                    "--random-tokens", "--seqs", "2", "--len", "12"], check=True, capture_output=True, timeout=600)
    total = json.loads(out.with_suffix(".float64.json").read_text())["total"]
    lo, hi, o = bounds(out, "--prec", 192)
    assert o["params"] == sum(p.numel() for n, p in m.named_parameters() if not n.startswith("lm_head"))
    assert lo - TOL <= Fraction(total) <= hi + TOL
    assert hi - lo < Fraction(1, 10 ** 8)


def test_counted_brute_force_gives_the_same_bound_and_the_shapes_bill(tiny):
    _, _, _, path = tiny
    _, hi, out = bounds(path)
    for opts in ([], ["--rows"]):
        p = run("--counted", *opts, path)
        assert p.returncode == 0, p.stdout + p.stderr  # nonzero if the bill is not the shapes' bill
        c = json.loads(p.stdout.splitlines()[-1])
        assert c["status"] == "bounded" and frac(c["upper"]) == hi
        assert c["bill"] == c["shape_bill"] > 0
        assert c["brute_length"] == c["params"] + c["bill"] == out["brute_length"]
