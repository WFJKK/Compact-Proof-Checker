"""MechLib, the project's library of general theorems (docs/MECHLIB.md): its files import Mathlib and each other
alone and name nothing of a network, the list of its theorems is the one its sources give, and, where the
library is built, every declaration rests on the standard axioms."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
sys.path.insert(0, str(HERE))

import mechlib_index  # noqa: E402

STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def test_the_library_imports_mathlib_alone_and_names_no_network():
    assert mechlib_index.problems() == []
    names = [f.stem for f in mechlib_index.files()]
    root = (PROJECT / "MechLib.lean").read_text()
    assert all(f"import MechLib.{n}" in root for n in names), "MechLib.lean imports every file of the library"
    assert 'name = "MechLib"' in (PROJECT / "lakefile.toml").read_text()


def test_the_list_of_theorems_is_what_the_sources_give():
    assert mechlib_index.main(["--check"]) == 0
    text = (PROJECT / "docs" / "MECHLIB.md").read_text()
    for name in ("softmax_ge_of_gap", "le_add_of_summary", "sum_mul_sub_le_sum_abs_mul", "sum_mul_swap_sub",
                 "relu_le_chord", "sum_mul_le_of_mem_box", "sum_sq_mulVec_le_of_gram", "exists_corner_ge_of_convexOn",
                 "forall_of_forall_monotone", "abs_silu_sub_relu_le", "lt_of_margin_of_abs_sub_le"):
        assert f"`{name}`" in text, name


def test_every_declaration_rests_on_the_standard_axioms(tmp_path):
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    if not Path(lake).exists() or not (PROJECT / ".lake" / "build" / "lib" / "lean" / "MechLib.olean").is_file():
        pytest.skip("needs the library built: lake build MechLib")
    names = [name for f in mechlib_index.files() for _, name, _ in mechlib_index.declarations(f.read_text())]
    assert len(names) > 100 and len(set(names)) == len(names)
    probe = tmp_path / "Axioms.lean"
    probe.write_text("import MechLib\nopen MechLib\n" + "".join(f"#print axioms MechLib.{n}\n" for n in names))
    r = subprocess.run([lake, "env", "lean", str(probe)], cwd=PROJECT, capture_output=True, text=True, timeout=1200,
                       env={**os.environ, "PATH": f"{Path(lake).parent}:{os.environ.get('PATH', '')}"})
    assert r.returncode == 0, r.stdout[-2000:] + r.stderr[-2000:]
    # Lean wraps the list of a long name over several lines, so read the output as one text
    lists = re.findall(r"'MechLib\.[^']+' depends on axioms: \[([^\]]*)\]", r.stdout)
    for found in lists:
        used = {a.strip() for a in found.split(",")}
        assert used <= STANDARD, found
    seen = len(lists) + r.stdout.count("does not depend on any axioms")
    assert seen == len(names), (seen, len(names), r.stdout[-1000:])
