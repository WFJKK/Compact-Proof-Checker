"""docs/MECHLIB.md, the list of what MechLib holds, written from its files.

    python3 scripts/mechlib_index.py           writes docs/MECHLIB.md and MechLib/INDEX.md (the same list)
    python3 scripts/mechlib_index.py --check   fails when a file on disk is not what the sources give

For every file of MechLib: its title, and each declaration with its statement as the source has it (up to the
`:=`), in the order of the file. A file may import Mathlib and MechLib alone, and names nothing of a network:
`problems` says where one does not.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[1]
LIB = PROJECT / "MechLib"
OUT = PROJECT / "docs" / "MECHLIB.md"
INDEX = LIB / "INDEX.md"  # the same list inside the library's folder, where whoever reads the library finds it
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(theorem|def)\s+(\S+)")
IMPORT = re.compile(r"^import\s+(\S+)")
# words of the Lean project's own side: a library of general mathematics has none of them
FOREIGN = re.compile(r"\b(CompactCheck|Protected|Candidate|Interp|Checker|numCorrect|Weights)\b")
POINTERS = """Mathlib already has much that such proofs use, under its own names: the positive part `x⁺` for ReLU (`posPart`),
convex combinations (`Finset.centerMass`), Cauchy-Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`), Hölder
(`Real.inner_le_Lp_mul_Lq`), Jensen (`ConvexOn.map_sum_le`, for integrals `ConvexOn.map_integral_le`), the
rearrangement inequality (`MonovaryOn.sum_smul_comp_perm_le_sum_smul`), Gershgorin (`eigenvalue_mem_ball`), the
spectral theorem for symmetric matrices (`Matrix.IsHermitian`), operator norms of matrices, the discrete Fourier
transform on `ZMod N`. For probabilities: the normal law (`ProbabilityTheory.gaussianReal`), products of measures
(`MeasureTheory.Measure.pi`), the standard normal law on an inner product space and its invariance under rotations
(`ProbabilityTheory.stdGaussian`, `ProbabilityTheory.stdGaussian_map`), sums of independent normal variables
(`ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun`), Markov's and Chebyshev's inequalities
(`MeasureTheory.mul_meas_ge_le_integral_of_nonneg`, `ProbabilityTheory.meas_ge_le_variance_div_sq`), polar
coordinates (`integral_comp_polarCoord_symm`). This library adds what Mathlib lacks.
"""
# docs/MECHLIB.md, for whoever works on the Lean project
HEAD = """# MechLib: general theorems for proofs about small networks

A Lake library of this project beside `CompactCheck`. It imports Mathlib alone and names no network, task or
checker: every statement is about numbers, finite sums, functions, matrices and probability measures. A proof
may import it as it may import Mathlib (the acceptance service's policy v22), with `import MechLib.<File>` or
`import MechLib` for all of it. Its theorems rest on the standard axioms.

    lake build MechLib

It holds theorems, not counted operations: what a checker may compute with, and at what price, is the counted
language (`docs/COUNTED.md`), which this library does not touch.

""" + POINTERS + """
This list is written by `scripts/mechlib_index.py` from the sources, to `docs/MECHLIB.md` and, under a shorter
heading, to `MechLib/INDEX.md`.
"""
# MechLib/INDEX.md, for whoever reads the library: the list, and nothing about the project around it
HEAD_INDEX = """# MechLib: general theorems

Every statement is about numbers, finite sums, functions, matrices and probability measures. The files import
Mathlib alone. Import
one with `import MechLib.<File>`, or all of them with `import MechLib`; the names are in the namespace `MechLib`.
Every theorem here is proved, on the standard axioms.

""" + POINTERS


def files() -> list[Path]:
    return sorted(p for p in LIB.glob("*.lean"))


def title(text: str) -> str:
    m = re.search(r"^# (.+)$", text, re.M)
    return m.group(1).strip() if m else ""


def declarations(text: str) -> list[tuple[str, str, str]]:
    """(kind, name, statement up to `:=`) of every theorem and definition, in order."""
    lines = text.split("\n")
    out = []
    for i, line in enumerate(lines):
        m = DECL.match(line)
        if not m:
            continue
        stmt, j = line.strip(), i + 1
        while ":=" not in stmt and j < len(lines) and (lines[j].startswith((" ", "\t")) or not lines[j].strip()):
            stmt += " " + lines[j].strip()
            j += 1
        stmt = re.sub(r"\s+", " ", stmt.split(":=")[0]).strip()
        stmt = re.sub(r"^(@\[[^\]]*\]\s*)?(noncomputable\s+)?(theorem|def)\s+\S+\s*", "", stmt)
        out.append((m.group(1), m.group(2), stmt))
    return out


def problems() -> list[str]:
    bad = []
    for f in files() + [PROJECT / "MechLib.lean"]:
        text = f.read_text()
        for n, line in enumerate(text.split("\n"), 1):
            m = IMPORT.match(line)
            if m and not m.group(1).startswith(("Mathlib.", "MechLib.")):
                bad.append(f"{f.name}:{n}: imports {m.group(1)}: the library imports Mathlib and its own files alone")
            if FOREIGN.search(line):
                bad.append(f"{f.name}:{n}: names {FOREIGN.search(line).group(1)}: the library is about no network")
            if re.search(r"\bsorry\b|\baxiom\b", line):
                bad.append(f"{f.name}:{n}: sorry or axiom")
    return bad


def render(head: str = HEAD) -> str:
    parts, total = [head], 0
    body = []
    for f in files():
        text = f.read_text()
        decls = declarations(text)
        if not decls:
            continue
        total += len(decls)
        body.append(f"\n## `MechLib/{f.name}`: {title(text)}\n")
        for kind, name, stmt in decls:
            body.append(f"- `{name}`{' (definition)' if kind == 'def' else ''}: `{stmt}`")
    parts.append(f"\n{total} declarations in {sum(1 for f in files() if declarations(f.read_text()))} files.\n")
    return "\n".join(parts + body) + "\n"


def main(argv: list[str]) -> int:
    bad = problems()
    if bad:
        print("\n".join(bad))
        return 1
    texts = {OUT: render(HEAD), INDEX: render(HEAD_INDEX)}
    if "--check" in argv:
        stale = [f for f, text in texts.items() if not f.is_file() or f.read_text() != text]
        if stale:
            print(", ".join(str(f.relative_to(PROJECT)) for f in stale)
                  + " not what the sources give: python3 scripts/mechlib_index.py")
            return 1
        return 0
    for f, text in texts.items():
        f.write_text(text)
        print(f"wrote {f.relative_to(PROJECT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
