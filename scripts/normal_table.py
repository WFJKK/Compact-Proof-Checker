#!/usr/bin/env python3
"""Bounds of the standard normal's quantiles, in exact fractions.

For K bins of equal probability the quantile q_j has Phi(q_j) = j / K, 0 < j < K. This script finds, for each j,
float32 numbers lo_j <= q_j <= hi_j that pass a test in exact rational arithmetic, the same test the Lean
library runs (CompactCheck/NormalTable.lean, `entryOk`; proved right in Normal.lean, `tableOk_sound`). A network
on real inputs carries the table as the weights `bin_lo` and `bin_hi`. The script is not trusted: a table it
writes counts only once Lean's test has passed on it.

    G(t) = integral of exp(-s^2 / 2) from 0 to t,  Phi(t) = 1/2 + G(t) / sqrt(2 pi)
    L_m(t) <= G(t) <= U_m(t) for t >= 0, the partial sums of
        sum_k (-1)^k t^(2k+1) / (2^k k! (2k+1))
    with 2m terms (L) and 2m + 1 terms (U).

With p = j / K - 1/2 >= 0:
    upper:  0 <= hi, 0 <= L(hi), 2 * PI_UP * p^2 <= L(hi)^2     gives  p <= G(hi) / sqrt(2 pi)
    lower:  lo <= 0, or U(lo)^2 <= 2 * PI_LOW * p^2              gives  G(lo) / sqrt(2 pi) <= p
For p < 0 the same test on (-hi, -lo, -p).

    python3 scripts/normal_table.py 1024 out.json
"""
import json
import sys
from fractions import Fraction as F

import numpy as np
from scipy.special import ndtri

PI_LOW = F(314159265358979323846, 10**20)
PI_UP = F(314159265358979323847, 10**20)
TERMS = 20  # m: L has 2m terms, U has 2m + 1


def series(t: F, n: int) -> F:
    """sum over k < n of (-1)^k t^(2k+1) / (2^k k! (2k+1))."""
    total, term = F(0), t  # term = (-1)^k t^(2k+1) / (2^k k!)
    for k in range(n):
        total += term / (2 * k + 1)
        term = -term * t * t / (2 * (k + 1))
    return total


def upper_ok(t: F, p: F, m: int = TERMS) -> bool:
    low = series(t, 2 * m)
    return t >= 0 and low >= 0 and 2 * PI_UP * p * p <= low * low


def lower_ok(t: F, p: F, m: int = TERMS) -> bool:
    if t <= 0:
        return True
    up = series(t, 2 * m + 1)
    return up * up <= 2 * PI_LOW * p * p


def entry_ok(lo: F, hi: F, p: F, m: int = TERMS) -> bool:
    if lo > hi:
        return False
    if p >= 0:
        return lower_ok(lo, p, m) and upper_ok(hi, p, m)
    return lower_ok(-hi, -p, m) and upper_ok(-lo, -p, m)


def f32(x) -> F:
    return F(float(np.float32(x)))


def table(K: int):
    """lo, hi: lists of K - 1 fractions (for j = 1, ..., K - 1), each a float32, lo_j <= q_j <= hi_j proved by
    the test, and symmetric: lo_j = -hi_{K-j}."""
    lo, hi = [None] * (K + 1), [None] * (K + 1)
    for j in range(1, K):
        p = F(j, K) - F(1, 2)
        if p < 0:
            continue
        if p == 0:
            lo[j] = hi[j] = F(0)
            continue
        q = np.float32(ndtri(j / K))
        a = q  # walk down to the largest float32 that passes the lower test
        while not lower_ok(f32(a), p):
            a = np.nextafter(a, np.float32(-np.inf), dtype=np.float32)
        while lower_ok(f32(np.nextafter(a, np.float32(np.inf), dtype=np.float32)), p):
            a = np.nextafter(a, np.float32(np.inf), dtype=np.float32)
        b = q  # and up to the smallest that passes the upper test
        while not upper_ok(f32(b), p):
            b = np.nextafter(b, np.float32(np.inf), dtype=np.float32)
        while upper_ok(f32(np.nextafter(b, np.float32(-np.inf), dtype=np.float32)), p):
            b = np.nextafter(b, np.float32(-np.inf), dtype=np.float32)
        lo[j], hi[j] = f32(a), f32(b)
    for j in range(1, K):
        if lo[j] is None:
            lo[j], hi[j] = -hi[K - j], -lo[K - j]
    return lo[1:K], hi[1:K]


def main():
    K = int(sys.argv[1])
    lo, hi = table(K)
    assert all(entry_ok(lo[j - 1], hi[j - 1], F(j, K) - F(1, 2)) for j in range(1, K))
    assert all(hi[j] < lo[j + 1] for j in range(K - 2)), "enclosures of neighbouring quantiles overlap"
    out = {"K": K, "terms": TERMS, "lo": [float(x) for x in lo], "hi": [float(x) for x in hi],
           "lo_frac": [[x.numerator, x.denominator] for x in lo], "hi_frac": [[x.numerator, x.denominator] for x in hi]}
    assert all(F(a) == b for a, b in zip(out["lo"], lo)) and all(F(a) == b for a, b in zip(out["hi"], hi))
    if len(sys.argv) > 2:
        with open(sys.argv[2], "w") as f:
            json.dump(out, f)
    widths = [float(h - l) for l, h in zip(lo, hi)]
    bins = [float(lo[j + 1] - hi[j]) for j in range(K - 2)]
    print(f"K={K}: {K - 1} quantiles; widest enclosure {max(widths):.3g}; narrowest bin {min(bins):.6g}; "
          f"largest enclosure / narrowest neighbouring bin {max(w / min(bins) for w in widths):.3g}")


if __name__ == "__main__":
    main()
