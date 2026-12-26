"""Propose the prices in ParityBinaryCases.lean with NumPy and SciPy.

Run with --output DIR to write a candidate file. By default compare the
result to the checked-in file. The linear program is only a search tool.
Lean checks the actual decimal proposals with rational logarithm bounds.
"""

import argparse
from functools import cache
from math import log
from pathlib import Path
from typing import NamedTuple

import numpy as np
from scipy.optimize import linprog

from flag_prices import ROOT, csv, h, number, phi

# The bounds in ParityBinaryPrices. Lean certifies these independently.
P, Q = .16010956, .16011
T, SAVE = .21992612, .03336882


class Line(NamedTuple):
    """Silence interval, entropy coefficients, grant, and multiplier limit."""

    lo: float = 0.
    hi: float = .5
    k: float = 1.
    add: float = 0.
    cash: float = 0.
    limit: float = 5.


PLAIN = Line()
SMALL = Line(hi=.06)
LARGE = Line(.12, .18)


@cache
def quote(lo, hi, first=PLAIN, second=PLAIN, mode="free", da=1, db=1, crowded=False,
          *, band=None):
    """Find one offer over an interval of half the minority atom mass.

    Each side has one or two marked lines (da, db). The first ten variables
    give five prices per side. The rest are the mass multiplier, two bounds
    on the intersection, and the margin to maximize. The last coordinate
    represents a constant in an affine expression.
    """
    p_lo, p_hi = band[:2] if band else (P, Q)
    off_max, on_max = 2 * p_hi, 2 - 2 * p_lo
    basis = np.eye(15)
    a, b = basis[:5], basis[5:10]
    mu, u, v, margin, one = basis[10:]
    x, y = (lo + hi) * da / 2, (lo + hi) * db / 2
    silence = round(max(.69, 1 - x - y + on_max * x * y), 7)
    slope = (1 + log(silence)) * one - mu
    tests = [a[1] + b[1] - slope - log(on_max) * one]

    def fee(rate, z):
        return rate * h(z) + one * phi(1 - z)

    for own, other, count, line in [(a, b, db, first), (b, a, da, second)]:
        rate, base, off, on, lower = own
        # An unmarked line can intersect the opposite marks only up to
        # this endpoint. Two opposite marks have the same mass on each bit.
        half = fee(rate, .5) - .5 * base
        tests.append(half)
        for g, credit in [(off_max, other[2]), (on_max, other[3])]:
            endpoint = hi * count * (1. if count == 2 else g)
            toll = slope + log(g) * one + credit
            tests.append(fee(rate, endpoint) - endpoint * toll)
            tests.append(half - endpoint * (toll - base))

        # Each marked line needs both ends and the change of slope at p_hi.
        for w in {line.lo, line.hi, max(line.lo, min(line.hi, p_hi))}:
            floor = phi(w) * one + rate * (line.k * h(w) + line.add) + line.cash * one
            for p in (p_lo, p_hi):
                for miss in (0., min(w, p_hi)):
                    tests.append(floor + (p - miss) * off + (1 - p - w + miss) * on - lower)

    for g, row, bound in [(off_max, 2, u), (on_max, 3, v)]:
        tests.append(bound - g * (slope + log(g) * one + a[row] + b[row]))
    overlap = {
        "free": [u, v], "even": [(u + v) / 2], "on": [v], "off": [u], "thin": [.7 * v],
    }[mode]

    # The lower bound is concave quadratic in the half mass. In the
    # crowded case use a lower mass bound with a negative multiplier.
    for point in (lo, hi):
        if band is None:
            base = SAVE * one + (1 + log(silence) - silence) * one
            base -= (.155 if crowded else .31) * mu + (a[0] + b[0]) * T
            base += point * (da * a[4] + db * b[4]) - margin
            for bound in overlap:
                tests.append(base - point**2 * da * db * bound)
        else:
            # Cost and saving are evaluated at the same noise endpoint.
            # Keep the constant-budget calculation above in its original
            # order to reproduce its rounded LP solutions.
            limits = band[2:]
            base = (1 + log(silence) - silence) * one - (.155 if crowded else .31) * mu
            base += point * (da * a[4] + db * b[4]) - margin
            for bound in overlap:
                for i in range(2):
                    net = base + limits[2+i]*one - (a[0]+b[0])*limits[i]
                    tests.append(net - point**2 * da * db * bound)

    mat = np.array(tests)
    free = (None, None)
    bounds = [(0., first.limit)] + [free] * 4 + [(0., second.limit)] + [free] * 4
    bounds += [(-6., 0.) if crowded else (0., 5.), (0., None), (0., None), free]
    sol = linprog(
        -margin[:-1], -mat[:, :-1], mat[:, -1] - 6e-8, bounds=bounds,
        options={"primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9},
    )
    if not sol.success or -sol.fun < 2e-7:
        return None
    return [silence, round(float(sol.x[10]), 9), *[round(float(d), 9) for d in sol.x[:10]]]


def parts(lo, hi, *opts, depth=0, band=None):
    offer = quote(lo, hi, *opts, band=band)
    if offer:
        return [(lo, hi, offer)]
    if depth >= 12:
        raise ValueError(f"No offer found for [{lo}, {hi}] with {opts}")
    mid = round((lo + hi) / 2, 9)
    return (parts(lo, mid, *opts, depth=depth + 1, band=band)
            + parts(mid, hi, *opts, depth=depth + 1, band=band))


def bill(p, limit):
    return Line(0, .06, 0., round(h(p) - .0000005, 6), 0., limit)


CASES = [
    ("asymmetric", 0, .11, PLAIN, PLAIN, "even", 1, 2),
    ("balanced", 0, .11, PLAIN, PLAIN, "even", 2, 2),
    ("tiny", 0, .05),
    ("farOpposite", .08, .11, PLAIN, PLAIN, "off"),
    ("gap", .05, .08, Line(.06)),
    ("uneven", .08, .11, Line(hi=.12), Line(.06)),
    ("manyHoles", .08, .11, Line(.18)),
    ("fewHoles", .08, .11, SMALL, SMALL),
    ("nearMass", .05, .08, SMALL, SMALL, "free", 1, 1, True),
    ("opposite", .05, .08, SMALL, bill(.016, .225), "off"),
    ("before", .05, .06, SMALL, bill(.083, .19), "on"),
    ("after", .07, .08, SMALL, bill(.1175, .253), "on"),
    ("farMass", .08, .11, LARGE, LARGE, "free", 1, 1, True),
    ("extra", .08, .11, LARGE, Line(.12, .18, 1., .08)),
    ("sparse", .08, .11, LARGE, LARGE, "thin"),
    ("charge", .08, .11, LARGE, Line(.12, .18, 1., 0., .04)),
]


def render_tree(data, indent=2):
    prefix = " " * indent
    if len(data) == 1:
        _, _, values = data[0]
        def row(v):
            return "⟨" + csv(v) + "⟩"

        return (f"{prefix}(.cell ⟨{csv(values[:2])},\n"
                f"{prefix}    {row(values[2:7])},\n"
                f"{prefix}    {row(values[7:])}⟩)")
    mid = len(data) // 2
    x = number(data[mid][0])
    both = "\n".join(render_tree(side, indent + 2) for side in (data[:mid], data[mid:]))
    return f"{prefix}(.cut {x}\n{both})"


def block(name, lo, hi, first=PLAIN, second=PLAIN, mode="free", da=1, db=1, crowded=False):
    kind = {"on": "same", "off": "different"}.get(mode, mode)
    v = f"{da == 2},{db == 2},.{kind},{crowded}".lower()
    data = parts(lo, hi, first, second, mode, da, db, crowded)
    return f"""def {name}Case : Pattern :=
  ⟨⟨{csv(first)}⟩,⟨{csv(second)}⟩,{v}⟩

-- {len(data)} intervals
private def {name}Proof : Bound.Tree :=
{render_tree(data)}

set_option maxHeartbeats 4000000 in
-- Each leaf evaluates rational upper and lower logarithm bounds.
set_option maxRecDepth 4096 in
theorem {name} : Excludes {name}Case {number(lo)} {number(hi)} :=
  Bound.Tree.excludes {name}Proof (by decide +kernel)"""


def render():
    return """/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryCheck

/-!
# Excluding patterns of marked lines

Generated by tools/parity_shapes.py. Each interval carries one set of
prices for all private biases in its range. The variable x is half
the smaller mask probability.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary.Cases

""" + "\n\n".join(block(*args) for args in CASES) + """

end Rati.Condensation.NoisyParity.Masks.Binary.Cases
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    name = "ParityBinaryCases.lean"
    result = render()
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
        (args.output / name).write_text(result)
    elif (ROOT / "Rati" / "Condensation" / name).read_text() != result:
        raise SystemExit(f"{name} differs from generated text")
    print(name, result.count(".cell "), "intervals")
