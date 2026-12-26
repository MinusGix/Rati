"""Reproduce the two threshold certificates in docs/PARITY_PEAK.md.

Run python3 -B examples/parity_peak.py, or supply a trial such as
python3 -B examples/parity_peak.py 0.16 1/8 1/7. No packages are required.
Decimal arithmetic proposes a point. Only rational enclosures from the
full probability tables are used to check it.
"""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor

from noisy_parity_bounds import Interval, log
from parity_masks import table_costs
from parity_pinning import label


def propose():
    """Use the integer matrix in Sweep.correction with 48-digit arithmetic."""
    def atom(z):
        return -z * z.ln()

    def h(z):
        return atom(z) + atom(1 - z)

    def singleton(p, x, y):
        return (h(p*y) + (1-x)*h((1-p)*y)) / 2

    with localcontext() as ctx:
        ctx.prec = 48
        p, x, y = Decimal("0.16"), Decimal(1)/8, Decimal(1)/7
        for _ in range(16):
            s, t = x/2, (1-(1-p)*x)*y/2
            entropy = atom(s) + atom(t) + atom(1-s-t)
            gate = h(p)/2
            a, b = singleton(p, x, y), singleton(p, 0, x)
            joint = Decimal(2).ln() - 2*gate + a + b - entropy
            a, b, j = a-gate, b-gate, joint-gate
            p += (b + a + 8*j)/20
            x += (-16*b + a + 5*j)/20
            y += (-2*b - 18*a + 6*j)/20
        return p, x, y


@lru_cache(maxsize=256)
def logarithm(x):
    return log(x, terms=24)


@lru_cache(maxsize=4)
def four_costs(p, x, y):
    if not 0 < p < Q(1, 2) or not all(0 <= z <= Q(1, 2) for z in (x, y)):
        raise ValueError("Need 0 < p < 1/2 and 0 <= x,y <= 1/2")

    def law(mark):
        return (1-mark, mark) if mark else (Q(1),)

    gate = Q(1, 2) * ((-p) * logarithm(p) + (p-1) * logarithm(1-p))
    return gate, *table_costs(p, law(x), law(y), label, logarithm=logarithm)


def enclose(p, x, y, digits=20):
    """Round the four-cost interval outward, then apply the noise error bound."""
    values = four_costs(p, x, y)
    scale = 10**digits
    lo = Q(floor(scale * min(v.lo for v in values)), scale)
    hi = Q(ceil(scale * max(v.hi for v in values)), scale)
    width = hi - lo
    return Interval(lo, hi), Interval(p-width, p+width)


def verify(trial, digits, lower, upper):
    p, x, y = (Q(f"{z:.{digits}f}") for z in trial)
    peak, noise = enclose(p, x, y)
    if not lower <= peak.lo <= peak.hi <= upper:
        raise ArithmeticError("Four-cost interval outside the requested bounds")
    radius = upper - lower
    places = max(10, digits)
    print(f"p, x, y = {p:.{digits}f}, {x:.{digits}f}, {y:.{digits}f}")
    print(f"  Peak in [{lower:.{places}f}, {upper:.{places}f}] nats")
    print(f"  Noise in [{p-radius:.{places}f}, {p+radius:.{places}f}]")
    if not p-radius <= noise.lo <= noise.hi <= p+radius:
        raise ArithmeticError("Noise interval outside the requested bounds")
    return p, x, y


def contraction_factor(p, x, y):
    if Q(".157") <= p <= Q(".161") and Q(".125") <= x <= Q(".129") and Q(".142") <= y <= Q(".149"):
        return Q(1, 10)
    if Q(".153") <= p <= Q(".164") and Q(".121") <= x <= Q(".132") and Q(".142") <= y <= Q(".153"):
        return Q(1, 5)
    return None


def check():
    trial = propose()
    verify(trial, 9, Q(".2189670492"), Q(".2189670498"))
    lower, upper = Q(".21896704948339120325"), Q(".21896704948339120405")
    p, x, y = verify(trial, 20, lower, upper)
    if (p, x, y) != (Q(".15895568287411615723"), Q(".12673699299473831725"),
                     Q(".14718598574409702332")):
        raise ArithmeticError("Decimal proposal differs from the Lean calculation")
    # Apply Sweep.spread_bound to the very same four costs.
    e = Q(9, 10**19)
    if contraction_factor(p, x, y) != Q(1, 10) or (upper-lower) * 10 >= 9*e:
        raise ArithmeticError("The simultaneous error bound is inconclusive")
    print(f"  First mark in [{x-e:.20f}, {x+e:.20f}]")
    print(f"  Second mark in [{y-e:.20f}, {y+e:.20f}]")

    # Independent check of Sweep.outside_box, using the just proved upper mark.
    peak, _ = enclose(Q(".119"), Q(".287"), Q(".5"))
    if 2*(peak.hi-peak.lo) >= Q(".5") - (y+e):
        raise ArithmeticError("Could not confirm the second-mark counterexample")


def show(name, interval):
    # CLI arguments may have arbitrary denominators. Round endpoints outwards.
    scale = 10**20
    lo = max(Q(0), Q(floor(interval.lo * scale), scale))
    hi = min(Q(1, 2), Q(ceil(interval.hi * scale), scale))
    print(f"{name} in [{lo:.20f}, {hi:.20f}]")


def report(p, x, y):
    peak, noise = enclose(p, x, y)
    print(f"Peak in [{max(Q(0), peak.lo):.20f}, {peak.hi:.20f}] nats")
    show("Noise", noise)
    k = contraction_factor(p, x, y)
    if not k:
        return
    e = (peak.hi-peak.lo)/(1-k)
    show("First mark", Interval(x-e, x+e))
    show("Second mark", Interval(y-e, y+e))

    # Use interval arithmetic on the same full-table evaluation for the step.
    gate, a, b, j = four_costs(p, x, y)
    a, b, j = a-gate, b-gate, j-gate
    moves = (b + a + 8*j, (-16)*b + a + 5*j, (-2)*b - 18*a + 6*j)
    print("Enclosures after one simultaneous correction")
    for label, z, move in zip(("Noise", "First mark", "Second mark"), (p, x, y), moves, strict=True):
        show(label, Interval(z-k*e, z+k*e) + Q(1, 20)*move)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trial", nargs="*", type=Q, help="noise and two mark probabilities")
    args = parser.parse_args()
    if not args.trial:
        check()
    elif len(args.trial) == 3:
        try:
            report(*args.trial)
        except ValueError as error:
            parser.error(str(error))
    else:
        parser.error("Provide all three trial probabilities or none.")
