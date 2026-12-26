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
    """Use the worked example as a seed. Update noise, then each mark in turn."""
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
            joint = (Decimal(2).ln() - h(p) + singleton(p, x, y)
                     + singleton(p, 0, x) - entropy)
            p += (joint - h(p)/2) * 2/5
            x += (h(p)/2 - singleton(p, 0, x)) * 4/5
            y += h(p)/2 - singleton(p, x, y)
        return p, x, y


@lru_cache(maxsize=256)
def logarithm(x):
    return log(x, terms=24)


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


def check():
    trial = propose()
    verify(trial, 9, Q(".2189670492"), Q(".2189670498"))
    lower, upper = Q(".21896704948339120315"), Q(".21896704948339120415")
    p, x, y = verify(trial, 20, lower, upper)

    # For the singleton tests, use the less favorable noise at each corner.
    e = Q(1, 10**18)
    _, a, b, _ = four_costs(p+e, x-e, y-e)
    _, c, d, _ = four_costs(p-e, x+e, y+e)
    if not max(a.hi, b.hi) <= lower <= upper <= min(c.lo, d.lo):
        raise ArithmeticError("The two mark intervals are inconclusive")
    print(f"  First mark in [{x-e:.20f}, {x+e:.20f}]")
    print(f"  Second mark in [{y-e:.20f}, {y+e:.20f}]")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trial", nargs="*", type=Q, help="noise and two mark probabilities")
    args = parser.parse_args()
    if not args.trial:
        check()
    elif len(args.trial) == 3:
        try:
            peak, noise = enclose(*args.trial)
        except ValueError as error:
            parser.error(str(error))
        print(f"Peak in [{max(Q(0), peak.lo):.20f}, {peak.hi:.20f}] nats")
        # The input noise can be any fraction. Round its endpoints out too.
        scale = 10**20
        lo = max(Q(0), Q(floor(noise.lo * scale), scale))
        hi = min(Q(1, 2), Q(ceil(noise.hi * scale), scale))
        print(f"Noise in [{lo:.20f}, {hi:.20f}]")
    else:
        parser.error("Provide all three trial probabilities or none.")
