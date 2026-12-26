"""Reproduce the symmetric pin and forecasts in docs/PARITY_BINARY.md.

Run python3 -B examples/parity_symmetric.py. Bisection proposes a bracket.
Rational checks of both endpoints use the actual 16-cell law.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import log

from noisy_parity_bounds import h
from parity_masks import table_costs
from parity_pinning import binary, bisect, rounded


def pin(p):
    def below(q):
        a = (1-p)*q*q/2
        b = q/2-a
        entropy = -sum(w*log(w) for w in (a, b, b, 1-2*b-a) if w)
        return entropy - (binary(p*q)+binary((1-p)*q))/2 <= log(2)-binary(p)

    return bisect(0.5, below)


def message(mode, x, y):
    a = x == (1, 1)
    hit = {"priority": False, "both": y == (1, 1), "split": y == (0, 1)}
    return a, hit[mode] if a else y == (1, 1)


def errors(p, q, mode):
    """Minimize each loss separately and the total with a common prediction."""
    counts = defaultdict(lambda: [[Q(0), Q(0)] for _ in range(2)])
    for i, j, u, v in product(range(2), repeat=4):
        w = (1-p if i == j else p)*(q if u else 1-q)*(q if v else 1-q)/2
        x, y = counts[message(mode, (i, u), (j, v))]
        x[i] += w
        y[j] += w
    left = sum(min(x) for x, y in counts.values())
    right = sum(min(y) for x, y in counts.values())
    common = sum(min(a+c, b+d) for (a, b), (c, d) in counts.values())
    return left, right, common


def endpoint(p, q, lower):
    law = 1-q, q
    s = Q(1, 2)*(h(p*q)+h((1-p)*q))
    e = (1-2*(1-p)*q+(1-p)*q*q)/2
    t = p*q*q/2
    for mode in ("both", "priority", "split"):
        a, b, j = table_costs(p, law, law, lambda x, y: message(mode, x, y))
        if not (max(a.hi, b.hi) < j.lo if lower else j.hi < b.lo):
            raise ArithmeticError("Failed to bracket the joint cost")
        if not (b-s).lo <= 0 <= (b-s).hi:
            raise ArithmeticError("Unexpected second singleton")
        if not ((a-s).lo <= 0 <= (a-s).hi if mode == "both" else a.hi < s.lo):
            raise ArithmeticError("Unexpected first singleton")
        if errors(p, q, mode) != (e, e-t if mode == "split" else e, 2*e):
            raise ArithmeticError("Unexpected prediction loss")
    return s, e, e-t


def check():
    print("p      mark            cost (nats)     usual error     split error")
    for text in ("0.161", "0.20", "0.30", "0.40", "0.49"):
        p = Q(text)
        q, radius = Q(pin(float(p))), Q(1, 10**15)
        lo, hi = q-radius, q+radius
        s, e, f = endpoint(p, lo, True)
        u, g, k = endpoint(p, hi, False)
        if not 0 < lo < hi < Q(1, 2) or u.hi >= h(p).lo/2:
            raise ArithmeticError("Marks must beat the gate")
        # The singleton increases and both error formulas decrease on this bracket.
        print(f"{text:5}", *(rounded(bounds, 12) for bounds in
                            ((lo, hi), (s.lo, u.hi), (g, e), (k, f))), sep="  ")


if __name__ == "__main__":
    check()
