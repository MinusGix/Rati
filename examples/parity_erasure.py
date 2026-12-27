"""Check the three-label example and the full fixed-mask formula.

Run python3 -B examples/parity_erasure.py. Enumerate all 15 partitions of
a four-point report and compute prices on the underlying 16-world law.
The Blackwell and optimality theorems themselves are in Lean.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

from noisy_parity_bounds import L, h, log
from parity_masks import table_costs
from parity_pinning import rounded


def partitions(n, labels=()):
    """Canonical labels in order of first occurrence."""
    if n == 0:
        yield labels
        return
    for label in range(max(labels, default=-1) + 2):
        yield from partitions(n-1, labels + (label,))


def rows(f, law):
    """Two rows of the bit-to-message statistical experiment."""
    return tuple(tuple(sum(law[i] for i in range(2) if f[2*b+i] == a)
                       for a in range(1+max(f))) for b in range(2))


def dominates(q, r, old):
    # The weights of the classification risk are the opposite miss rates.
    return (1-q)*(1-r) <= sum(min((1-r)*x, (1-q)*y)
                              for x, y in zip(*old, strict=True))


def compress(f, law):
    """Return one partition cheaper at every noise and its two reveal rates."""
    x, y = rows(f, law)
    main = max(range(len(x)), key=lambda i: x[i]+y[i])
    a, b = x[main], y[main]
    if a+b < 1:
        return (0, 0, 1, 1), Q(1), Q(0)
    keep = {main: None}
    for i in range(len(x)):
        if i == main:
            continue
        if x[i]*b <= y[i]*a:
            keep[i] = 1
            a += x[i]
        else:
            keep[i] = 0
            b += y[i]
    names = {}
    result = []
    for state, i in enumerate(f):
        bit = state // 2
        label = bit if keep[i] == bit else None
        result.append(names.setdefault(label, len(names)))
    return tuple(result), 1-a, 1-b


def check():
    p, q = Q(1, 4), Q(1, 64)
    law = 1-q, q
    events = (Q(0), q, 1-q, Q(1))
    codes = list(partitions(4))
    if len(codes) != 15:
        raise ArithmeticError("Incomplete partition list")
    signals = {f: rows(f, law) for f in codes}
    compressed = {}
    for f in codes:
        new, a, b = compress(f, law)
        if a not in events or b not in events or a+b > 1 or max(new) > 2:
            raise ArithmeticError("Invalid three-label replacement")
        if not dominates(a, b, signals[f]):
            raise ArithmeticError("Blackwell comparison failed")
        compressed[f] = new
    logarithm = lru_cache(maxsize=None)(log)
    costs, prices = {}, {}
    for f, g in product(codes, repeat=2):
        def label(x, y):
            return f[2*x[0]+x[1]], g[2*y[0]+y[1]]

        t = table_costs(p, law, law, label, logarithm=logarithm)
        costs[f, g] = t
        prices[f, g] = max(x.lo for x in t), max(x.hi for x in t)
    # Interval check with a tolerance for the coordinates that tie.
    for (f, g), old in costs.items():
        new = costs[compressed[f], compressed[g]]
        if any((a-b).hi > Q(1, 10**13) for a, b in zip(new, old, strict=True)):
            raise ArithmeticError("A cost went up after compression")
    erasure = (0, 1, 0, 2)
    target = (1-q)**2 * (L-h(p))
    lo, hi = prices[erasure, erasure]
    if not lo <= target.hi or not target.lo <= hi:
        raise ArithmeticError("Erasure formula disagrees with the table")
    if not all(hi < value[0] for pair, value in prices.items() if pair != (erasure, erasure)):
        raise ArithmeticError("A different pair also attained the minimum")
    print("Allowed alphabets     minimum in nats")
    for name, condition in (
        ("both binary", lambda a, b: max(a, b) <= 1),
        ("one side binary", lambda a, b: min(a, b) <= 1),
        ("both arbitrary", lambda a, b: True),
    ):
        values = [price for (f, g), price in prices.items() if condition(max(f), max(g))]
        bounds = tuple(map(min, zip(*values, strict=True)))
        print(f"{name:<22}{rounded(bounds)}")
    print("Unique optimum up to renaming   ", erasure, erasure)


if __name__ == "__main__":
    check()
