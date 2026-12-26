"""Check the independent-mask counterexample from the full finite tables.

Run with python3 examples/parity_masks.py. The entropy intervals use the
rational logarithm bounds from noisy_parity_bounds.py.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

from noisy_parity_bounds import Interval, L, ZERO, h, log


def table_costs(p, left, right, shared, *, logarithm=log):
    """Compute all three excesses from the joint law with raw private reports."""
    if not 0 < p < Q(1, 2):
        raise ValueError("Expected 0 < p < 1/2")
    if any(sum(law) != 1 or min(law) <= 0 for law in (left, right)):
        raise ValueError("Expected positive mask laws")
    masses = [defaultdict(Q) for _ in range(6)]
    for b, c, u, v in product(range(2), range(2), range(len(left)), range(len(right))):
        x, y = (b, u), (c, v)
        s = shared(x, y)
        weight = (1 - p if b == c else p) * left[u] * right[v] / 2
        for table, label in zip(masses, (x, y, s, (x, s), (y, s), (x, y))):
            table[label] += weight
    if any(sum(table.values()) != 1 for table in masses):
        raise ArithmeticError("Incorrect normalization")
    hx, hy, hs, hxs, hys, hxy = (
        sum((-m * logarithm(m) for m in table.values()), ZERO) for table in masses
    )
    return hxs - hx, hys - hy, hxs + hys - hs - hxy


def compare(values, formula):
    for actual, expected in zip(values, formula, strict=True):
        delta = actual - expected
        if not -Q(1, 10**12) < delta.lo <= 0 <= delta.hi < Q(1, 10**12):
            raise ArithmeticError("Table and formula disagree")


def check_endpoints():
    """Independently check the entropy comparisons used in both intervals."""
    side = Q(1, 2) * (h(Q(9, 400)) + h(Q(41, 400)))
    margins = {
        "0.11": L - 2 * h(Q("0.11")),
        "1/9": 2 * h(Q(1, 9)) - L,
        "2/9": 4 * h(Q(2, 9)) - 3 * L,
        "1/3": 8 * h(Q(1, 3)) - 7 * L,
        "0.17": 300 * h(Q("0.17")) - 197 * L,
        "0.18": 273 * L - 400 * h(Q("0.18")),
        "flag": 3 * h(Q(1, 16)) - L,
        "right": 127 * L - 400 * side,
    }
    for name, margin in margins.items():
        if margin.lo <= 0:
            raise ArithmeticError(f"Endpoint check failed at {name}")
    print(f"Verified {len(margins)} strict endpoint inequalities.")


def check():
    check_endpoints()
    eighth = Q(1, 8)
    uniform = (eighth,) * 8
    biased = (eighth, 1 - eighth)
    rare = (Q(1, 32), Q(31, 32))
    for p in (Q("0.046"), Q("0.11")):
        values = table_costs(p, uniform, biased, lambda x, y: x[0] and y[0])
        target = Q(1, 2) * h(p)
        compare(values, (target, target, L - h((1 - p) / 2)))
        if values[2].hi >= target.lo:
            raise ArithmeticError("AND joint cost exceeds the low-noise budget")
        print(f"p={float(p)}  AND on mixed masks  {float(target.lo):.9f}")
    cases = [(p, law, law) for p in ("0.17", "0.175", "0.18") for law in (uniform, biased)]
    cases.extend([("0.17", uniform, (Q(1),)), ("0.25", rare, rare)])
    print("p       U  V    q         left       right       joint       worst    old min.")
    for text, left, right in cases:
        p, q = Q(text), left[0]
        values = table_costs(p, left, right, lambda x, y: x[0] == 1 and x[1] == 0)
        noise = h(p)
        info = L - noise
        side = Q(1, 2) * (h(p * q) + h((1 - p) * q))
        compare(values, (ZERO, side, info + side - h(q / 2)))
        worst = Interval(max(v.lo for v in values), max(v.hi for v in values))
        old = min(info.lo, noise.lo / 2)
        if worst.hi >= old:
            raise ArithmeticError("Strict improvement failed")
        # Check the strict uniform bound after clearing its positive denominator.
        if (noise.lo + 2 * info.lo) * worst.lo <= noise.hi * info.hi:
            raise ArithmeticError("Harmonic bound failed")
        row = [float((v.lo + v.hi) / 2) for v in (*values, worst)]
        masks = f"{len(left):2} {len(right):2} {str(q):>4}"
        print(f"{text:<6} {masks} " + " ".join(f"{v:11.9f}" for v in (*row, float(old))))


if __name__ == "__main__":
    check()
