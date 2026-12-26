"""Independent arithmetic checks for docs/PARITY_THRESHOLD.md.

Run python3 -B examples/parity_threshold.py. This checks the root signs
and compares the priority formula with the full mask probability tables.
ParitySolution.lean proves the converse. The C++ enumeration is optional.
"""

from fractions import Fraction as Q

from noisy_parity_bounds import L, h, log
from parity_masks import compare, table_costs


HALF = Q(1, 2)
P = Q(".15895568287411"), Q(".15895568287412")
U = Q(".126736992994734"), Q(".126736992994738"), Q(".126736992994741")
V = Q(".147185985744091"), Q(".147185985744097"), Q(".147185985744101")


def costs(p, q, r):
    d = 1 - p
    a = HALF * (h(p * r) + (1 - q) * h(d * r))
    b = HALF * (h(p * q) + h(d * q))
    s, t = HALF * q, HALF * (1 - d * q) * r
    entropy = sum((-x * log(x) for x in (s, t, 1 - s - t)), start=0 * L)
    return a, b, L - h(p) + a + b - entropy


def positive(value):
    if value.lo <= 0:
        raise ArithmeticError(f"Sign check failed, lower endpoint {value.lo}")


def check_crossing():
    # The exact inequalities in ParityBracket.lean. At the middle biases,
    # (A-T)+(B-T)-(C-T) = H(S)+T-log(2) has opposite endpoint signs.
    for p, q, r, sign in [(P[0], U[0], V[0], -1), (P[1], U[2], V[2], 1)]:
        target = HALF * h(p)
        a, b, _ = costs(p, q, r)
        positive(sign * (a - target))
        positive(sign * (b - target))
        a, b, c = costs(p, U[1], V[1])
        positive(sign * (target - a))
        positive(sign * (target - b))
        positive(sign * (a + b - c - target))
    for name, bounds in zip("pqr", (P, U, V)):
        print(f"{name} in ({bounds[0]:.15f}, {bounds[-1]:.15f})")


def check_rule():
    p, q, r = Q(".16"), Q(1, 8), Q(1, 7)

    def label(x, y, right_count):
        if x[0] and x[1] == 0:
            return "left"
        if y[0] and y[1] < right_count:
            return "right"
        return "neither"

    target = HALF * h(p)
    positive(L - h(p) - target)
    common = (q, r - q, 1 - r)
    for left, right, count in [
        ((q, 1 - q), (r, 1 - r), 1),
        (common, common, 2),
        ((q,) * 8, (r,) * 7, 1),
    ]:
        actual = table_costs(p, left, right, lambda x, y: label(x, y, count))
        compare(actual, costs(p, q, r))
        for value in actual:
            positive(target - value)
        row = "  ".join(f"{float(v.lo):.9f}" for v in (*actual, target))
        print(f"p=0.16  {len(left)} by {len(right)} masks  left, right, joint, old minimum  {row}")


if __name__ == "__main__":
    check_crossing()
    check_rule()
