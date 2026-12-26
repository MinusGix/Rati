"""Evaluate the scalar formula from docs/PARITY_PINNING.md.

Run python3 -B examples/parity_pinning.py. Floating point bisection proposes
marks. Rational logarithm bounds on the full tables verify the printed
digits for the priority minimum. The unrestricted check is separate.
"""

from fractions import Fraction as Q
from math import log, log1p

from noisy_parity_bounds import L, h
from parity_masks import compare, table_costs
from parity_threshold import P, costs


def binary(x):
    return -x * log(x) - (1 - x) * log1p(-x) if 0 < x < 1 else 0.0


def bisect(upper, affordable):
    """Largest affordable value in [0, upper], allowing the endpoint."""
    lower = 0.0
    for _ in range(60):
        mid = (lower + upper) / 2
        if affordable(mid):
            lower = mid
        else:
            upper = mid
    return lower


def balance(p, t):
    def mark(a):
        return bisect(1.0, lambda x: binary(p*x) + (1-a)*binary((1-p)*x) <= 2*t)

    q = mark(0.0)
    r = mark(q)
    s, v = q/2, (1-(1-p)*q)*r/2
    entropy = -sum(x * log(x) for x in (s, v, 1-s-v) if x)
    return entropy - t, q, r


def pin_score(p):
    noise = binary(p)
    return bisect(noise/2, lambda t: balance(p, t)[0] <= log(2) - noise)


def label(x, y):
    if x[0] and x[1]:
        return "left"
    if y[0] and y[1]:
        return "right"
    return "neither"


def checked_row(p):
    if not P[1] <= p < Q(1, 2):
        raise ValueError("The sample needs a pin above the certified crossing")
    t = pin_score(float(p))
    _, x, y = balance(float(p), t)
    q, r = Q(x), Q(y)
    actual = table_costs(p, (1-q, q), (1-r, r), label)
    compare(actual, costs(p, q, r))

    # Pinned.sandwich bounds the exact optimum using an arbitrary trial pair.
    lo = min(v.lo for v in actual)
    hi = max(v.hi for v in actual)
    noise = h(p)
    if hi >= min(noise.lo/2, (L-noise).lo):
        raise ArithmeticError("No strict improvement verified")

    # Verify rounding of the optimum and both exact inverse marks.
    t0, q0, r0 = (Q(f"{z:.12f}") for z in (t, x, y))
    d = Q(1, 2 * 10**12)
    radius = Q(1, 10**15)
    if max(abs(q-q0), abs(r-r0)) + radius >= d:
        raise ArithmeticError("Mark interval straddles a rounding boundary")
    a, b, _ = costs(p, q-radius, r-radius)
    c, e, _ = costs(p, q+radius, r+radius)
    if not max(t0-d, a.hi, b.hi) < lo <= hi < min(t0+d, c.lo, e.lo):
        raise ArithmeticError("Inconclusive rounding bounds")
    print(f"{float(p):.3f}  {x:.12f}  {y:.12f}  {t:.12f}")


def check():
    def below(p):
        t = binary(p)/2
        return balance(p, t)[0] + 2*t <= log(2)

    crossing = bisect(0.5, below)
    if not P[0] < crossing < P[1]:
        raise ArithmeticError("Crossing outside the Lean bracket")
    print(f"Numerical crossing  {crossing:.15f}")
    print("p      first mark      second mark     priority minimum (nats)")
    for text in (".16", ".17", ".175", ".18", ".20", ".25", ".30", ".40", ".49"):
        checked_row(Q(text))


if __name__ == "__main__":
    check()
