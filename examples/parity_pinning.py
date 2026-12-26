"""Evaluate the scalar formula from docs/PARITY_PINNING.md.

Run python3 -B examples/parity_pinning.py. Floating point bisection proposes
marks and inverse rates. Rational logarithm bounds on the full tables verify
the printed digits. ParityTrialExamples.lean verifies all nine rows for
the unrestricted optimum. ParityReturnCertificate.lean checks the saving
at each of the five rounded pairs independently of how it was found.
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


def budgets(p):
    """Propose nested intervals from Budget.search, starting at round zero."""
    if not 0 < p < 0.5:
        raise ValueError("Expected 0 < p < 1/2")
    noise = binary(p)
    info = log(2) - noise
    old = min(noise / 2, info)
    rate = min(1 / 3, 1.3 * info)

    def feedback(t):
        return min(old, info + t - balance(p, t)[0])

    lo = feedback(old)
    hi = old - (old - lo) / (1 + rate)
    while True:
        yield lo, hi
        t = (lo + hi) / 2
        y = max(lo, min(hi, feedback(t)))
        z = t - (t - y) / (1 + rate)
        lo, hi = min(y, z), max(y, z)


def checked_offers():
    """Verify the rounded laws in PARITY_BUDGET.md from their actual tables."""
    p = Q(1, 5)
    noise = h(p)
    old = min(noise.lo / 2, (L - noise).lo), min(noise.hi / 2, (L - noise).hi)
    offers = [
        ("0.0907", "0.0997", "0.91", "0.175461"),
        ("0.08986", "0.09874", "0.991", "0.174267"),
        ("0.089764", "0.098625", "0.9997", "0.1741301"),
        ("0.0897619", "0.0986225", "0.99998", "0.17412704"),
        ("0.08976172", "0.09862229", "0.999999", "0.174126785"),
    ]
    print("p=0.20  first mark  second mark  share >=  cost <=")
    proposals = budgets(float(p))
    for k, row in enumerate(offers):
        _, upper = next(proposals)
        _, x, y = balance(float(p), upper)
        if (f"{x:.{4+k}f}", f"{y:.{4+k}f}") != row[:2]:
            raise ArithmeticError("Search gave different rounded marks")

        # The proof below depends only on the stated rational pair.
        q, r, share, ceiling = map(Q, row)
        values = table_costs(p, (1-q, q), (1-r, r), label)
        compare(values, costs(p, q, r))
        m = min(v.lo for v in values)
        c = max(v.hi for v in values)
        if not (0 <= m and c < old[0] and c <= ceiling):
            raise ArithmeticError("Rounded trial misses its cost ceiling")
        lower = (3 * values[2].lo + m) / 4  # Budget.refined
        if old[0] - c < share * (old[1] - lower):
            raise ArithmeticError("Insufficient certified saving")
        print(f"{k:6}  {row[0]:10}  {row[1]:11}  {row[2]:8}  {row[3]}")


def label(x, y):
    if x[0] and x[1]:
        return "left"
    if y[0] and y[1]:
        return "right"
    return "neither"


def bounds(p):
    """Enclose the exact pin and both marks at a rational noise."""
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

    radius = Q(1, 10**15)
    a, b, _ = costs(p, q-radius, r-radius)
    c, e, _ = costs(p, q+radius, r+radius)
    if not max(a.hi, b.hi) < lo <= hi < min(c.lo, e.lo):
        raise ArithmeticError("Inconclusive inverse bounds")
    return (lo, hi), (q-radius, q+radius), (r-radius, r+radius)


def rounded(interval, digits=12):
    lo, hi = interval
    s = f"{float((lo+hi)/2):.{digits}f}"
    mid, d = Q(s), Q(1, 2 * 10**digits)
    if not mid-d < lo <= hi < mid+d:
        raise ArithmeticError("Interval straddles a rounding boundary")
    return s


def checked_row(p):
    t, q, r = bounds(p)
    print(f"{float(p):.3f}  {rounded(q)}  {rounded(r)}  {rounded(t)}")


def inverse_hit(rate, role):
    """Strict decrease locates a single hit between two endpoint tests."""
    def above(p):
        return p < P[1] or balance(p, pin_score(p))[role] > rate

    p = bisect(0.5, above)
    mid = Q(f"{p:.14f}")
    # Check both sides independently of the numerical search.
    d = Q(1, 10**12)
    if not bounds(mid-d)[role][0] > rate > bounds(mid+d)[role][1]:
        raise ArithmeticError("Mark does not straddle the target")
    print(f"  {str(rate):5s}  {('first' if role == 1 else 'second'):6s}  "
          f"{rounded((mid-d, mid+d), 10)}")


def check():
    def below(p):
        t = binary(p)/2
        return balance(p, t)[0] + 2*t <= log(2)

    crossing = bisect(0.5, below)
    if not P[0] < crossing < P[1]:
        raise ArithmeticError("Crossing outside the Lean bracket")
    print(f"Numerical crossing  {crossing:.15f}")
    print("Peak in nats        ", rounded((h(P[0]).lo/2, h(P[1]).hi/2)))
    print("p      first mark      second mark     priority minimum (nats)")
    for text in (".16", ".17", ".175", ".18", ".20", ".25", ".30", ".40", ".49"):
        checked_row(Q(text))
    checked_offers()
    print("  event  role    noise at exact match")
    inverse_hit(Q(1, 7), 2)
    for d in (8, 100):
        for role in (1, 2):
            inverse_hit(Q(1, d), role)


if __name__ == "__main__":
    check()
