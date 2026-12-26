"""Check the finite bounds in docs/PARITY_HIGH_NOISE.md with rationals.

Run python3 -B examples/parity_high_noise.py. Independent of the C++
interval search. The unrestricted inequalities are theorems in Lean.
"""

from fractions import Fraction as Q
from functools import lru_cache

from noisy_parity_bounds import Interval, log
from parity_masks import compare, table_costs
from parity_pinning import label
from parity_threshold import costs


@lru_cache(None)
def precise(x):
    """Round endpoints outwards to keep sums of many fractions small."""
    value = log(x, terms=44)
    unit = 10**40
    return Interval(Q(value.lo * unit // 1, unit), Q(-(-value.hi * unit // 1), unit))


def scale(info):
    """Bracket the unique solution of r (1 - log r) = I."""
    lo, hi = Q(0), Q(1)
    if not 0 < info.lo <= info.hi < 1:
        raise ValueError("Expected 0 < I < 1")
    for _ in range(116):
        mid = (lo + hi) / 2
        value = mid * (Interval(Q(1), Q(1)) - precise(mid))
        if value.hi < info.lo:
            lo = mid
        elif value.lo > info.hi:
            hi = mid
        else:
            raise ArithmeticError("Insufficient precision for this bisection")
    return Interval(lo, hi)


def rounded(interval):
    """Every value in the enclosure rounds to the same printed number."""
    digits = f"{interval.lo:.8e}"
    if digits != f"{interval.hi:.8e}":
        raise ArithmeticError("Rounding is ambiguous")
    return digits


def check(p):
    if not Q(31, 64) <= p < Q(1, 2):
        raise ValueError("Outside the high-noise theorem")
    info = precise(Q(2)) + p * precise(p) + (1 - p) * precise(1 - p)
    r = scale(info)
    if not 0 < r.lo <= r.hi <= Q(1, 1024):
        raise ArithmeticError("Bad scale")
    # Use an actual rational bias below the exact equalMark.
    q = 2 * r.lo * (1 - 2 * r.lo)
    law = 1 - q, q
    raw = table_costs(p, law, law, label, logarithm=precise)
    compare(raw, costs(p, q, q))
    worst = Interval(max(x.lo for x in raw), max(x.hi for x in raw))
    gain = info - worst
    main = Interval(2 * info.lo * r.lo, 2 * info.hi * r.hi)
    # Verify the rounded-down choice independently, including the error
    # in the bisection. Use the inner endpoints for both comparisons.
    if not (main.hi * (1 - 3 * r.lo) < gain.lo <= gain.hi <
            main.lo * (1 + 64 * r.lo)):
        raise ArithmeticError("Failed the two-sided test")
    # The theorem bounds the saving of every competitor from above.
    # Floor the percentage to six decimal places.
    units = 10**8 * gain.lo // (main.hi * (1 + 64 * r.hi))
    print(f"{p:.6f}  {rounded(r)}  {rounded(main)}  {rounded(gain)}  "
          f"{units // 10**6}.{units % 10**6:06d}%")


if __name__ == "__main__":
    print("p         r               2Ir             actual saving   fraction of best >=")
    for value in ("0.484375", "0.49", "0.499", "0.4999", "0.49999"):
        check(Q(value))
