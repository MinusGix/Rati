"""Rational windows for useful uniform masks in docs/PARITY_SIZE.md.

Run python3 -B examples/parity_size.py. The lower endpoint allows arbitrary
finite hidden randomness. The upper endpoint uses a single atom with an
optional veto by one atom of the other mask.
"""

from fractions import Fraction as Q
from math import ceil, floor

from parity_high_noise import precise, scale


def entropy(x):
    return -x * precise(x) + (x - 1) * precise(1 - x)


def check(p):
    if not Q(31, 64) <= p < Q(1, 2):
        raise ValueError("Outside the weak regime")
    info = precise(Q(2)) - entropy(p)
    r = scale(info)
    lower = floor((1 - 96 * info.hi) / (2 * r.hi)) + 1
    upper = ceil(1 / (2 * r.lo))
    if not 0 < lower <= upper or 2 * r.hi * (lower - 1) > 1 - 96 * info.hi:
        raise ArithmeticError("Bad atom bound")

    def helps(k):
        # At q=1/k the strict test for a single atom is side(p,q) < I.
        side = Q(1, 2) * (entropy(p / k) + entropy((1 - p) / k))
        if side.hi < info.lo:
            return True
        if info.hi <= side.lo:
            return False
        raise ArithmeticError("Unable to separate the two entropy intervals")

    # By disclosure_iff the one-sided test is monotone in k.
    lo, hi = lower - 1, upper
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if helps(mid):
            hi = mid
        else:
            lo = mid
    if not helps(hi) or helps(lo):
        raise ArithmeticError("One-sided threshold not bracketed")
    def veto(k):
        q = Q(1, k)
        hit = entropy((1 - p) * q)
        side = Q(1, 2) * (entropy(p * q) + hit)
        moved = (q / 2) * hit
        message = entropy((1 - (1 - p) * q) * q / 2)
        # Equal-rate veto splits the original cost while preserving its sum.
        return (max((side - moved).hi, moved.hi) < info.lo
                and side.hi < message.lo)

    # Try saving one value. This is only an upper bound for two-sided rules.
    witness = lo if veto(lo) else hi
    if witness < lower:
        raise ArithmeticError("Witness contradicts lower bound")
    print(f"{p:.6f}  {lower:>14,}  {witness:>14,}  {hi:>14,}  {upper:>14,}")


if __name__ == "__main__":
    print("p                  lower         witness        one atom    ceil(1/(2r))")
    for value in ("0.484375", "0.49", "0.492", "0.499", "0.4999", "0.49999"):
        check(Q(value))
