"""Exact common uniform sizes in docs/PARITY_SIZE.md.

Run python3 -B examples/parity_size.py. Evaluate the additive window
using rational intervals. Check a concrete one-sided or veto witness
and the neighboring one-sided cutoff independently of the window.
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
    # Both real endpoints increase with the center and the depth.
    xlo, xhi = 1 / (2 * r.hi), 1 / (2 * r.lo)
    dlo, dhi = -precise(r.hi).hi, -precise(r.lo).lo
    if not 8 <= dlo <= dhi:
        raise ArithmeticError("Bad depth bound")
    lower = floor(xlo - 1 - 3 / dlo) + 1
    upper = ceil(xhi - 1 - 5 / (4 * dhi))
    if upper != ceil(xlo - 1 - 5 / (4 * dlo)):
        raise ArithmeticError("Ambiguous ceiling")
    if not 0 < lower <= upper <= lower + 1:
        raise ArithmeticError("Bad additive window")

    def helps(k):
        # At q=1/k the strict test for a single atom is side(p,q) < I.
        side = Q(1, 2) * (entropy(p / k) + entropy((1 - p) / k))
        if side.hi < info.lo:
            return True
        if info.hi <= side.lo:
            return False
        raise ArithmeticError("Unable to separate the two entropy intervals")

    def veto(k):
        q = Q(1, k)
        hit = entropy((1 - p) * q)
        side = Q(1, 2) * (entropy(p * q) + hit)
        moved = (q / 2) * hit
        message = entropy((1 - (1 - p) * q) * q / 2)
        return (max((side - moved).hi, moved.hi) < info.lo
                and side.hi < message.lo)

    # A successful witness at the lower endpoint proves minimality.
    # Failure of this test would leave two-sided rules undecided.
    if not (helps(lower) or veto(lower)):
        raise ArithmeticError("No matching witness at the lower bound")
    lo, hi = lower - 1, ceil(xhi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if helps(mid):
            hi = mid
        else:
            lo = mid
    if not helps(hi) or helps(lo):
        raise ArithmeticError("One-sided threshold not bracketed")
    candidates = str(lower) if lower == upper else f"{lower} or {upper}"
    print(f"{p:.6f}  {candidates:>17}  {lower:>14,}  {hi:>14,}  {ceil(xhi):>14,}")


if __name__ == "__main__":
    print("p                candidates         minimum        one atom    ceil(1/(2r))")
    for value in ("0.484375", "0.4875", "0.49", "0.492", "0.499", "0.4999", "0.49999"):
        check(Q(value))
