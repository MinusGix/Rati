"""Exact and outward-rounded checks for PARITY_REUSE.md. Standard library only."""
from decimal import Decimal as D
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial

from parity_continuum import Box, check, dense_gain, g
from parity_dense import crossing

A, B = F(1, 2), F(12)
VOLUMES = A*A/2, A*B, B*B/2


def candidates(points):
    """Each eligible unordered pair once, with the smallest name on the left."""
    first, *others = sorted(points)
    for k in range(4, len(points)-3):
        for suffix in combinations(others, k-1):
            left = frozenset((first, *suffix))
            yield left, points-left


def choose(points, marks, clock):
    """Finite realization. Each ID set has one mark and one tie coordinate."""
    best, ties = 3, []
    for left, right in candidates(points):
        x, y = marks[left], marks[right]
        if x is None or y is None:
            continue
        tier = x+y  # A=0, B=1
        if tier < best:
            best, ties = tier, []
        if tier == best:
            ties.append((left, right))
    if not ties:
        return frozenset(), points
    return ties[int(clock*len(ties))]


def enumerations():
    # Plant six labels using one shared lookup table for all 15 unions.
    roots = [frozenset(range(i*4, i*4+4)) for i in range(6)]
    marks = dict.fromkeys(roots, 0)
    for x, y in combinations(roots, 2):
        for u, v in candidates(x | y):
            marks.setdefault(u, 1)
            marks.setdefault(v, 1)
        check(choose(x | y, marks, F(2, 3)) == (x, y))

    # Exact counts, independence of the disjoint candidate mark indices,
    # and probability of retaining a planted pair at a uniformly random rank.
    for n in range(8, 15):
        pairs = list(candidates(frozenset(range(n))))
        k = len(pairs)
        check(k == 2**(n-1)-sum(comb(n, j) for j in range(4)))
        check(len({s for pair in pairs for s in pair}) == 2*k)
        for e, f in pairs:
            check((A/2**len(e))*(B/2**len(f)) == A*B/2**n)
        if n <= 10:
            x = F(1)
            for volume in VOLUMES:
                y = x-volume/2**(n-1)
                rank = sum(x**i*y**(k-1-i) for i in range(k))/k
                check(k*(x-y)*rank == x**k-y**k)
                x = y


def power(x, n):
    value = Box(1)
    for _ in range(n):
        value = value*x
    return value


def limits():
    m, n, l = [Box(v.numerator)/v.denominator for v in VOLUMES]
    p = 1-(-m).exp()
    q = (-m).exp()*(1-(-n).exp())
    t = (-(m+n)).exp()*(1-(-l).exp())
    r, s = p+q/2, t+q/2
    h = p/m
    score = r*r/m
    six = power(r, 6)*power(h, 15)
    compatibility = p*score+q*(2*r*s/n)+t*(s*s/l)
    check((-(m+n+l)).exp().hi < D("2e-34"))
    check(r.lo > D("0.5576") and h.lo > D("0.94"))
    check(D(2) < score.lo < score.hi < D("2.5"))
    check(six.lo > D("0.01189"))
    check((six-15*Box("2.5")/20000).lo > D("0.01"))
    check(compatibility.hi < D("0.37"))
    for label, x in [("Core marginal", r), ("Planted pair survives", h),
                     ("Core score", score), ("Six core parts all work", six),
                     ("All compatible nonempty pairs", compatibility)]:
        print(f"{label:33s} {x.lo:.12f} (rounded)")


def coverage_gap():
    # The earlier middle-class gain bound with d <= 0.00029.
    d = Box("0.00029")
    error = 5*d+d*(Box(2)/(d*d)).log()+Box("3e-12")
    check(error.hi < D("0.0064"))
    check((dense_gain(Box("0.95"))+error).hi < D("0.475"))
    check(Box(2).log().hi < D("0.6932"))
    eps, start = Box("0.25"), Box("0.81")
    z = 1+eps-start
    check(z.hi < (-start).exp().lo)
    penalty = g(eps)-eps-g(z)+z
    check(penalty.lo > D("0.204"))
    check((Box(2).log()-Box("0.5")-penalty+error).hi < 0)
    check((Box("0.80")+(-Box("0.80")).exp()).hi < D("1.25"))
    check(Box(4).log().hi < D("1.387"))
    print(f"Rank penalty at full mass          {penalty.lo:.12f} (rounded)")


def truncated_witness():
    # Truncating the 16-cell policy to inputs of size at most 16.
    check(crossing(Box(1)).lo > D("0.52076"))
    check((Box(15)/(32*Box(1).exp())).lo > D("0.17"))
    check(F(2076, 100000)*F(17, 100) > F(3, 1000))
    tail = F(18, 17*factorial(17))
    check(tail < F(4, 10**15))
    check(20**2*tail < F(2, 10**6)**2)
    check((2*(1+Box(4).log())).hi < 5)


if __name__ == "__main__":
    enumerations()
    limits()
    coverage_gap()
    truncated_witness()
    print("Six-way reuse and coverage gap checks passed.")
