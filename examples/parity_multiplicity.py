"""Exact and outward checks for PARITY_MULTIPLICITY.md. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from parity_continuum import Box, check


def constants():
    ln = Box(2).log()
    check(ln.hi < Box("0.6932").lo)
    for m, margin in [("4", "0.083"), ("4.45", "0.006")]:
        x = Box(m)
        j = (1+x/2)*(1+Box(2)/x).log()-1
        surplus = x*(j-Box("0.1932")-Box("0.0024"))
        check((surplus-8*Box(-18).exp()).lo > Box(margin).hi)
        print(f"m = {m}, rank charge {j.lo:.8f}, balanced surplus > {margin}")
    check(F(7)-F(20)/F("4.45") > F("2.5"))
    check(F("0.083")/5 == F("0.0166"))
    h = Box("-0.5").exp()
    check((h*h*(1-h-Box("1e-7"))/4).lo > Box("0.035").hi)
    check((2*Box("0.95")*(h/8-Box("0.0001"))-h*h/4).lo > 0)
    check((8*(Box("0.01")/(h/2)+Box("1e-7")+2*Box(-18).exp())).hi < Box("0.30").lo)
    for n in range(256):
        f2, f3 = n*(n-1), n*(n-1)*(n-2)
        for selected in range(min(n, 1)+1):
            check(max(n-1, 0)*min(n, 4) <= 4*(n-selected))
            check(f3 >= 7*f2-20*(n-selected))
            if n <= 4:
                check(f2 <= 4*(n-selected))


def tail_inner(a, b):
    # A dictionary gives masses indexed by nonnegative height.
    return sum(u*v*min(x, y) for x, u in a.items() for y, v in b.items())


def cycle_checks():
    rng = Random(9861)
    v = range(3)
    for _ in range(60):
        # A fragment pair has a score and an arbitrary nonnegative mask weight.
        k = {(i, j): (rng.randrange(6), rng.randrange(5)) for i in v for j in v if i <= j}
        k.update({(j, i): val for (i, j), val in k.items()})
        p = [F(1, 2), F(1, 3), F(1, 6)]
        edge = Counter()
        for i, j in product(v, repeat=2):
            x, w = k[i, j]
            edge[x] += p[i]*p[j]*w
        ref, ratios = Counter(), Counter()
        for (x, a), (y, b) in product(edge.items(), repeat=2):
            ref[x*y] += a*b
            if y:
                ratios[F(x, y)] += a*b*y
        reference = tail_inner(ref, ref)
        check(tail_inner(ratios, ratios) == reference)
        cycle = 0
        for a, b, c, d in product(v, repeat=4):
            (x, i), (y, j), (z, l), (t, m) = k[a, b], k[b, d], k[a, c], k[c, d]
            cycle += p[a]*p[b]*p[c]*p[d]*i*j*l*m*min(x*t, y*z)
        first = second = 0
        for a, d in product(v, repeat=2):
            residual = Counter({r: -mass for r, mass in ratios.items()})
            for b in v:
                (x, i), (y, j) = k[a, b], k[b, d]
                if y:
                    residual[F(x, y)] += p[b]*i*j*y
            first += p[a]*p[d]*tail_inner(residual, residual)
        for b in v:
            residual = Counter({r: -mass for r, mass in ref.items()})
            for a in v:
                x, i = k[a, b]
                for t, w in edge.items():
                    residual[x*t] += p[a]*i*w
            second += p[b]*tail_inner(residual, residual)
        check(first >= 0 and second >= 0 and cycle == reference+first+2*second)
    print("60 exact weighted four-cycle decompositions passed")


def tag_checks():
    # A tag coordinate is one linear equation on the points in the subset.
    # Equal sizes share a coordinate. Distinct sizes use independent coordinates.
    for n in range(4, 13):
        sizes = Counter()
        for k in range(1, n//2+1):
            sizes[k] = comb(n, k)//(2 if k*2 == n else 1)
        check(sum(sizes.values()) == 2**(n-1)-1)
        if n % 2:
            continue
        k, full = n//2, (1 << n)-1
        masks = [sum(1 << i for i in s) for s in combinations(range(n), k) if 0 in s]
        check(len(masks) == sizes[k])
        # Two distinct equal-size splits impose exactly three independent
        # equations per tag coordinate. The fourth is their binary sum.
        for x, y in combinations(masks, 2):
            span = {0, full, x, full ^ x, y, full ^ y, x ^ y, full ^ x ^ y}
            check(len(span) == 8)
        if n <= 8:
            actual = Counter()
            for bits in range(1 << n):
                if bits.bit_count() % 2:
                    continue
                m = sum((bits & x).bit_count() % 2 == 0 for x in masks)
                actual[m] += 1
            num = len(masks)
            check(sum((2*m-num)**2*c for m, c in actual.items()) == num*2**(n-1))
    print("Equal-size tag ranks and conditional variance passed")
    print(" k   conditional mean hits    unconditional ordered pairs")
    for k in [8, 16, 32, 64]:
        n = comb(2*k, k)//2
        print(f"{k:2d}  {n/2**k:20.5g}    {n*(n-1)/2**(3*k):20.5g}")


if __name__ == "__main__":
    constants()
    cycle_checks()
    tag_checks()
