"""Checks for PARITY_RECURSION.md, using only the Python standard library."""
from fractions import Fraction as F
from itertools import combinations

from parity_continuum import Box, check


def box(x):
    return Box(x.numerator)/x.denominator


def core_example():
    # Eight exchangeable useful indices plus an extra hit on one subset
    # of the trials. Enumerate every possible sublist using exact weights.
    cases = [(F(4, 100), 0, 0)]
    for i in range(8):
        cases.append((F(80, 800), 1 << i, 1 << i))
        cases.append((F(10, 800), (1 << i) | 256, 1 << i))
    for i, j in combinations(range(8), 2):
        cases.append((F(6, 2800), (1 << i) | (1 << j), 1 << i))
    check(sum(w for w, _, _ in cases) == 1)
    cover, mass, excess = [], [], []
    for core in range(512):
        u = sum((w for w, hits, _ in cases if hits & core), F(0))
        m = sum(w*(hits & core).bit_count() for w, hits, _ in cases)
        cover.append(u)
        mass.append(m)
        excess.append(box(u)-Box("1.38")*(1-(-box(m)).exp()))
    best = 255
    check(excess[-1].lo > 0)
    check(all(excess[i].hi < excess[best].lo for i in range(512) if i != best))
    for i in range(8):
        p = mass[1 << i]
        v = cover[best ^ (1 << i)]
        check((cover[best]-v)/p-(1-v) > F(38, 100)-p)
    unique = sum(w for w, hits, selected in cases if selected and hits & best == selected)
    check(unique == F(9, 10))
    print(f"Core example, {best.bit_count()} of 9 indices and {float(unique):.0%} unique selected")


def scalar_checks():
    c = Box("1.38")
    for x in ("0.68", "1.29"):
        m = Box(x)
        curve = c*(1-(-m).exp())
        check(curve.lo > min(m.lo, 1))
        check((m-curve).hi < Box("0.29").lo)
    check((Box("0.68")-Box("0.29")).lo > Box("0.3899").hi)
    # Explicit base n >= 0.96 * 4e12.
    start, mid, ln2 = Box("28.9"), Box(40), Box(2).log()
    check((Box("3.84e12").log()).lo > start.hi)
    check((Box(40000)*Box(40000)/Box("0.96")).hi < 41000**2)
    check((start-7*start.log()).lo > 2)
    # The depth times the size bias is decreasing, the ratio d / L increases.
    def depth(l):
        return (l-7*l.log())/ln2
    check(depth(start).lo > 7)
    check((depth(start)*41000*(-start/2).exp()).hi < Box("0.18").lo)
    check((depth(mid)*41000*(-mid/2).exp()).hi < Box("0.005").lo)
    check((depth(mid)/mid).hi < Box("0.52").lo)
    check((Box("0.36")+Box("0.52")*Box("0.52")/5).hi < Box("0.5").lo)
    check((Box("0.01")+Box(1)/(5*ln2*ln2)).hi < Box("0.5").lo)
    check((Box(100).log()+5*start-start*start*start/100).hi < -90)
    check(Box("0.0039").log().lo > Box("-5.6").hi)
    check((Box("0.219")/Box("0.0039")+1+Box("5.6")).hi < 63)
    check((Box(-63).exp()-Box(-90).exp()).lo > Box(-64).exp().hi)
    # Near-balanced cut, at |n-theta| <= 2 sqrt(theta).
    check((Box("1.38")*(1-(-Box("1.001")).exp())).hi < Box("0.99").lo)
    check((Box(1)/2*Box("-7.9").exp()).hi < Box("0.001").lo)


def exact_tree():
    # Coordinate cuts of a Boolean cube split every preceding cell exactly.
    d = 7
    n = 1 << d
    cells = [set(range(n))]
    cuts = [{x for x in range(n) if x & (1 << k)} for k in range(d)]
    for i, cut in enumerate(cuts):
        cells = [part for s in cells for part in (s & cut, s-cut)]
        check(len(cells) == 2**(i+1))
        check(all(len(s) == n//len(cells) for s in cells))
        for j, rival in enumerate(cuts):
            admissible = all(2*len(s & rival) == len(s) for s in cells)
            check(admissible == (j > i))
    for planted in range(d):
        answers = [int(planted >= step) for step in range(d+1)]
        check(sum(answers)-1 == planted)
    print("All seven hidden levels decoded in the balanced example")


def depth_table():
    print("log2 n    levels    hidden information (bits)")
    for k in (42, 64, 128, 256, 512, 1024):
        l = k*Box(2).log()
        bound = (l-7*l.log())/Box(2).log()
        check(int(bound.lo) == int(bound.hi))
        d = int(bound.lo)
        bits = Box(d).log()/Box(2).log()
        print(f"{k:6d}    {d:6d}    {bits.lo:.4f}")


if __name__ == "__main__":
    scalar_checks()
    core_example()
    exact_tree()
    depth_table()
    print("Recursive coverage checks passed.")
