"""Check PARITY_LATENT.md with exact discrete tests and outward decimals."""
from fractions import Fraction as F
from itertools import combinations, product

from parity_continuum import Box, check


def constants():
    ln2 = Box(2).log()
    check(ln2.lo > Box("0.693").hi and ln2.hi < Box("0.6932").lo)
    check((Box("0.95")*(Box("0.5")-Box("1.64").log())).lo > Box("0.0034").hi)
    triangle = Box("0.64")*Box("0.28")
    check((Box("0.71")*ln2 + Box("0.0024")).hi < Box("0.5").lo)
    check((Box("0.7575")-Box("2.415")*Box("2.415")/8).lo > 0)
    check((Box("1.6")*Box("0.71")-Box("0.6")-Box("0.02")).lo > Box("0.51599").hi)
    # 4 n^2 tests, each with error <= 2(n+1) exp(-L^3/100), times 100.
    l = Box("28.9")
    check((Box(1600).log()+3*l-l*l*l/100).hi < -80)
    check((3-3*l*l/100).hi < 0)
    a = Box("0.516")
    transfer = a*(-1-Box("0.219")/a).exp()-Box(-80).exp()
    check(transfer.lo > Box("0.12").hi)

    t = Box("0.29")
    rate = t*Box("0.34")-(t.exp()-1-t)
    check(rate.lo > Box("0.044").hi)
    check((Box("0.3")*Box("0.3")/2).lo > Box("0.044").hi)
    check((Box("0.98")*Box("0.7")).lo > Box("0.68").hi)
    tail = 5000*Box(-200).exp()
    check(tail.hi < Box("0.0001").lo)
    check((triangle-3*tail/(Box("0.95")*Box("0.95"))).lo > Box("0.179").hi)
    # -log Delta / theta, using the worst allowed intensity.
    log_factor = (Box(5000)/(Box("0.95")*Box("0.95"))).log()
    exponent = Box("0.044")-log_factor/50000
    check((exponent/2).lo > Box("0.021").hi)
    check((triangle*exponent-ln2/50000).lo > Box("0.0077").hi)
    check(Box(-1050).exp().hi < tail.lo)
    easy = (Box("0.219")+2*tail+Box("0.001"))/ln2
    check(easy.hi < Box("0.32").lo)
    check(((1-easy)*Box("0.04")).lo > Box("0.0272").hi)

    # AA kernel of the capped two-tier rule in PARITY_REUSE.md.
    no_aa = Box("-0.125").exp()
    r = 1-no_aa + no_aa*(1-Box(-6).exp())/2
    h = (1-no_aa)*8
    z = 8*r*r
    check(z.lo > 2 and z.hi < Box("2.5").lo)
    check((r*r*r*h*h*h).lo > Box("0.14").hi)
    check((Box(3).log()+Box("78.125").log()).hi < Box("5.5").lo)
    print(f"Triple after cuts > 0.179, fixed-threshold transfer > {transfer.lo:.5f}")
    print("Local agreement exponent > 0.021, pooled message rate > 0.0077")
    print(f"Easy mass < {easy.hi:.5f}, cost > 0.0272 theta, AA triangle > 0.14")


def root_lists():
    # Enumerate four equiprobable trials on two indices. Each trial gives
    # the hit mask and either the selected hit or zero (a miss).
    cases = [(mask, i) for mask in range(4) for i in (0, 1, 2)
             if i == 0 or i & mask]
    for trials in product(cases, repeat=4):
        f = F(sum(i != 0 for _, i in trials), 4)
        p = [F(sum(bool(mask & j) for mask, _ in trials), 4) for j in (1, 2)]
        a = [F(trials.count((j, j)), 4) for j in (1, 2)]
        v = sum(p)
        g = sum(x for x, y in zip(a, p) if y and x/y >= 1-f+F(1, 50))
        check((v-g)*(f-F(1, 50)) <= 2*(v-f))
        check(g >= F(8, 5)*(2*f-v)-F(3, 5))
    print(f"Checked {len(cases)**4} lists of four trials")


def hidden_triple():
    # Three parts of four points. Each has its own name assignment on each
    # incident edge. Three coordinate rows bisect every preceding cell.
    names = frozenset(range(8))
    rows = [frozenset(x for x in names if x & (1 << k)) for k in range(3)]
    parts = [frozenset(range(4*i, 4*i+4)) for i in range(3)]
    candidates = [frozenset(x) for x in combinations(names, 4) if 0 not in x]
    pools = [candidates]
    cells = [names]
    for row in rows:
        check(row in pools[-1])
        cells = [a for cell in cells for a in (cell & row, cell-row)]
        pools.append([s for s in pools[-1] if all(2*len(s & c) == len(c) for c in cells)])
    for levels in product(range(3), repeat=3):
        for (x, y), k in zip(combinations(parts, 2), levels):
            named = dict(zip(sorted(rows[k])+sorted(names-rows[k]), sorted(x)+sorted(y)))

            def score(s):
                left = frozenset(named[j] for j in s)
                right = (x | y)-left
                return (1+int(left in parts))*(1+int(right in parts))

            maxima = [max(map(score, pool), default=0) for pool in pools]
            check(next(i for i in range(3) if maxima[i+1] < maxima[0]) == k)
    print("Decoded 27 hidden triples on three overlapping unions")


if __name__ == "__main__":
    constants()
    root_lists()
    hidden_triple()
