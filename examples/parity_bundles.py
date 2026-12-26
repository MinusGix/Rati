"""Exhaustive entropy certificates for docs/PARITY_SYMMETRY.md.

A vertex chooses an unordered error pair for every nonzero noise word.
Run python3 examples/parity_bundles.py from the repository root.
"""

from fractions import Fraction as Q
from itertools import product
from math import comb, prod

from noisy_parity_bounds import log, h, L, ZERO, positive


def choices(m, preserve):
    """Pairs (e, e xor d), optionally requiring e to be a subset of d."""
    size = 1 << m
    return [
        [(e, e ^ d) for e in range(size)
         if e < (e ^ d) and (not preserve or e & ~d == 0)]
        for d in range(1, size)
    ]


def vertices(m, preserve, p):
    # Units of 1/(2 * denominator^m). Fix the deterministic d=0 output
    # to zero by translating all outputs in the unrestricted case.
    a, b = p.numerator, p.denominator
    units = [a**d.bit_count() * (b-a)**(m-d.bit_count()) for d in range(1 << m)]
    pairs = choices(m, preserve)
    for rule in product(*pairs):
        counts = [2*units[0]] + [0]*len(pairs)
        for (u, v), weight in zip(rule, units[1:]):
            counts[u] += weight
            counts[v] += weight
        yield tuple(sorted(counts, reverse=True)), rule


def predicted(m, groups=None):
    """A balanced partition, or the split of two and one-versus-three rule."""
    rule = []
    for d in range(1, 1 << m):
        if groups is not None:
            e = d & groups
        elif d.bit_count() in (2, 4):
            e = d & -d
        else:
            e = 0
        rule.append(tuple(sorted((e, e ^ d))))
    return tuple(rule)


def certify(m, preserve, p, expected, groups=None):
    # Cache entropy contributions, rounding both endpoints out to integers.
    scale = 10**16
    denominator = 2 * p.denominator**m
    cache = {0: (0, 0)}

    def term(c):
        if c not in cache:
            x = Q(c, denominator)
            value = (-x * scale) * log(x)
            cache[c] = (value.lo // 1, -(-value.hi // 1))
        return cache[c]

    spectra = {}
    count = 0
    for spectrum, rule in vertices(m, preserve, p):
        count += 1
        if spectrum in spectra:
            spectra[spectrum][1] += 1
            continue
        bounds = tuple(map(sum, zip(*(term(c) for c in spectrum))))
        spectra[spectrum] = [bounds, 1, rule]
    ranked = sorted(spectra.values())
    (lo, hi), ties, rule = ranked[0]
    if count != prod(map(len, choices(m, preserve))) or ties != expected:
        raise ArithmeticError((m, p, count, ties))
    if rule != predicted(m, groups):
        raise ArithmeticError("winner differs from the predicted rule")
    if hi >= ranked[1][0][0]:
        raise ArithmeticError("intervals do not separate the best spectra")
    if hi >= (m * scale * h(p / 2)).lo:
        raise ArithmeticError("expected a strict saving over independent ties")
    print(f"m={m}, p={p}, preserve={preserve}, vertices={count}, winners={ties}")
    print(f"  entropy ~ {lo/scale:.12f}, pairs={rule}")
    if m == 4 and preserve:
        symmetric(m, p, Q(hi, scale))


def symmetric(m, p, best_upper):
    # Given j flipped bits, a coordinate-invariant vertex chooses a split
    # k + (j-k), then samples uniformly among subsets of the chosen size.
    ranked = []
    for sizes in product(*(range(j//2 + 1) for j in range(1, m+1))):
        mass = [(1-p)**m] + [Q(0)]*m
        for j, k in enumerate(sizes, start=1):
            w = comb(m, j) * p**j * (1-p)**(m-j) / 2
            mass[k] += w
            mass[j-k] += w
        if sum(mass) != 1:
            raise ArithmeticError(mass)
        value = sum((-w * log(w / comb(m, k)) for k, w in enumerate(mass) if w), ZERO)
        ranked.append((value.lo, value.hi, sizes))
    ranked.sort()
    lo, hi, sizes = ranked[0]
    if hi >= ranked[1][0] or lo <= best_upper or sizes != (0, 1, 0, 1):
        raise ArithmeticError("coordinate-symmetric comparison")
    print(f"  coordinate-symmetric ~ {float(lo):.12f}, smaller split sizes={sizes}")


def check():
    p = Q(23, 500)
    price = Q(1, 2) * (h(p/4) + h(3*p/4))
    for label, value in [("AND", Q(1, 2)*h(p)), ("mask priority", price),
                         ("fair tie", h(p/2)), ("constant", L-h(p)),
                         ("split pair", h(p)+p*L)]:
        print(f"{label:16} {float(value.lo):.10f} nats")
    positive("pair saving", 2*h(p/2) - h(p) - p*L)
    r = 1-p
    star = h(p) + L - ((1+r*r)/2)*h(1/(1+r*r))
    threshold = (2/(p*p)) * (star - h(p) - p*L)
    if not Q(306, 1000) < threshold.lo <= threshold.hi < Q(307, 1000):
        raise ArithmeticError("decision threshold")
    print(f"whole reader     {float(star.lo):.10f} nats")
    print(f"decision switch  {float(threshold.lo):.10f} nats per error event")
    certify(2, False, p, 1)
    certify(3, False, p, 1)
    certify(4, True, p, 4)
    certify(4, True, Q(49, 100), 3, groups=3)


if __name__ == "__main__":
    check()
