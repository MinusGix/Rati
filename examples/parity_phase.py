"""Continuous four-bit phase certificate. Run python3 -B examples/parity_phase.py.

See docs/PARITY_PHASE.md for the reduction, signs and event equations.
All proof comparisons use integers or rational arithmetic.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod

from noisy_parity_bounds import log
from parity_bundles import choices, predicted


def signature(rule):
    # M_e(t) = t^|e| P_e(t). Keep each P_e as a coefficient tuple.
    rows = [[0]*(5-e.bit_count()) for e in range(16)]
    rows[0][0] = 2
    for d, pair in enumerate(rule, 1):
        for e in pair:
            rows[e][d.bit_count()-e.bit_count()] += 1
    return tuple(sorted(tuple(r) for r in rows if any(r)))


def pattern(pair, special):
    # C uses a distinguished pair containing the special singleton.
    # D uses the two complementary pairs only for triples and quadruples.
    rule = []
    for d in range(1, 16):
        if special:
            if d == 15:
                e = special
            elif d.bit_count() == 2 and d != pair:
                e = d & -d
            elif d.bit_count() == 3 and d & pair == pair:
                e = pair
            else:
                e = 0
        else:
            e = d & pair if d.bit_count() >= 3 else d & -d
        rule.append(tuple(sorted((e, d ^ e))))
    return tuple(rule)


RULES = dict(A=predicted(4), B=predicted(4, 3), C=pattern(3, 1),
             D=pattern(6, 0), W=predicted(4, 0))
KEY = {name: signature(rule) for name, rule in RULES.items()}


def rewards(s):
    # Remove the policy-independent terms and t^2. Larger means safer.
    _, _, a, b, c = next(row for row in s if len(row) == 5)
    k = sum(row[3] for row in s if len(row) == 4)
    return (a, b, c), (-a, 0, c+k-1)


# Polynomial operations in ascending powers of z in [0,1].
def add(a, b):
    return [x+y for x, y in zip(a, b)] + a[len(b):] + b[len(a):]


def sub(a, b):
    return add(a, [-x for x in b])


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x*y
    return out


def positive(a, origin=False, weak=False):
    # a(z) = (1-z) sum_{i<n} prefix_i z^i + prefix_n z^n.
    if not weak and not origin and a[0] <= 0:
        return False
    total = 0
    for x in a:
        total += x
        if total < 0:
            return False
    return weak or total > 0


def translate(coeff, i, n, degree):
    # n^degree times the polynomial at t=(i+z)/n
    return [sum(comb(k, j)*v*i**(k-j)*n**(degree-k)
                for k, v in enumerate(coeff) if k >= j)
            for j in range(len(coeff))]


SCALE = 10**26 * factorial(12) * 2**50


def round_out(coeff, denom, upper):
    return [(-((-v*SCALE)//denom) if upper else v*SCALE//denom) for v in coeff]


@lru_cache(None)
def log_end(num, den, upper):
    r = log(Q(num, den))
    return r.hi if upper else r.lo


def log_poly(poly, upper, order):
    """Enclose log(poly(z)/n^4) minus its value at z=0.

    The log1p partial sums alternate globally for nonnegative arguments
    by the finite geometric series with remainder integrated from zero.
    """
    c = poly[0]
    delta = [0] + poly[1:]
    m = order + int(upper)
    den = factorial(m)*c**m
    terms, term = [0], [1]
    for j in range(1, m+1):
        term = mul(term, delta)
        scale = (-1)**(j+1)*(den//(j*c**j))
        terms = add(terms, [scale*x for x in term])
    return terms, den


def entry(row, i, n, upper, order=6):
    # Bound M_e log(P_e) in units 1/SCALE. For missing leading
    # coefficients split off log t before expanding the positive factor.
    k = next(j for j, a in enumerate(row) if a)
    mass = translate((0,)*(5-len(row)) + row, i, n, 4)
    base = translate(row[k:], i, n, 4)
    offset = log_end(base[0], n**4, upper)
    if k and not i:
        if not upper:
            raise ValueError("no lower log(t) bound at zero")
        offset += k * log_end(1, n, True)
    result = round_out([x*offset.numerator for x in mass],
                       n**4*offset.denominator, upper)
    factors = [(base, 1)]
    if k and i:
        offset = k * log_end(i, n, upper)
        result = add(result, round_out([x*offset.numerator for x in mass],
                                       n**4*offset.denominator, upper))
        factors.append(([i, 1], k))
    for poly, times in factors:
        if len(poly) > 1:
            terms, den = log_poly(poly, upper, order)
            result = add(result, round_out(mul(mass, [times*x for x in terms]),
                                           n**4*den, upper))
    return result


def slice_bounds(keys, i, n, upper):
    rows = {r for s in keys for r in s}
    table = {r: entry(r, i, n, upper, 6 if i else 12) for r in rows}
    size = max(map(len, table.values()))
    for values in table.values():
        values.extend([0]*(size-len(values)))
    return {s: list(map(sum, zip(*(table[r] for r in s)))) for s in keys}


def dominates(g, r, anchors, origin):
    # A single rule, or a convex combination with identical reward.
    left, right = [], []
    for score, reward in anchors:
        dr = sub(reward, r)
        dg = sub(score, g)
        if positive(dr, weak=True):
            if positive(dg, origin):
                return True
            right.append((dg, dr))
        elif positive(dg, origin):
            left.append((dg, dr))
    return any(positive(sub(mul(dl, rr), mul(dh, rl)), origin)
               for dl, rl in left for dh, rr in right)


def discard(keys, i, n):
    # Low noise uses only A and W. Above t=3/4 check the two
    # separate candidate sets, including D only for the second cost.
    groups = ('AW', 'A') if 4*i < 3*n else ('BCAW', 'BCDA')
    names = set(''.join(groups))
    low = slice_bounds([KEY[c] for c in names], i, n, False)
    high = slice_bounds(keys, i, n, True)

    def point(s, scores, mode):
        r = translate(rewards(s)[mode], i, n, 2)
        g = scores[s]
        if not i:
            # Remove common terms through degree 1. For exact-word loss
            # also subtract the M_0 log 2 term, shifting lambda up by log 2.
            g = g.copy()
            g[:2] = [0, 0]
            # For the other loss subtract the common 4*t^3*log(2).
            # If b<4, leaving the upper bound unchanged is conservative.
            row = next(r for r in s if len(r) == 5)
            if mode == 0 or row[3] == 4:
                offset = log_end(2, 1, scores is high)
                for j in (range(2, 5) if mode == 0 else [3]):
                    v = Q(row[j]*SCALE, n**j)*offset
                    g[j] -= -(-v//1) if scores is high else v//1
        return g, r

    failures = set()
    for mode, group in enumerate(groups):
        anchors = [point(KEY[c], low, mode) for c in group]
        kept = {KEY[c] for c in group}
        for s in keys:
            if s not in kept and not dominates(
                    *point(s, high, mode), anchors, not i):
                if i+1 == n and mode == 1:
                    # At t=1 a distinct spectrum has the same entropy.
                    # Equal terminal values and a strictly negative slope
                    # of G_A - G_s suffice on this last half-open interval.
                    def end(q):
                        return prod(sum(r)**sum(r) for r in q)
                    if (rewards(s)[1] == rewards(KEY['A'])[1] and
                            end(s) == end(KEY['A']) and
                            positive(deriv(sub(slice_bounds([s], i, n, False)[s],
                                              high[KEY['A']])))):
                        continue
                failures.add(s)
    return failures


def deriv(poly):
    return [j*v for j,v in enumerate(poly) if j]


def event(words, mode=0):
    # Compare two intercepts, or consecutive slopes for increasing rewards.
    if len(words) == 2:
        return {words[0]: [1], words[1]: [-1]}
    x, y, z = words
    a, b, c = (list(rewards(KEY[name])[mode]) for name in words)
    return {x: sub(c, b), y: sub(a, c), z: sub(b, a)}


def polynomial(eq, lower, upper, i, n, sign):
    # Lower polynomial bound for sign*eq, also valid after differentiation.
    result = [0]
    for name, coeff in eq.items():
        c = translate([sign*x for x in coeff], i, n, 2)
        result = add(result, mul([max(0, v) for v in c], lower[KEY[name]]))
        result = add(result, mul([min(0, v) for v in c], upper[KEY[name]]))
    return result


def at(coeff, t):
    return sum(x*t**j for j, x in enumerate(coeff))


def energy(s, t):
    # Use integer intervals for sums to avoid large common denominators.
    lo = hi = 0
    for row in s:
        v = at(row, t)
        interval = (t**(5-len(row))*v*SCALE)*log(v)
        lo += interval.lo//1
        hi -= (-interval.hi)//1
    return lo, hi


def sign_at(eq, t):
    lo = hi = 0
    for name, coeff in eq.items():
        a, b = energy(KEY[name], t)
        c = at(coeff, t)
        lo += min(a*c, b*c)
        hi += max(a*c, b*c)
    if lo > 0:
        return 1
    if hi < 0:
        return -1
    raise ArithmeticError(("uncertain sign", eq, t))


def root(eq, direction, slices):
    hits = []
    for i, n, lower, upper in slices:
        f = polynomial(eq, lower, upper, i, n, direction)
        g = polynomial(eq, lower, upper, i, n, -direction)
        if positive(f) or positive(g):
            continue
        if not positive(deriv(f)):
            raise ArithmeticError(("slope", eq, i, n))
        a, b = Q(i, n), Q(i+1, n)
        if sign_at(eq, a) != sign_at(eq, b):
            hits.append((a, b))
    if len(hits) != 1:
        raise ArithmeticError(("root count", eq, hits))
    a, b = hits[0]
    for _ in range(30):
        c = (a+b)/2
        if sign_at(eq, c) == direction:
            b = c
        else:
            a = c
    return a, b


def topology():
    keys = list(KEY.values())
    n = 64
    parts = [(i, n, slice_bounds(keys, i, n, False), slice_bounds(keys, i, n, True))
             for i in range(3*n//4, n)]
    events = [('CA', 0, 1), ('BC', 0, 1), ('BCA', 0, 1), ('BAW', 0, 1),
              ('CDA', 1, -1), ('BCD', 1, 1)]
    limits = []
    for words, mode, direction in events:
        a, b = root(event(words, mode), direction, parts)
        if limits and limits[-1][1] >= a:
            raise ArithmeticError("unordered roots")
        limits.append((a, b))
        t = (a+b)/2
        x, y = words[:2]
        lam = 0 if len(words) == 2 else (
            (energy(KEY[x], t)[0] - energy(KEY[y], t)[0]) /
            (SCALE*t*t*at(sub(list(rewards(KEY[y])[mode]), list(rewards(KEY[x])[mode])), t)))
        # Round the displayed probability enclosure outwards.
        l = a*10**9//(1+a)
        u = -(-b*10**9//(1+b))
        print(f"{words} mode {mode}: p in [0.{l:09d}, 0.{u:09d}] "
              f"lambda ~ {float(lam):.9f}")
    # Ensure the other slopes stay in order on the relevant ranges.
    for words, mode, sign, start, stop in [
        ('AW', 0, 1, 0, 1), ('CAW', 0, -1, 0, limits[2][1]),
        ('BCA', 1, -1, 0, limits[4][1]), ('BDA', 1, -1, limits[5][0], 1)]:
        for i, n, low, high in parts:
            if Q(i+1, n) <= start or Q(i, n) >= stop:
                continue
            if not positive(polynomial(event(words, mode), low, high, i, n, sign)):
                raise ArithmeticError(("order", words, i, n))


def check():
    counts = Counter(signature(rule) for rule in product(*choices(4, True)))
    multiplicity = {c: counts[k] for c, k in KEY.items()}
    print(sum(counts.values()), "vertices,", len(counts), "signatures", multiplicity)
    if (sum(counts.values()), len(counts), multiplicity) != (
            131072, 4633, dict(A=4, B=3, C=12, D=3, W=1)):
        raise ArithmeticError("enumeration")
    for i in range(16):
        bad = discard(counts, i, 16)
        if bad:
            raise ArithmeticError(("unresolved competitor", i, len(bad), next(iter(bad))))
    print("All eliminations certified on 0 < t < 1")
    topology()


if __name__ == '__main__':
    check()
