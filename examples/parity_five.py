"""Exact branch and bound for five agreement-preserving bits.

Run python3 -B examples/parity_five.py. See docs/PARITY_SCALE.md.
Counts and all pruning decisions are integers. Decimals are display only.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import prod

from noisy_parity_bounds import log
from parity_bundles import choices

P = Q(142, 625)
SCALE = 10**16
PAIRS = [None] + choices(5, True)
ORDER = sorted(range(1, 32), key=int.bit_count)
DOUBLES = ORDER[5:15]
REST = ORDER[15:]


def graph_reps():
    """Identify the unsplit doubles with a graph on the five positions."""
    actions = []
    for perm in permutations(range(5)):
        def image(d):
            return sum(1 << perm[j] for j in range(5) if d >> j & 1)
        actions.append([DOUBLES.index(image(d)) for d in DOUBLES])
    seen = set()
    for bits in product(range(2), repeat=10):
        if bits not in seen:
            orbit = {tuple(bits[j] for j in a) for a in actions}
            seen.update(orbit)
            yield [PAIRS[d][v] for d, v in zip(DOUBLES, bits)], len(orbit)


GRAPHS = list(graph_reps())


def split(d, arrows):
    if d.bit_count() == 2:
        a = d & -d
    elif d.bit_count() == 4:
        a = 1 << arrows[(31 ^ d).bit_length()-1]
    else:
        a = 0
    return tuple(sorted((a, a ^ d)))


def rule(arrows):
    return tuple(split(d, arrows) for d in ORDER)


# Two mutual choices and one extra arrow into a pair.
SPECIAL = rule([1, 0, 3, 2, 0])
WHOLE = tuple((0, d) for d in ORDER)
BALANCED = tuple(tuple(sorted((d & 3, d & 28))) for d in ORDER)


def is_special(r):
    singles = [next((v for v in pair if v.bit_count() == 1), 0) for pair in r[25:30]]
    if not all(singles):
        return False
    arrows = [v.bit_length()-1 for v in reversed(singles)]
    return (sum(arrows[arrows[i]] == i for i in range(5)) == 4 and
            r == rule(arrows))


def certify(p, crossover=False, balanced=False):
    a, b = p.numerator, p.denominator
    total = 2*b**5
    weights = [a**j*(b-a)**(5-j) for j in range(6)]
    w = [weights[d.bit_count()] for d in range(32)]

    @lru_cache(None)
    def entropy(c):
        if not c:
            return 0, 0
        h = (-c*SCALE)*log(Q(c, total))
        return h.lo//1, -(-h.hi//1)

    def counts(r):
        arr = [2*w[0]] + [0]*31
        for d, (x, y) in zip(ORDER, r):
            arr[x] += w[d]
            arr[y] += w[d]
        return arr

    def values(r):
        arr = counts(r)
        lo, hi = map(sum, zip(*(entropy(c) for c in arr)))
        return lo, hi, total-arr[0]

    x, y, risk = values(BALANCED if balanced else SPECIAL)
    price_lo = price_hi = 0
    if crossover:
        u, v, safe = values(WHOLE)
        price_lo = (u-y)//(risk-safe)
        price_hi = -((x-v)//(risk-safe))
        if not 0 < price_lo <= price_hi:
            raise ArithmeticError("invalid switch interval")
    ceiling = y + risk*price_hi
    # Capacity of each atom if every remaining pattern that can
    # contribute there actually does. The capacities need not coexist.
    capacity = [[sum(w[d] for d in REST[j:] if e & d == e) for e in range(32)]
                for j in range(16)]
    options = [[(d.bit_count()-3, PAIRS[d]) for d in REST[j:]] for j in range(16)]

    @lru_cache(None)
    def increments(c, room, charged):
        base = entropy(c)[0]
        if not room:
            return (0, 0, 0)
        diff = entropy(c+room)[0]-base
        return tuple(v*diff//room + v*charged for v in weights[3:])

    explored = covered = special = whole = partition = 0
    sizes = [prod(len(PAIRS[d]) for d in REST[j:]) for j in range(17)]

    def visit(j):
        nonlocal explored, covered, special, whole, partition
        explored += 1
        lower = sum(entropy(c)[0] for c in arr) + price_lo*(sum(arr)-arr[0])
        if j < 16:
            # The chord of concave entropy is a lower bound. Minimize
            # this linear relaxation separately for each remaining split.
            inc = [increments(c, cap, price_lo if e else 0)
                   for e, (c, cap) in enumerate(zip(arr, capacity[j]))]
            lower += sum(min(inc[l][k]+inc[r][k] for l, r in pairs)
                         for k, pairs in options[j])
        if lower > ceiling:
            covered += mult*sizes[j]
            return
        if j == 16:
            covered += mult
            r = tuple(path)
            if not balanced and is_special(r):
                special += mult
            elif crossover and r == WHOLE:
                whole += mult
            elif balanced and sorted(arr) == sorted(counts(BALANCED)):
                partition += mult
            else:
                raise ArithmeticError(("unresolved rule", r))
            return
        d = REST[j]
        for l, r in PAIRS[d]:
            arr[l] += w[d]
            arr[r] += w[d]
            path.append((l, r))
            visit(j+1)
            path.pop()
            arr[l] -= w[d]
            arr[r] -= w[d]

    for graph, mult in GRAPHS:
        path = [(0, d) for d in ORDER[:5]] + graph
        arr = counts(path)
        visit(0)
    expected = (0, 0, 10) if balanced else (60, int(crossover), 0)
    if covered != 2**49 or (special, whole, partition) != expected:
        raise ArithmeticError((covered, special, whole, partition))
    print(f"p={p}, nodes={explored}, covered={covered}, winners={expected}")
    print(f"H ~ {x/(SCALE*total):.12f}, risk ~ {risk/total:.12f}")
    if crossover:
        print(f"switch between {price_lo} and {price_hi} in units of 1/{SCALE}")


if __name__ == "__main__":
    certify(P)
    certify(P, crossover=True)
    certify(Q(9, 20), balanced=True)
