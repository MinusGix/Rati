"""Two ways to constrain private coins in a public conversation.

Run python3 -B examples/parity_public_masks.py. These finite enumerations
check the formulas and all minimizing partitions at sample laws. Lean
proves the price over arbitrary laws and arbitrary finite turn counts.
"""

from functools import cache
from itertools import product
from math import fsum, log

from parity_conversations import cuts
from parity_dialogue import binary, bisect, cells, check, dual, entropy, full, inspect, side
from parity_erasure import partitions
from parity_symmetric import pin

COPIES = 0.09908883689735952
ONE = 0.108884312081055
SPLIT = 0.12172185474789257
BIT = 0.13502174599230493
HEAVY = 0.14460459619715142
EPS = 2e-13


def canonical(labels):
    names = {}
    return tuple(names.setdefault(s, len(names)) for s in labels)


def check_errors(p, q, r, message, expected):
    """All deterministic binary guesses. Retain each undominated pair."""
    rows = [(message(i, j), i//2, j//2, w) for i, j, w in cells(p, q, r)]
    labels = set(s for s, _, _, _ in rows)
    pairs = []
    for votes in product((0, 1), repeat=len(labels)):
        d = dict(zip(labels, votes, strict=True))
        pairs.append((fsum(w for s, a, _, w in rows if d[s] != a),
                      fsum(w for s, _, b, w in rows if d[s] != b)))
    for actual, goals in [(pairs, expected), (expected, pairs)]:
        for x, y in actual:
            if not any(u <= x+EPS and v <= y+EPS for u, v in goals):
                raise ArithmeticError((p, x, y, expected))


def rectangles():
    """All rectangular partitions of the four-by-two unmasked-reply table."""
    for f in partitions(8):
        if all(f[i] != f[j] or f[i//2*2+j%2] == f[i] for i in range(8) for j in range(8)):
            yield f


def one_mask(p, tables):
    q = min(full(p)[0], 2*dual(p))
    t = side(p, q)
    expected = set()
    for mark in (1, 3):  # either orientation of the rare face
        for miss, hit in ((True, False), (False, False), (False, True)):
            if (miss and p > ONE) or (not miss and p < ONE):
                continue

            def send(i, j):
                return i == mark, (hit if i == mark else miss) and j//2

            expected.add(canonical(send(i, j) for i, j, _ in cells(p, q, 0)))
            costs, _ = inspect(p, q, 0, send)
            check(costs[0], t if miss else q/2*binary(p) if hit else 0)
            check(costs[1], t)
            check(costs[2], 0 if miss else t)
            delta = p*q/2
            x, y = (1-q)/2, (1-(1-2*p)*q)/2
            pairs = [(p-delta, delta)] if miss else [(x, y)]
            if hit:
                pairs.append((x+delta, y-delta))
            check_errors(p, q, 0, send, pairs)

    prices = {f: max(inspect(p, q, 0, lambda i, j: f[2*i+j//2])[0]) for f in tables}
    check(min(prices.values()), t)
    actual = {f for f, c in prices.items() if c <= t+EPS}
    if actual != expected:
        raise ArithmeticError((p, actual ^ expected))
    return q, t, len(actual)


def conversations(p, q, cap):
    """All optimal partitions on the 4 by 4 table, allowing any number
    of messages. Binary splits suffice. Each leaf has nonnegative costs,
    so any subtree already over budget can be discarded. Keep every
    partition including dominated ties, merging equivalent split orders.
    """
    table = {(i, j): w for i, j, w in cells(p, q, q)}
    prob = [(1-q)/2, q/2]*2

    @cache
    def solve(r, c):
        rows = [i for i in range(4) if r & (1 << i)]
        cols = [j for j in range(4) if c & (1 << j)]
        xs = [fsum(table[i, j] for j in cols) for i in rows]
        ys = [fsum(table[i, j] for i in rows) for j in cols]
        a = fsum(w*log(prob[i]/w) for i, w in zip(rows, xs, strict=True))
        b = fsum(w*log(prob[j]/w) for j, w in zip(cols, ys, strict=True))
        h = entropy(table[i, j] for i in rows for j in cols)
        k = entropy(xs) + entropy(ys) - entropy([fsum(xs)]) - h
        out = {}
        if max(a, b, k) <= cap+EPS:
            out[frozenset([(r, c)])] = a, b, k

        def combine(left, right):
            for x, (a, b, k) in left.items():
                for y, (l, m, n) in right.items():
                    if max(a+l, b+m, k+n) <= cap+EPS:
                        out[x | y] = a+l, b+m, k+n

        for l, h in cuts(r):
            combine(solve(l, c), solve(h, c))
        for l, h in cuts(c):
            combine(solve(r, l), solve(r, h))
        return out

    answer = solve(15, 15)
    check(min(map(max, answer.values())), cap)
    solve.cache_clear()
    return {canonical(next((r, c) for r, c in partition if r & (1 << i) and c & (1 << j))
                      for i in range(4) for j in range(4)) for partition in answer}


def predicted(p, q):
    """Representative replies on a hit. Target bit 1 and let X go first.
    Each entry gives a partition of Y and the disagreement masses on
    which a single prediction can choose which target to favor.
    """
    e = (1-(1-p)*q*(2-q))/2
    delta = p*q/2
    if p <= COPIES:
        yield (lambda i, j: (i == 3, i != 3 and j//2)), [(p-delta, delta)]
    if p < COPIES:
        return
    rare, heavy = delta*q, delta*(1-q)
    for last, hit, conflicts in [
        (0.5, (0, 0, 0, 0), ()),
        (0.5, (0, 0, 0, 1), ()),
        (0.5, (0, 1, 0, 0), (rare,)),
        (HEAVY, (1, 0, 0, 0), (heavy,)),
        (BIT, (1, 1, 0, 0), (delta,)),
        (SPLIT, (1, 2, 0, 0), (rare, heavy)),
    ]:
        if p <= last:
            choices = [0.0]
            for mass in conflicts:
                choices += [x+mass for x in choices]
            yield (lambda i, j, h=hit: (i == 3, h[j] if i == 3 else j == 3)), [
                (e+x, e-x) for x in choices
            ]


def copies(p):
    q = min(full(p)[0], pin(p))
    t = side(p, q)
    actual = conversations(p, q, t)
    expected = set()
    for send, pairs in predicted(p, q):
        check_errors(p, q, q, send, pairs)
        for flip, swap in product((0, 2), (False, True)):
            expected.add(canonical(send((j if swap else i) ^ flip, (i if swap else j) ^ flip)
                                   for i in range(4) for j in range(4)))
    if expected != actual:
        raise ArithmeticError((p, expected - actual, actual - expected))
    return q, t, len(actual)

def main():
    check(bisect(0.2, lambda p: full(p)[0] < 2*dual(p)), ONE)
    check(bisect(0.2, lambda p: full(p)[0] < pin(p)), COPIES)
    check(bisect(0.2, lambda p: binary((1-p)*pin(p)) >= binary(p)+p*binary(pin(p))), SPLIT)
    check(bisect(0.2, lambda p: (1-p)*pin(p) >= p), BIT)
    check(bisect(0.2, lambda p: pin(p) >= p), HEAVY)
    tables = list(rectangles())
    if len(tables) != 408:
        raise ArithmeticError("Incomplete rectangular partition search")
    print(f"Checking {len(tables)} rectangular partitions in the one-mask case.")
    for name, test in (("one mask", lambda p: one_mask(p, tables)), ("copies", copies)):
        print(name, "noise          first mark     price          optimal partitions")
        for p in (0.06, COPIES, 0.10, ONE, SPLIT, 0.125, BIT, 0.14,
                  HEAVY, 0.15, 0.20, 0.35, 0.45):
            q, t, count = test(p)
            print(f"{p:.12f}  {q:.12f}  {t:.12f}  {count:3}")


if __name__ == "__main__":
    main()
