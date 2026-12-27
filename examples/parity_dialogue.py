"""One message, one reply and independent finite cross-checks.

Run python3 -B examples/parity_dialogue.py. Prices use nats. These are
floating-point illustrations. Lean proves the converse, the root formula,
the switch brackets and prediction results in the ParityInteractive and
ParityDialogue modules.
"""

from collections import defaultdict
from itertools import product
from math import fsum, isclose, log

from parity_erasure import partitions
from parity_pinning import balance, binary, bisect, pin_score

REPLY = 0.09537653450282777
SINGLE = 0.09813935147448572


def full(p):
    """Balance both singleton prices when the second mark is certain."""
    h = binary(p)
    q = bisect(0.5, lambda x: binary(p*x) + binary((1-p)*x) <= (2-x)*h)
    return q, (1-q/2)*h


def residual(p, t):
    return balance(p, t)[0] - (log(2) - binary(p))


def dialogue(p):
    """Pick the full reply at the tie. As in Lean, use the *first*
    inverse of the reply price on the continuous branch.
    """
    if not 0 < p < 0.5:
        raise ValueError("Expected 0 < p < 1/2")
    q, cap = full(p)
    if residual(p, cap) <= 0 or p == REPLY:
        return cap, q, 1.0
    t = bisect(cap, lambda x: residual(p, x) <= 0)
    _, q, r = balance(p, t)
    return t, q, r


def entropy(weights):
    return fsum(-w * log(w) for w in weights if w)


def cells(p, q, r):
    """Row and column indices are 2 * bit + mask."""
    return [(i, j, (1-p if i//2 == j//2 else p) * u * v / 2)
            for i, u in enumerate([1-q, q]*2)
            for j, v in enumerate([1-r, r]*2) if u*v]


def inspect(p, q, r, message=None):
    """Price and optimal bit errors by grouping the actual transcript."""
    rows = cells(p, q, r)
    marginal = [defaultdict(float) for _ in range(6)]
    bits = [defaultdict(lambda: [0.0, 0.0]) for _ in range(2)]
    for i, j, w in rows:
        s = (i == 3, i != 3 and j == 3) if message is None else message(i, j)
        for table, key in zip(marginal, (i, j, s, (i, s), (j, s), (i, j)), strict=True):
            table[key] += w
        bits[0][s][i//2] += w
        bits[1][s][j//2] += w
    x, y, z, xs, ys, xy = (entropy(table.values()) for table in marginal)
    errors = tuple(fsum(min(pair) for pair in table.values()) for table in bits)
    return (xs-x, ys-y, xs+ys-z-xy), errors


def enumerate_minimum(p, q, r):
    """No mark constraints. Enumerate every first partition and an
    independent reply partition on each branch. Entropy contributions
    add over first labels because the transcript retains that label.
    """
    rows = cells(p, q, r)
    x = binary(q) + log(2)
    y = binary(r) + log(2)
    xy = x + y + binary(p) - log(2)
    parts = tuple(partitions(4))

    def branch(group, g):
        sx, sy, s = (defaultdict(float) for _ in range(3))
        for i, j, w in group:
            sx[i, g[j]] += w
            sy[j, g[j]] += w
            s[g[j]] += w
        a, b, c = (entropy(table.values()) for table in (sx, sy, s))
        return a, b, a+b-c

    best, count = float("inf"), 0
    for f in parts:
        groups = [[row for row in rows if f[row[0]] == a] for a in range(1+max(f))]
        choices = [[branch(group, g) for g in parts] for group in groups]
        for options in product(*choices):
            a, b, c = map(fsum, zip(*options))
            best = min(best, max(a-x, b-y, c-xy))
            count += 1
    if count != 72465:
        raise ArithmeticError("Incorrect partition count")
    return best


def check(a, b):
    if not isclose(a, b, abs_tol=3e-14, rel_tol=1e-13):
        raise ArithmeticError((a, b))


def dual(p):
    """Exchange the bit's conditional entropy with its mutual information."""
    if not 0 < p < 0.5:
        raise ValueError("Expected 0 < p < 1/2")
    info = log(2) - binary(p)
    return bisect(0.5, lambda d: binary(d) <= info)


def side(p, q):
    return (binary(p*q) + binary((1-p)*q))/2


def single(p):
    """Use the full bit at equality. The second optimum is tested separately."""
    q = 2*dual(p)
    if side(p, q) >= binary(p) or p == SINGLE:
        return binary(p), 1.0
    return side(p, q), q


def check_single():
    check(bisect(0.11, lambda p: side(p, 2*dual(p)) > binary(p)), SINGLE)
    print("noise          one mark      price        errors")
    for p in (0.01, 0.09, REPLY, SINGLE, 0.10, 0.15, 0.25, 0.49):
        check(dual(dual(p)), p)
        t, q = single(p)
        coin = 2*dual(p)
        # Both sides have the same binary law. Check all 15 partitions of
        # either sender's four reports. A full-bit protocol ignores the coin.
        candidates = [inspect(p, coin, coin, lambda i, j: f[(i, j)[speaker]])[0]
                      for speaker in (0, 1) for f in partitions(4)]
        check(min(map(max, candidates)), t)
        for width in ([1.0, coin] if p == SINGLE else [q]):
            send = (lambda i, j: i//2) if width == 1 else (lambda i, j: i == 3)
            (a, b, c), (u, v) = inspect(p, coin, coin, send)
            check(a, 0)
            check(b, t)
            check(c, 0 if width == 1 else t)
            check(u, (1 - width)/2)
            check(v, (1 - (1 - 2*p)*width)/2)
            print(f"{p:.10f}   {width:.8f}   {t:.8f}   {u:.8f} {v:.8f}")
    print("Checked all 15 partitions in both directions on each of eight sources.")


def main():
    check_single()
    switch = bisect(0.11, lambda p: residual(p, full(p)[1]) < 0)
    check(switch, REPLY)
    print("noise          marks q,r                 reply        joint        errors")
    for p in (0.01, 0.09, REPLY, 0.10, 0.15, 0.16, 0.25, 0.49):
        t, q, r = dialogue(p)
        check(min(t, binary(p)/2), pin_score(p))
        replies = [r]
        if p == REPLY:
            _, q0, short = balance(p, t)
            check(q, q0)
            replies.append(short)
        for reply in replies:
            (a, b, c), (u, v) = inspect(p, q, reply)
            check(a, t)
            check(b, t)
            check(c, 0 if reply == 1 else t)
            print(f"{p:.10f}   {q:.8f} {reply:.8f}     "
                  f"{t:.8f}   {pin_score(p):.8f}   {u:.8f} {v:.8f}")
        if p in (0.09, REPLY, 0.15, 0.25):
            # The full reply can ignore this second coin completely.
            check(enumerate_minimum(p, q, replies[-1] if replies[-1] < 1 else 0.5), t)
    print("Checked 72,465 message/reply partitions on each of four sources.")


if __name__ == "__main__":
    main()
