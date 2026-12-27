"""A fixed pair of ternary masks needs exactly three public messages.

Run python3 -B examples/parity_conversations.py. This independent numerical
check optimizes over all transcript partitions on the 6 by 6 report table.
ParityInteractiveThirdMinimum.lean proves the prices and the message count.
"""

from functools import cache
from math import fsum, log

from parity_dialogue import binary, check, entropy


def cuts(mask):
    """Each unordered proper binary split of a nonempty index set."""
    part = (mask - 1) & mask
    while part > (mask ^ part):
        yield part, mask ^ part
        part = (part - 1) & mask


def frontier(p, weights, cap, turns):
    """Pareto costs up to cap for two independent copies of weights.

    Each leaf is a rectangle. Its nonnegative contributions to H(S|X),
    H(S|Y) and I(X;Y|S) add across leaves. Splits by the same sender
    combine into one message. With a turn limit X goes first, which
    suffices by symmetry. Without a limit either side may split next.
    """
    m = len(weights)
    n = 2*m
    full = (1 << n) - 1
    indices = {s: tuple(i for i in range(n) if s & (1 << i)) for s in range(1, full+1)}
    prob = [w/2 for w in weights*2]
    cell = [[2*u*v*(1-p if i//m == j//m else p) for j, v in enumerate(prob)]
            for i, u in enumerate(prob)]
    eps = 1e-13

    def leaf(r, c):
        rows, cols = indices[r], indices[c]
        row = [fsum(cell[i][j] for j in cols) for i in rows]
        col = [fsum(cell[i][j] for i in rows) for j in cols]
        a = fsum(w*log(prob[i]/w) for w, i in zip(row, rows, strict=True))
        b = fsum(w*log(prob[j]/w) for w, j in zip(col, cols, strict=True))
        h = entropy(cell[i][j] for i in rows for j in cols)
        joint = entropy(row) + entropy(col) - entropy([fsum(row)]) - h
        return a, b, joint

    @cache
    def solve(r, c, d):
        if d is None and c > r:
            return [(b, a, j) for a, b, j in solve(c, r, d)]
        best = []

        def offer(a, b, j):
            if max(a, b, j) > cap + eps:
                return
            if any(x <= a + eps and y <= b + eps and z <= j + eps for x, y, z in best):
                return
            best[:] = [(x, y, z) for x, y, z in best
                       if a > x + eps or b > y + eps or j > z + eps]
            best.append((a, b, j))

        def combine(first, second):
            for a, b, j in first:
                for x, y, z in second:
                    offer(a+x, b+y, j+z)

        offer(*leaf(r, c))
        for u, v in cuts(r):
            combine(solve(u, c, d), solve(v, c, d))
        if d is None:
            for u, v in cuts(c):
                combine(solve(r, u, d), solve(r, v, d))
        elif d > 1:
            for a, b, j in solve(c, r, d-1):
                offer(b, a, j)
        return best

    return sorted(solve(full, full, turns))


def main():
    p = 1/8
    weights = (1/128, 22/128, 105/128)
    rare, regular, _ = weights
    first = binary(p*regular)
    other = binary((1-p)*regular)
    two = (first + other)/2
    three = (first + (1-rare)*other)/2
    for d, expected in [(2, two), (3, three), (None, three)]:
        # Each optimum has an explicit witness below the pruning cap.
        points = frontier(p, weights, 0.264, d)
        value = min(map(max, points))
        check(value, expected)
        label = "unlimited" if d is None else f"{d} messages"
        print(f"{label:>11}   {value:.12f} nats")
    print(f"Third-message improvement   {two-three:.12f} nats")


if __name__ == "__main__":
    main()
