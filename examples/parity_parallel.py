"""Equal uniform masks and their minimum-entropy replacements.

Run python3 -B examples/parity_parallel.py. Floating point proposes two
neighbors. Rational log intervals certify their order and the final prices.
ParityParallelGridExample.lean also checks the nine/ten separation in Lean.
"""

from fractions import Fraction as Q
from math import floor

from noisy_parity_bounds import L, ZERO, h, log
from parity_masks import compare, table_costs
from parity_pinning import rounded
from parity_symmetric import pin


def weights(d):
    """Integer weights summing to d. Each subset is one local event."""
    if not isinstance(d, int) or d < 1:
        raise ValueError("Expected a positive grid denominator")
    while d:
        yield d - d // 2
        d //= 2


def entropy(masses):
    return sum((-x * log(x) for x in masses if x), ZERO)


def diagonal(p, q):
    side = Q(1, 2)*(h(p*q) + h((1-p)*q))
    a = (1-p)*q*q/2
    b = q/2 - a
    joint = L - h(p) + 2*side - entropy([1-2*b-a, b, b, a])
    return side, joint


def grid(p, d):
    """The three candidate rule for a strict bracket and a strict winner."""
    i = floor(pin(float(p))*d)
    a, b = Q(i, d), Q(i+1, d)
    sa, ja = diagonal(p, a)
    sb, jb = diagonal(p, b)
    if not sa.hi < ja.lo or not jb.hi < sb.lo:
        raise ArithmeticError("Grid neighbors do not strictly bracket the root")
    choices = [(Q(1), h(p)), (a, ja), (b, sb)]
    for q, price in choices:
        if all(price.hi < other.lo for r, other in choices if q != r):
            return q, price
    raise ArithmeticError("No unique minimum certified")


def check(p, d):
    w = tuple(weights(d))
    # For each attainable weight keep one subset realizing it.
    hits = {0: ()}
    for i, k in enumerate(w):
        hits.update({j+k: event+(i,) for j, event in hits.items()})
    if set(hits) != set(range(d+1)) or len(w) != d.bit_length():
        raise ArithmeticError("Incorrect event spectrum or support size")
    law = tuple(Q(k, d) for k in w)
    cost = entropy(law)
    if not cost.hi < 2*L.lo:
        raise ArithmeticError("The mask uses at least two bits")
    q, price = grid(p, d)
    chosen = hits[q*d]

    def send(x, y):
        return x[0] == 1 and x[1] in chosen, y[0] == 1 and y[1] in chosen

    s, j = diagonal(p, q)
    actual = table_costs(p, law, law, send)
    compare(actual, (s, s, j))
    if not max(v.lo for v in actual) <= price.hi or not price.lo <= max(v.hi for v in actual):
        raise ArithmeticError("The compressed law has a different price")
    print(f"{float(p):.2f}  {d:5d}  {str(q):>7}  {rounded((price.lo, price.hi))}  "
          f"{len(w):5d}  {rounded((cost.lo/L.hi, cost.hi/L.lo), 8)}")
    return price


def main():
    print("p         d     mark   minimum (nats)  atoms  mask bits")
    p = Q("0.09")
    nine = check(p, 9)
    ten = check(p, 10)
    if not nine.hi < ten.lo:
        raise ArithmeticError("Expected nine to beat ten")
    for text in ("0.10", "0.20", "0.40"):
        for d in (4, 5, 11, 16, 32, 255, 256, 1000):
            check(Q(text), d)


if __name__ == "__main__":
    main()
