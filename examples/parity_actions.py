"""Decision gains between two readouts of the optimal public parity bit.

python3 -B examples/parity_actions.py
python3 -B examples/parity_actions.py --length 250000
python3 -B examples/parity_actions.py --lp  # also needs SciPy

The default checks use rational arithmetic. The optional length estimate
uses floating point to evaluate bounds on the code. The linear programs
use the four original states and enumerate all binary output rules for the
target. See docs/CONDENSATION_ACTIONS.md for the definitions and Lean proofs.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations, product
from math import log, log1p, sqrt
from typing import NamedTuple

HALF = Q(1, 2)


class Gains(NamedTuple):
    uniform: Q
    binary: Q
    full: Q


def channel(rows):
    """Readout rows conditional on a zero or a one of the public bit."""
    a, b = (tuple(map(Q, row)) for row in rows)
    if len(a) != len(b) or min(a + b, default=-1) < 0 or sum(a) != 1 or sum(b) != 1:
        raise ValueError("Expected two nonnegative probability rows of the same size")
    return a, b


def flip(u):
    return channel(((1 - u, u), (u, 1 - u)))


def erase(e):
    return channel(((1 - e, 0, e), (0, 1 - e, e)))


def risk(k, total, x):
    """Bayes error mass of k at unnormalized weights (x, total - x)."""
    return sum(min(x * a, (total - x) * b) for a, b in zip(*k, strict=True))


def gains(p, source, target):
    """Return the directed losses from using source in place of target.

    Uniform allows every prior. Binary and full use the actual parity prior,
    with two actions and arbitrary finite actions, respectively.
    """
    p, source, target = Q(p), channel(source), channel(target)
    if not 0 < p < HALF:
        raise ValueError("Expected 0 < p < 1/2")
    r = 1 - 2*p
    lo = (1 - 3*p)/2
    hi = r - lo
    # Point masses on the two agreement states are the ends of the
    # entire prior interval, beyond the informative range [0, r].
    points = {-p/2, Q(0), lo, hi, r, r + p/2}
    for a, b in zip(*source, strict=True):
        if a + b:
            points.add(r*b/(a + b))

    # Between adjacent points the gap is convex and the divisor affine.
    gap = {x: risk(source, r, x) - risk(target, r, x) if 0 <= x <= r else Q(0)
           for x in sorted(points)}
    uniform = max(gap.values()) / (1 - p)
    binary = max(g / (1 + 2*max(0, lo - x, x - hi)) for x, g in gap.items())
    # Clip any maximizing knot. The upper concave envelope reaches
    # its maximum over [lo, hi] at that one point.
    t = min(hi, max(lo, max(gap, key=gap.get)))
    full = gap[t]
    for x, y in combinations(gap, 2):
        if x < t < y:
            full = max(full, ((y - t)*gap[x] + (t - x)*gap[y])/(y - x))
    return Gains(uniform, binary, full)


def check_lp(p, source, target, expected):
    """No tie priors or chord formulas enter these optimizations."""
    import numpy as np
    from parity_public_masks import decision_gap, simulate

    prior = np.array([1-p, p, p, 1-p], dtype=float)/2
    q = p/(2*(1-p))
    bit = np.array([[1-q, q], [HALF, HALF], [HALF, HALF], [q, 1-q]], dtype=float)
    k = bit @ np.array(source, dtype=float)
    l = bit @ np.array(target, dtype=float)
    # A rule and its complement only exchange the names of the actions.
    binary = 0.
    for tail in product((0, 1), repeat=l.shape[1] - 1):
        yes = l @ np.array((0,) + tail)
        reduced = np.stack((1-yes, yes), axis=1)
        binary = max(binary, decision_gap(k, reduced, prior, 0))
    checks = [(simulate(k, l), expected.uniform), (decision_gap(k, l, prior, 1), expected.uniform),
              (simulate(k, l, prior, 0), expected.full), (decision_gap(k, l, prior, 0), expected.full),
              (binary, expected.binary)]
    for value, goal in checks:
        if abs(value - float(goal)) > 1e-8:
            raise ArithmeticError((p, source, target, value, goal))


def check_pair(p, k, l, lp):
    result = gains(p, k, l)
    uniform, binary, full = result
    a = max(Q(0), (1 - 3*p)/2)
    if not (0 <= binary <= full <= (1-p)*uniform <= (1 + 2*a)*binary
            and full - binary <= a*a/(2*(1 + 2*a))):
        raise ArithmeticError((p, k, l, result))
    if lp:
        check_lp(p, k, l, result)
    return result


def finite_bounds(length, outputs, states=4):
    """Extra nats per position and error in unit rewards at the source prior.

    Evaluate Experiment.penalty without constructing any words or codebook.
    See docs/CONDENSATION_FINITE.md and ParityPublicFinite.lean.
    """
    if min(length, states, outputs) < 1:
        raise ValueError("Expected positive length and alphabet sizes")
    atoms = states * (states * outputs + 2)
    sample = log1p(8 * (1 + log(2) + length * log(states)) * (length + 1)**2)
    penalty = 2 * atoms * log1p(length) + sample + 2 * log1p(states * length)
    error = sqrt((states * outputs - 1 + log(states)) / (2 * length))
    return penalty / length, error


def finite_example(length):
    """The equal-accuracy targets. Each complete message can improve on its target."""
    price, error = zip(finite_bounds(length, 2), finite_bounds(length, 3), strict=True)
    result = gains(Q(1, 5), flip(Q(1, 6)), erase(Q(1, 3)))
    separation = float(result.full - result.binary) - sum(error)
    print(f"Length {length}, p=1/5, flip 1/6, erase 1/3")
    print(f"  Extra nats per pair at most {max(price):.8g} (estimate)")
    print(f"  Accuracy interval 70% to {min(1, .70 + max(error)):.6%} (estimate)")
    if separation > 0:
        print(f"  Three-action margin at least {separation:.8g} (estimate)")
    else:
        print("  These bounds do not separate the action counts at this length")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lp", action="store_true", help="compare to four-state linear programs")
    parser.add_argument("--length", type=int, help="estimate finite bounds for this many pairs")
    args = parser.parse_args()
    if args.length is not None:
        if args.length < 1:
            parser.error("length must be positive")
        finite_example(args.length)
    p = Q(1, 5)
    for e, expected in [(Q(1, 3), Gains(Q(1, 12), Q(1, 18), Q(1, 15))),
                        (Q(1, 7), Gains(Q(3, 28), Q(1, 14), Q(3, 35)))]:
        result = check_pair(p, flip(Q(1, 6)), erase(e), args.lp)
        if result != expected:
            raise ArithmeticError((result, expected))
        print(f"p={p}, flip 1/6, erase {e}: binary {result.binary}, full {result.full}, "
              f"difference {result.full-result.binary}")
    # A point-mass prior can anchor an optimal chord on an asymmetric pair.
    sparse = channel(((Q(2, 5), 0, Q(3, 5), 0), (Q(1, 3), Q(1, 3), Q(1, 3), 0)))
    asymmetric = gains(Q(1, 100), flip(Q(1, 4)), sparse)
    if asymmetric != Gains(Q(49, 594), Q(49, 888), Q(49, 888)):
        raise ArithmeticError(asymmetric)
    # Include asymmetry, null columns, redundant outputs, and uninformative readouts.
    tables = [flip(Q(0)), flip(HALF), flip(Q(1, 4)), erase(HALF), channel(((1,), (1,))),
              channel(((0, HALF, HALF), (Q(3, 4), Q(1, 4), 0))),
              sparse,
              channel(((Q(4, 9), Q(2, 9), Q(1, 3)), (Q(1, 4), Q(1, 8), Q(5, 8))))]
    count = 0
    for p in [Q(1, 100), Q(1, 5), Q(33, 100), Q(1, 3), Q(2, 5), Q(49, 100)]:
        for k, l in product(tables, repeat=2):
            check_pair(p, k, l, args.lp)
            count += 1
    print(f"Checked {count} ordered pairs" + (" against four-state LPs" if args.lp else ""))
    for i in range(1, 150):
        p = Q(i, 300)
        a, r = max(Q(0), (1-3*p)/2), 1-2*p
        k, l = flip(a/(2*r)), erase(a/(1 + 2*a))
        result = check_pair(p, k, l, False)
        if result.full - result.binary != a*a/(2*(1 + 2*a)):
            raise ArithmeticError((p, result))
    print("Sharp additive bound attained at 149 rational source parameters")


if __name__ == "__main__":
    main()
