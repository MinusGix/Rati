"""Two coherent blocks of b bits. Exact finite price comparisons.

Run python3 -B examples/parity_scale.py. See docs/PARITY_SCALE.md.
Use integer enclosures for logarithms because some switch gaps are tiny.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from parity_five import P

UNIT = 10**46


def series(x):
    # 1 <= x <= 2. Floor each step of z, z^3, ... at fixed precision.
    # Since z <= 1/3 the error per power is below 3 units. The geometric
    # tail after 50 terms is below one unit, so 500 covers all rounding.
    if not 1 <= x <= 2:
        raise ArithmeticError(x)
    z = ((x-1)*UNIT)//(x+1)
    term = z
    lower = 0
    for k in range(1, 100, 2):
        lower += 2*term//k
        term = term*z*z//(UNIT*UNIT)
    return lower


L = series(Q(2))


@lru_cache(None)
def entropy_term(x):
    if not x:
        return 0
    if not 0 < x <= 1:
        raise ArithmeticError(x)
    shift = x.denominator.bit_length() - x.numerator.bit_length()
    y = x * (1 << shift)
    if y < 1:
        shift += 1
        y *= 2
    value = x * (shift*L-series(y))
    if shift > 10000:
        raise ArithmeticError("precision budget")
    return value//1


def entropy(values):
    if sum(values) != 1:
        raise ArithmeticError("normalization")
    return sum(map(entropy_term, values))


# Entropies in units of 10^-46 nats. At most 12 output atoms,
# 7 input classes and 128 Bernoulli terms. Each term errs by < 10^7.
ERROR = 10**10


class Point(NamedTuple):
    rule: str
    h: int
    risk: Q


def points(b, threshold, correction=False):
    """All routes for a fixed prediction, using its sufficient classes."""
    a = (1-P)**b
    v = b*P*(1-P)**(b-1)
    normal = [a, v, 1-a-v]
    x = y = normal
    if threshold == 1:
        x = y = [a, 1-a]
    if correction:
        # First block correction is one specific bit. Active classes are
        # that exact bit, that bit plus one other, and everything else.
        match = v/b
        near = (b-1)*P**2*(1-P)**(b-2)
        x = [a, match, near, 1-a-match-near]
    shift = b*entropy([P, 1-P]) - (entropy(x)+entropy(y))//2
    for mask in range(1 << ((len(x)-1)*(len(y)-1))):
        out = {(i, j): Q(0) for i in range(len(x)) for j in range(len(y))}
        for i, j in out:
            whole = i and j and (mask >> ((i-1)*(len(y)-1)+j-1)) & 1
            for pair in ([(i, j), (0, 0)] if whole else [(i, 0), (0, j)]):
                out[pair] += x[i]*y[j]/2
        if correction:
            success = out[0, 0]+out[1, 0]+out[2, 0]+out[1, 1]
        else:
            success = sum(v for (i, j), v in out.items() if i+j < threshold)
        name = ('z' if correction else '') + str(mask)
        yield Point(name, shift+entropy(out.values()), 1-success)


def check_schedule(pool, schedule):
    rows = {pt.rule: pt for pt in pool}
    ordered = [rows[key] for key in schedule]
    events = [(0, 0, {schedule[0]})]
    for a, b in zip(ordered, ordered[1:]):
        diff = a.risk-b.risk
        if diff <= 0:
            raise ArithmeticError("risk order")
        low = (b.h-a.h-2*ERROR)/diff
        high = (b.h-a.h+2*ERROR)/diff
        if low <= events[-1][1]:
            raise ArithmeticError("price order")
        events.append((low, high, {a.rule, b.rule}))
    for lo, hi, winners in events:
        a = rows[min(winners)]
        for point in pool:
            if point.rule not in winners:
                diff = point.risk-a.risk
                if point.h-a.h-2*ERROR + min(lo*diff, hi*diff) <= 0:
                    raise ArithmeticError(("competitor", point, winners))
    if any(p.risk < ordered[-1].risk for p in pool):
        raise ArithmeticError("unbounded final interval")
    return [(lo+hi)/(2*UNIT) for lo, hi, _ in events[1:]]


def check():
    for b in [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 24, 32, 64]:
        exact = list(points(b, 1))
        tolerant = list(points(b, 2))
        corrected = list(points(b, 2, True))
        # Same split kernel at zero price regardless of the prediction.
        if corrected[0].risk <= tolerant[0].risk:
            raise ArithmeticError("singleton correction")
        tolerant += corrected[1:]
        whole = check_schedule(exact, ['0', '1'])
        # A correction of weight >=2 has success below the split rule.
        # Singleton corrections are included in the tolerant pool above.
        order = ['0', '8'] if b <= 6 else ['0', '15', '14']
        fault = check_schedule(tolerant, order)
        if abs(exact[0].h-tolerant[0].h) > 2*ERROR:
            raise ArithmeticError("inconsistent class refinements")
        print(f"b={b:2d} exact {float(whole[0]):.9f}    tolerant {order} "
              + " ".join(f"{float(x):.9f}" for x in fault))


if __name__ == "__main__":
    check()
