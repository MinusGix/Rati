"""Rational checks for the noisy parity minimax proof in docs/NOISY_PARITY.md.

Run with python3 examples/noisy_parity_bounds.py. No external packages.
The checks certify the scalar inequalities used by the analytic argument.
"""

from dataclasses import dataclass
from fractions import Fraction as Q


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __rmul__(self, scale):
        a, b = scale * self.lo, scale * self.hi
        return Interval(min(a, b), max(a, b))


def series(x, terms=16):
    """Enclose log(x) for 1 <= x <= 2 with a geometric tail bound."""
    if not 1 <= x <= 2:
        raise ValueError(x)
    z = (x - 1) / (x + 1)
    end = 2 * terms + 1
    lo = 2 * sum(z**i / i for i in range(1, end, 2))
    return Interval(lo, lo + 2 * z**end / (end * (1 - z*z)))


L = series(Q(2))
ZERO = Interval(Q(0), Q(0))


def log(x, terms=16):
    x = Q(x)
    if x <= 0:
        raise ValueError(x)
    exponent = 0
    while x < 1:
        x *= 2
        exponent -= 1
    while x > 2:
        x /= 2
        exponent += 1
    log_two = L if terms == 16 else series(Q(2), terms)
    return series(x, terms) + exponent * log_two


def F(x):
    return ZERO if x == 1 else (x - 1) * log(1 - x)


def h(x):
    return F(x) + F(1 - x)


def gain(k, t):
    u = min(t, k)
    return Q(1, 4) * (t * log(4*k) + 4*F(t/4) - F(t) - F(u) - F(t-u))


def positive(name, interval):
    if interval.lo <= 0:
        raise ArithmeticError(name)
    # Round the certified lower endpoint downward to six decimals.
    whole, decimal = divmod(interval.lo * 10**6 // 1, 10**6)
    print(f"{name:<42} >= {whole}.{decimal:06d}")


def check():
    cap = Q(4, 3) * L
    positive("h(0.18) exceeds 2 log(2)/3", h(Q(18, 100)) - Q(2, 3)*L)
    positive("third entry above one half", 2*h(Q(1, 4)) - cap)
    positive("tail at least one quarter", h(Q(1, 8)) + h(Q(1, 4)) - cap)
    positive("tail endpoint", h(Q(3, 20)) + h(Q(1, 4)) - cap)
    # Upper bounds on cell capacity and small-event size, upper bound
    # on 4T and lower bound on I - T, respectively.
    regimes = [
        (Q(1, 2), Q(3, 5), 2*h(Q(15, 100)), L - Q(3, 2)*h(Q(15, 100))),
        (Q(17, 40), Q(3, 5), cap, L - Q(3, 2)*h(Q(17, 100))),
        (Q(83, 200), Q(11, 20), cap, ZERO),
    ]
    for k, b, ceiling, slack in regimes:
        if not (k <= b <= 2*k and 2*b < 2 and b <= Q(3, 5)):
            raise ValueError((k, b))
        for t in (b, Q(7, 5)):
            positive(f"K={k}  middle event at t={t}",
                     h((t+k)/2) + h((t-k)/2) - ceiling)
        for t in (k, b):
            positive(f"K={k}  gain margin at t={t}", slack - gain(k, t))
    # The unique crossover and the selected example, in nats.
    positive("below crossover", 2*L - 3*h(Q("0.17395")))
    positive("above crossover", 3*h(Q("0.17396")) - 2*L)
    p = Q("0.046")
    positive("fair tie improves on constant", L - h(p) - h(p/2))
    for label, v in [("AND", Q(1, 2)*h(p)), ("fair tie", h(p/2)),
                     ("original", h(p)), ("constant", L - h(p))]:
        print(f"p=0.046  {label:<10} {float(v.lo):.9f}")


if __name__ == "__main__":
    check()
