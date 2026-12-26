"""Enclose the phase bounds in docs/PARITY_CONTINUUM.md.

Run python3 -B examples/parity_continuum.py from Rati. Only the Python
standard library is used. No search over a finite menu of optimizers.
"""
from decimal import Decimal as D, getcontext
from math import factorial

getcontext().prec = 40


class Box:
    """Outward arithmetic. Decimal exp and ln are correctly rounded."""

    def __init__(self, lo, hi=None):
        self.lo = D(lo)
        self.hi = D(hi) if hi is not None else self.lo
        if not self.lo <= self.hi:
            raise ArithmeticError((lo, hi))

    def __add__(self, other):
        b = box(other)
        return Box((self.lo+b.lo).next_minus(), (self.hi+b.hi).next_plus())

    __radd__ = __add__

    def __neg__(self):
        return Box(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) + (-self)

    def __mul__(self, other):
        b = box(other)
        p = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Box(min(p).next_minus(), max(p).next_plus())

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = box(other)
        if b.lo <= 0:
            raise ArithmeticError("nonpositive divisor")
        return self * Box((1/b.hi).next_minus(), (1/b.lo).next_plus())

    def exp(self):
        return Box(self.lo.exp().next_minus(), self.hi.exp().next_plus())

    def log(self):
        if self.lo <= 0:
            raise ArithmeticError("nonpositive logarithm")
        return Box(self.lo.ln().next_minus(), self.hi.ln().next_plus())


def box(x):
    return x if isinstance(x, Box) else Box(x)


def g(x):
    return x*x.log()


def sparse_cap(t):
    return 2*t/(1-(-t).exp()) - 1 - (2+t).log()


def parity_cap(t):
    v = t.exp()
    return 1 - (1+v).log() - g(v) + g(v-1)


def priority_bound(t):
    """Lower bound on the crossing of the first-point even rule with W."""
    v = t.exp()
    s = (v+(-t).exp())/2-1
    gain = g(1+v-s)-g(1+v) + t*g(1+s/t+t/2)
    # Other odd sizes have nonnegative terms, so truncate from below.
    power = t
    for j in range(3, 12, 2):
        power = power*t*t
        var = t*t*j/((j+1)**2*(j+2))
        gain += power/factorial(j)*(g(1+t/(j+1))+var/(2*(1+t)))
    return gain/s


def certify(lo, hi):
    """Adaptive bisection on exact decimal endpoints, including both ends."""
    if priority_bound(Box(lo, hi)).lo > D("0.5"):
        return 1
    if hi-lo < D("1e-11"):
        raise ArithmeticError(("priority witness", lo, hi))
    mid = (lo+hi)/2
    return certify(lo, mid) + certify(mid, hi)


def check(condition):
    if not condition:
        raise ArithmeticError("phase boundary not separated")


def dense_gain(s):
    return s*(2*s).log()+g(1-s)


def dense_test(price, start, end, theta):
    # The errors exp(-theta/8) and theta*exp(-theta/8) are below
    # 1e-12 here and decrease on the remaining half-line.
    check(theta >= 50000)
    eps = Box("1e-12")
    check((theta*(-Box(theta)/8).exp()).hi < eps.lo)
    d = Box(12)/theta
    error = 5*d+d*(Box(2)/(d*d)).log()+3*eps
    check((24*start+6*eps).hi < price.lo)
    for s in (start, end):
        check((error-price*s).hi < 0)
        check((dense_gain(s)+error-price*s).hi < 0)
    print(f"price {price.lo}, intensity >= {theta}, any non-whole winner "
          f"must split more than {end.lo*100}% of trials")


if __name__ == "__main__":
    half = Box("0.5")
    check(parity_cap(Box("0.03")).lo > D("0.125"))
    check(sparse_cap(Box("0.32")).hi < half.lo)
    # For unnormalized split mass <= 0.05 use sqrt(0.05/2) < 0.159.
    check((1-Box(2).log()+Box("0.159")+Box("0.025")).hi < half.lo)
    check((Box("0.05")*(-Box("0.58")).exp()).lo > D("0.027"))
    print("Parity forced through 0.03 at price 1/8. Whole through 0.32 at 1/2.")
    count = certify(D("0.58"), D("1.52"))
    print(f"Priority beats whole throughout [0.58, 1.52] at 1/2 ({count} intervals).")
    for t in ("0.58", "1", "1.52"):
        check(priority_bound(Box(t)).lo > half.lo)
        print(f"intensity {t}, switch >= {priority_bound(Box(t)).lo:.10f} (rounded)")
    dense_test(half, Box("0.02"), Box("0.95"), 50000)
    dense_test(Box("0.125"), Box("0.005"), Box("0.8"), 1000000)
