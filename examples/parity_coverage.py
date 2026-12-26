"""Checks for PARITY_COVERAGE.md. Run python3 -B examples/parity_coverage.py."""
from decimal import Decimal as D
from fractions import Fraction as F
from math import prod

from parity_continuum import Box, check, dense_gain, dense_test


def cut_counts(left, right, a, b):
    """Score all unordered decompositions of one named cloud exactly."""
    n = left + right
    cloud = (1 << n) - 1
    region = (1 << left) - 1

    def density(mask):
        # X is the sum of the two restricted Poisson densities.
        return int(mask & ~region == 0)/b + int(mask & region == 0)/a

    above = boundary = 0
    for x in range(1 << n):
        y = cloud ^ x
        if x > y:
            continue
        score = a*b*density(x)*density(y)/(2 if n else 4)
        above += score > F(1, 2)
        boundary += score == F(1, 2)
        if (x, y) == (region, cloud ^ region) or (y, x) == (region, cloud ^ region):
            check(score >= F(1, 2))
    check(boundary == int(left > 0 and right > 0))
    check(above == (1 << max(0, left-1) if not right else int(not left)))


def cut_test():
    for n in range(13):
        for k in range(n+1):
            cut_counts(k, n-k, F(1, 8), F(1, 512))
    # theta = 12 log 2, with a quarter of the interval on the left.
    # Also check a larger nearly balanced example with integer binary exponents.
    for i, j in [(3, 9), (14, 26), (90, 110)]:
        a, b = F(1, 2**i), F(1, 2**j)
        s = (1-a)*(1-b)
        extra = (1-a)**2*b/(2*a)
        w = 1-s+extra
        compatible = 1-((1-a)**2+(1-b)**2)/4
        check(1 <= s+w < F(3, 2))
        for budget in [F(0), F(1, 2), F(1), F(3, 2)]:
            hit = min(s, max(0, budget-w))
            check(min(1, budget)-w <= hit <= min(1, budget))
        print(f"theta = {i+j} log 2, cross hits at unit budget {float(1-w):.9f}, "
              f"independent compatibility {float(compatible):.9f}")


def short_list():
    check(Box("0.815").log().hi < D("-0.204"))
    check((1+(Box(370)/815).log()).hi < D("0.211"))
    check(Box("2.5").log().lo > D("0.91"))
    check(Box(2).log().hi < D("0.6932"))
    check(Box(20).log().lo > 1)
    check(F(95, 100)*(F(1, 2)+F(1, 5)-F(6932, 10000)) > F(64, 10000))
    six = prod(1-i*F(185, 1000) for i in range(1, 6))
    check(six > F(44, 10000))
    check(F(44, 10000)-15*F(1, 100000) > F(42, 10000))
    print(f"Six-way lower bound before rounding {float(six):.10f}")


def exceptional_edges():
    dense_test(Box("0.5"), Box("0.02"), Box("0.95"), 50000)
    # Extra event of mass 1/20000 on top of the random threshold error.
    d = Box(12)/50000 + Box(1)/20000
    error = 5*d+d*(Box(2)/(d*d)).log()+Box("3e-12")
    check(error.hi < D("0.0064"))
    check((dense_gain(Box("0.95"))+error).hi < D("0.475"))
    # Poisson count deviation of 5% and low p. The exponential is
    # largest at theta = 50000.
    tail = 2*(-Box(50000)*Box("0.05")*Box("0.05")/Box("2.1")).exp()
    check((tail+Box(1)/25000).hi < D("0.00005"))
    # |log X - theta/2| <= 1.5 * max(log(50000), log(100000/2)).
    check((Box("1.5")*Box(50000).log()).hi < 17)


if __name__ == "__main__":
    cut_test()
    short_list()
    exceptional_edges()
    print("Coverage, compatibility, and interval checks passed.")
