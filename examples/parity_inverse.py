"""Inverse coverage checks. Run python3 -B examples/parity_inverse.py."""
from decimal import Decimal as D
from fractions import Fraction as F
from itertools import combinations
from math import comb, erf, isqrt, sqrt

from parity_continuum import Box, check, dense_gain, dense_test, g


def finite_gap():
    dense_test(Box("0.5"), Box("0.02"), Box("0.95"), 50000)
    # A count band of width 20000 sqrt(theta), a log band of width 60000.
    d = Box(1)/20000+Box(3)/60000
    err = 5*d-2*g(d)
    check(err.hi < D("0.0024"))
    check((dense_gain(Box("0.95"))+err).hi < D("0.475"))
    log_two = Box(2).log()
    check(log_two.hi < D("0.6932"))
    check((Box("0.219")+Box(2)/Box(1).exp()+2*log_two).hi < 3)
    # Coverage envelope and full-rank penalty.
    c, a, r = Box("1.382"), Box("1.38"), Box("0.69")
    check((1-a*(1-Box(-1).exp())).hi < D("0.2"))
    check((c-r).hi < (a*(-r).exp()).lo)
    cost = g(c-1)-(c-1)-g(c-r)+(c-r)
    check(cost.lo > D("0.197"))
    check((log_two+err-cost).hi < D("0.5"))
    # The three functions compared with zero here are concave in v.
    for x in ("0.68", "1.29"):
        v = Box(x)
        u = a*(1-(-v).exp())
        check(u.lo > min(D(x), D(1)))
        check((2*u-v).lo > D("0.68"))
        check(((2+v)*u-Box("2.55")*v).lo > 0)
    check(F(55, 100)-F(1, 63) > F(53, 100))
    print(f"Class error {err.hi:.7f} (rounded), rank penalty {cost.lo:.7f} (rounded)")


def price_bounds():
    print("Price   r      ratio >    response >")
    for price, root, ratio, response in [
        ("0.125", "0.25", "1.130", "0.130"),
        ("0.25", "0.35", "1.185", "0.185"),
        ("0.40", "0.55", "1.300", "0.364"),
        ("0.50", "0.69", "1.384", "0.560"),
        ("0.60", "0.80", "1.452", "0.715"),
        ("0.65", "0.90", "1.516", "0.857"),
    ]:
        r = Box(root)
        c = r/(1-(-r).exp())
        upper = (c/(c-1)).log()
        penalty = g(c-1)-(c-1)-g(c-r)+(c-r)
        check(c.lo > D(ratio))
        check(max((dense_gain(r)/r).hi, (Box(2).log()-penalty).hi) < D(price))
        fixed = min(r.lo, (Box(2)/upper-1).lo)
        check(max((c-1).lo, fixed) > D(response))
        print(f"{price:7s} {root:6s} {ratio:10s} {response}")


def simultaneous_tests():
    for price, root, density, gap in [("0.5", "0.1", "0.68", "0.05"),
                                      ("0.6", "0.2", "0.815", "0.10")]:
        r = Box(root)
        c = r/(1-(-r).exp())
        j = g(c-1)-(c-1)-g(c-r)+(c-r)
        check((c-1).lo > D(gap))
        check((-(c-1).log()-j).hi < Box(20).log().lo)
        discount = (-j).exp()
        floor = (Box(price).exp()/2-discount)/(1-discount)
        check(floor.lo > D(density))
        print(f"Price {price}, limiting density bound {floor.lo:.7f} (rounded)")
    check(F(68, 100)*F(36, 100)*F(4, 100) > F(97, 10000))


def overlap_law(n, k, l):
    """Unnormalized hypergeometric law of the overlap with a fixed l-set."""
    return {j: comb(l, j)*comb(n-l, k-j)
            for j in range(max(0, l+k-n), min(l, k)+1)}


def exact_tests():
    for n in range(2, 12):
        for k in range(1, n):
            for l in range(1, n):
                hist = overlap_law(n, k, l)
                direct = dict.fromkeys(hist, 0)
                for subset in combinations(range(n), k):
                    direct[sum(i < l for i in subset)] += 1
                check(hist == direct)
                den = comb(n, k)
                check(sum(hist.values()) == den)
                check(sum(j*w for j, w in hist.items())*n == k*l*den)
                check(sum((n*j-k*l)**2*w for j, w in hist.items())*(n-1)
                      == k*l*(n-k)*(n-l)*den)
    # Enumerate all possible lists on four indices, all observation masks.
    for hits in range(16):
        m = hits.bit_count()
        check(2*int(m > 0)-m <= int(m == 1))
        for mask in range(16):
            seen = sum((hits >> i & 1) and bool(hits & mask & ~(1 << i)) for i in range(4))
            check(seen <= 2*(m-int(m > 0)))


def single_hit():
    # One uniformly random balanced hit. Here the fresh hit probability
    # is exactly the response, since the planted experiment sees no rival.
    print("Single balanced hit, exact overlap probabilities (rounded)")
    print("   n   exact center     radius sqrt(n)/4")
    for n in (64, 256, 1024, 4096):
        hist = overlap_law(n, n//2, n//2)
        den = sum(hist.values())
        band = sum(w for j, w in hist.items() if abs(4*j-n) <= isqrt(n))
        print(f"{n:4d}   {hist[n//4]/den:.6f}         {band/den:.6f}")
    print(f"Gaussian limit in the band {erf(1/sqrt(2)):.6f} (illustration)")


if __name__ == "__main__":
    finite_gap()
    price_bounds()
    simultaneous_tests()
    exact_tests()
    single_hit()
    print("Inverse coverage checks passed.")
