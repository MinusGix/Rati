"""Evaluate the Gaussian curves in docs/SLT_ADAPTIVE_ODDS.md (requires SciPy).

The numerical approximations printed here are illustrations. The inequalities,
attainability and crossover statements are checked independently in Lean.
"""

from argparse import ArgumentParser
from math import exp, inf, isclose, isfinite, pi, sqrt

from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import erfcx


def density(z):
    """The density of |Z| on the half-line is also 1 / H(z)."""
    return sqrt(2 / pi) * exp(-z * z / 2)


def integrate(f, lo=0.0, hi=inf):
    return quad(f, lo, hi, epsabs=1e-13, epsrel=1e-13)[0]


def mean_fraction(c):
    return integrate(lambda z: density(z) * (c / (2 * (1 + z * z) + c)))


def selected_density(z, cap):
    p = density(z)
    return p / (1 + cap * p)


def balance(x, cap):
    """Expected selected loss minus the threshold, before normalization."""
    z0 = sqrt(x - 1)
    low = integrate(lambda z: (1 + z * z - x) * density(z), 0, z0)
    high = integrate(lambda z: (1 + z * z - x) * selected_density(z, cap), z0)
    return low + high


def cutoff(cap):
    return 2.0 if cap == 0 else brentq(balance, 1, 2, args=(cap,), xtol=1e-14)


def selected(cap, z0):
    """Compute the ratio of two integrals directly, splitting at z0."""
    def expectation(f):
        return integrate(lambda z: f(z) * density(z), 0, z0) + integrate(
            lambda z: f(z) * selected_density(z, cap), z0
        )

    return expectation(lambda z: 1 + z * z) / expectation(lambda z: 1)


def crossover(c):
    m = mean_fraction(c)
    # Use a ratio of weighted moments. This also covers c = 0, where m = 0.
    d = 1 + c / 2

    def weight(z):
        return density(z) * (d / (d + z * z))

    mass = integrate(weight)
    x = integrate(lambda z: (1 + z * z) * weight(z)) / mass
    check_close(mass, sqrt(pi / 2) * sqrt(d) * erfcx(sqrt(d / 2)))
    check_close(m, c / (2 * x + c))
    if not 1 < x < 2:
        raise ValueError("The crossover is outside floating-point resolution.")
    hi = 1.0
    while balance(x, hi) > 0:
        hi *= 2
    cap = brentq(lambda a: balance(x, a), 0, hi)
    return cap, x, m


def check_close(a, b):
    if not isclose(a, b, abs_tol=1e-10, rel_tol=1e-10):
        raise ArithmeticError(f"Independent calculations disagree ({a}, {b})")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--c", type=float, default=2, help="limiting scaled latent odds")
    parser.add_argument("--caps", type=float, nargs="+", default=[0, 4, 8, 16, 32, 64])
    args = parser.parse_args()
    c = args.c
    if not isfinite(c) or c <= 0 or any(not isfinite(x) or x < 0 for x in args.caps):
        parser.error("use finite positive c and nonnegative finite caps")
    cap, x, m = crossover(c)
    universal, harmonic, _ = crossover(0)
    z_star = sqrt(harmonic - 1)
    check_close(selected(universal, z_star), harmonic)
    check_close(selected(cap, sqrt(x - 1)), x)
    print(f"c = {c:g}    mean relative change = {m:.9g}    crossover = {cap:.10g}")
    print(f"universal cap = {universal:.8f}    |score| cutoff = {z_star:.8f}")
    print("scaled cap   |score| cutoff   fixed at cap   adaptive optimum")
    caps = {*args.caps, cap}
    if not isclose(universal, cap, rel_tol=1e-7):
        caps.add(universal)
    for a in sorted(caps):
        v = cutoff(a)
        z0 = sqrt(v - 1)
        check_close(selected(a, z0), v)
        fixed = c / (2 * selected(a, 0) + c)
        best = c / (2 * v + c)
        print(f"{a:10.7g}   {z0:14.6f}   {fixed:12.7g}   {best:16.7g}")


if __name__ == "__main__":
    main()
