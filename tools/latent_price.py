"""Numerical checks for docs/SLT_LATENT_PRICE.md. Requires NumPy and SciPy.

Use n independent fair signs and discount multipliers d = n ** (-alpha).
The decimals, finite-sample quadrature and tail cutoffs are illustrative.
Lean proves the limits separately for general designs.
"""

from argparse import ArgumentParser
from math import erf, exp, inf, isclose, log, pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import dawsn, ndtri, roots_legendre
from scipy.stats import binom


def check_close(a, b):
    if not isclose(a, b, abs_tol=1e-10, rel_tol=1e-10):
        raise ArithmeticError(f"Independent calculations disagree ({a}, {b})")


def shift(z):
    """Twice the expected log absolute value under N(z, 1)."""
    def integrand(u):
        return 2 * log(u) * (
            exp(-0.5 * (u - z) ** 2) + exp(-0.5 * (u + z) ** 2)
        ) / sqrt(2 * pi)

    value = sum(
        quad(integrand, a, b, epsabs=1e-12, epsrel=1e-12)[0]
        for a, b in [(0, 1), (1, inf)]
    )
    check_close(value, -np.euler_gamma - log(2) + 4 * quad(dawsn, 0, z / sqrt(2))[0])
    return value


def risks(n, d, t, scores, order):
    """Integrate the folded likelihood in the local coordinate u = sqrt(t) x."""
    nodes, weights = roots_legendre(order)
    # A fourth power softens the logarithmic singularity at u = 0.
    s = 0.5 * (nodes + 1)
    limit = min(sqrt(t), 32)
    u = limit * s**4
    w = weights * (2 * limit) * s**3
    log_cosh = np.log1p(2 * np.sinh(0.5 * d * u / sqrt(t)) ** 2)
    base = w * np.exp(-n * log_cosh)
    log_u = np.log(u)
    out = []
    for batch in np.array_split(scores, (len(scores) + 511) // 512):
        values = np.cosh(batch[:, None] * u) * base
        mass = values.sum(axis=1)
        direct = (values * (u**2 / t)).sum(axis=1) / mass
        twice_factor = log(t) - 2 * (values * log_u).sum(axis=1) / mass
        out.append((1 - direct) / twice_factor)
    return np.concatenate(out)


def finite_row(n, alpha):
    d = n ** (-alpha)
    t = 2 + n * d**2
    # Fold the two signs of the score. Omit counts beyond ten standard deviations.
    counts = np.arange((n + 1) // 2, min(n, int(n / 2 + 5 * sqrt(n))) + 1)
    p = binom.pmf(counts, n, 0.5) * np.where(2 * counts == n, 1, 2)
    check_close(p.sum(), 1)
    p /= p.sum()
    scores = d * (2 * counts - n) / sqrt(t)
    loss = risks(n, d, t, scores, 192)
    np.testing.assert_allclose(loss, risks(n, d, t, scores, 128), rtol=1e-9, atol=1e-12)
    mean = p @ loss
    correction = log(t) * (log(t) * mean - 1)
    print(f"{n:9d}  {t:12.4f}  {mean:11.7f}  {correction:12.7f}  "
          f"{p[loss < mean].sum():11.7f}  {p[loss < 1/log(t)].sum():14.7f}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--alpha", type=float, default=0, help="discount exponent in [0, 1/2)")
    parser.add_argument("--rows", type=int, nargs="+", default=[100, 10000, 1000000])
    parser.add_argument("--targets", type=float, nargs="+", default=[0.1, 0.5, 0.9])
    args = parser.parse_args()
    if not 0 <= args.alpha < 0.5 or any(n <= 0 for n in args.rows):
        parser.error("use 0 <= alpha < 0.5 and positive row lengths")
    if any(not 0 < q < 1 for q in args.targets):
        parser.error("target probabilities must be strictly between zero and one")

    print("limit prob.   |score| cutoff   price correction")
    for target in args.targets:
        b = -ndtri((1 - target) / 2)
        print(f"{target:11.8f}   {b:14.8f}   {shift(b):16.8f}")
    for value in [-np.euler_gamma, 0]:
        b = brentq(lambda z: shift(z) - value, 0, 3)
        print(f"{erf(b/sqrt(2)):11.8f}   {b:14.8f}   {value:16.8f}")
    print(f"\nalpha = {args.alpha:g}")
    print("        n             t       mean L    correction    P(L<mean)    P(L<1/log t)")
    for n in args.rows:
        finite_row(n, args.alpha)


if __name__ == "__main__":
    main()
