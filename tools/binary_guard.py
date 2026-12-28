"""Deterministic guard for docs/SLT_ROUNDING.md.

The decision procedure uses the Python standard library. The exhaustive
small-row check uses NumPy and SciPy for posterior quadrature. Real-valued
scores and target probabilities here use floating point. Lean proves the
bounds separately in exact arithmetic.
"""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from math import ceil, exp, expm1, fsum, isfinite, log, log1p, sqrt


LOG_CAP = -log1p(exp(-2))


def saddle_share(p):
    """Solve the saddle equation in s = -log(b) by bisection."""
    if not isfinite(p) or p <= 0:
        raise ValueError("the power must be finite and positive")
    lo, hi = 0.5, 1.0
    for _ in range(60):
        s = (lo + hi) / 2
        term = p / expm1(p * s) if p * s < 700 else 0
        if 1 / s + term > 2:
            lo = s
        else:
            hi = s
    return exp(-(lo + hi) / 2)


def rounded_block(scores, probabilities):
    """Return a binary vector in input order, resolving score ties by index."""
    if len(scores) != len(probabilities):
        raise ValueError("scores and probabilities must have the same length")
    chosen = [0] * len(scores)
    error = Fraction(0)
    for j in sorted(range(len(scores)), key=lambda i: -abs(scores[i])):
        u = probabilities[j]
        if not 0 <= u <= 1:
            raise ValueError("invalid retention probability")
        # Keep the running discrepancy exact for the given binary floats.
        error += Fraction(u)
        chosen[j] = int(2 * error > 1)
        error -= chosen[j]
    return chosen


class Guard:
    """Use r:1:rho prior weights. The rule never takes rho as input."""

    def __init__(self, design, p, r=1.0, free=None):
        self.d = tuple(design)
        if any(not abs(x) <= 1 for x in self.d):
            raise ValueError("design entries must lie in [-1, 1]")
        self.b = saddle_share(p)
        self.t = 2 + fsum(x * x for x in self.d)
        if not isfinite(r) or r <= 0:
            raise ValueError("r must be finite and positive")
        self.scale = self.t * (2 * log(r) + log(self.t))
        if self.scale <= 0:
            raise ValueError("this example assumes r * sqrt(t) > 1")
        self.rate = min(1.0, 1 / log(self.t))
        if free is None:
            free = min(len(self.d), ceil((p / 4) * log(self.t) / -LOG_CAP))
        if not isinstance(free, int) or not 0 <= free <= len(self.d):
            raise ValueError("invalid number of free choices")
        self.k = free

    def target(self, score):
        x = score * score / self.scale
        return (1 - self.rate) * (x <= self.b**2) + self.rate * max(0.0, 1 - x)

    def block(self, fixed):
        """Vary just the first k choices, keeping the observed suffix."""
        if len(fixed) != len(self.d) - self.k:
            raise ValueError("wrong suffix length")
        base = fsum((2 * a - 1) * d for a, d in zip(fixed, self.d[self.k:]))
        prefix = self.d[:self.k]
        scores = [
            base + fsum((2 * a - 1) * d for a, d in zip(bits, prefix))
            for bits in product((0, 1), repeat=self.k)
        ]
        target = [self.target(s) for s in scores]
        return scores, target, rounded_block(scores, target)

    def retain(self, record):
        if len(record) != len(self.d) or any(a not in (0, 1) for a in record):
            raise ValueError("need one binary choice per design entry")
        index = 0
        for a in record[:self.k]:
            index = 2 * index + int(a)
        return bool(self.block(record[self.k:])[2][index])


def reports(design, scores, r, rho, p, order):
    """B0 and Ap by folding the likelihood at x and -x, then integrating."""
    import numpy as np
    from scipy.special import roots_legendre

    nodes, weights = roots_legendre(order)
    # Smooth the log singularity and the fractional powers near zero.
    s = (1 + nodes) / 2
    x, dx = s**8, weights * 4 * s**7
    base = dx / np.cosh(np.outer(x, design)).prod(axis=1)
    mass = base * (1 - rho * np.log(x))
    loss = base * (x**p + rho / p * (-np.expm1(p * np.log(x))))
    folded = np.cosh(np.outer(scores, x))
    evidence = folded @ mass
    return np.array([evidence, folded @ loss]) / (r + evidence)


def exhaustive(design, p, r, free, odds):
    """Average over all fair binary records. Reuse the same rule for all odds."""
    import numpy as np

    guard = Guard(design, p, r, free)
    n, k = len(design), guard.k
    blocks = [guard.block(s) for s in product((0, 1), repeat=n - k)]
    scores, target, chosen = np.array(blocks).transpose(1, 0, 2)
    # Independent check of the discrepancy for every ordered prefix.
    order = np.argsort(-abs(scores), axis=1, kind="stable")
    errors = np.take_along_axis(target - chosen, order, axis=1).cumsum(axis=1)
    if np.max(abs(errors)) > 0.5 + 1e-10:
        raise ArithmeticError("prefix discrepancy exceeded half an atom")
    cap = exp(k * LOG_CAP)
    print(f"n={n}, t={guard.t:.6g}, k={k}, completions={2**k}, gap bound={cap:.6g}")
    print("      rho    target gap    binary gap   |gap error|   max share error")
    levels, reverse = np.unique(abs(scores.ravel()), return_inverse=True)
    for rho in odds:
        values = reports(design, levels, r, rho, p, 96)
        np.testing.assert_allclose(
            values, reports(design, levels, r, rho, p, 160), rtol=1e-9, atol=1e-12
        )
        f = values[:, reverse].reshape((2, *scores.shape))
        local_error = abs((f * (target - chosen)).sum(axis=2)) / f.sum(axis=2)
        if np.max(local_error) > cap / 2 + 1e-10:
            raise ArithmeticError("a conditional share exceeded its rounding bound")
        totals = f.sum(axis=(1, 2))
        shares = [(f * h).sum(axis=(1, 2)) / totals for h in (target, chosen)]
        a, b = [x[0] - x[1] for x in shares]
        err = max(abs(shares[0] - shares[1]))
        if err > cap / 2 + 1e-10 or abs(a - b) > cap + 1e-10:
            raise ArithmeticError("a global rounding bound failed")
        print(f"{rho:9.3g}  {a:12.7f}  {b:12.7f}  {abs(a-b):12.7f}  {err:16.7f}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=12, help="row length, 1 to 16")
    parser.add_argument("--power", type=float, default=0.25)
    parser.add_argument("--null", type=float, default=1.0)
    parser.add_argument("--free", type=int, help="override the logarithmic block size")
    parser.add_argument("--odds", type=float, nargs="+", default=[0.0, 0.01, 1.0, 100.0])
    args = parser.parse_args()
    if not 1 <= args.n <= 16 or any(not isfinite(x) or x < 0 for x in args.odds):
        parser.error("use a row length from 1 to 16 and finite nonnegative latent odds")
    # Dyadic multipliers deliberately produce ties at several score levels.
    design = [(1.0, 0.75, -0.5, 0.25)[i % 4] for i in range(args.n)]
    try:
        exhaustive(design, args.power, args.null, args.free, args.odds)
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
