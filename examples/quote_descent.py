"""Continuous portfolio critic for the hybrid acquisition quotes.

Run without arguments for the Lean example, or give a development replay
directory. With --priority, fill the probability budget in listed order.
Use --reverse to reverse iteration order. Output weights always use the
original order in "worlds".
The CLI checks the float portfolio and renormalized average mixture exactly
against the rational panel. Denominator sizes come from a separate exact
run. The theorem lower bound refers to exact iteration only. Comparing a
float result with that number gives no bound on floating-point error.
"""
import argparse
from fractions import Fraction as F
import json
from math import lcm
from pathlib import Path
from typing import NamedTuple

if __package__:
    from . import quote_audit as audit
else:
    import quote_audit as audit


HORIZONS = tuple(4**i for i in range(9))


class Candidate(NamedTuple):
    portfolio: tuple
    weights: tuple


def validate(rows, quote, tau):
    audit.validate(rows, quote)
    if type(tau) not in (int, F) or not 0 <= tau <= 1:
        raise ValueError("Expected rational tolerance in [0,1]")
    if any(not 0 <= x <= 1 for row in (*rows, quote) for x in row):
        raise ValueError("Expected unit-interval payoffs and quotes")


def rounded(portfolio, weights):
    """Recover the actual binary values and normalize the weights in ℚ."""
    mass = tuple(map(F, weights))
    total = sum(mass)
    if total <= 0 or any(w < 0 for w in mass):
        raise ValueError("Invalid mixture")
    return Candidate(tuple(map(F, portfolio)), tuple(w/total for w in mass))


def response(scores, unit, priority):
    """Raw scores, optionally capped by the mass left after earlier rows."""
    top = max(scores)
    r = [max(0, unit+(s-top)) for s in scores]
    if priority:
        remaining = unit
        for i, x in enumerate(r):
            r[i] = min(remaining, x)
            remaining -= r[i]
    return r


def _grid(rows, quote, wanted, tau):
    """Exact priority iteration using integer numerators at scale D^(2t).

    At the beginning of each step u, history and mass share the scale b.
    Prices and payoffs use D. Thus scores and weights use bD, predictions
    use bD², and multiplication alone lifts the other terms to bD².
    """
    d = lcm(tau.denominator, *(x.denominator for row in (*rows, quote) for x in row))
    rows = [[int(d*x) for x in row] for row in rows]
    columns = list(zip(*rows))
    quote = [int(d*x) for x in quote]
    tau = int(d*tau)
    b = 1
    u = [0]*len(quote)
    history = u.copy()
    mass = [0]*len(rows)
    for t in range(1, max(wanted)+1):
        scores = [sum(x*y for x, y in zip(u, row)) for row in rows]
        w = response(scores, b*d, True)
        for i, x in enumerate(w):
            mass[i] = d*(d*mass[i] + x)
        for j, col in enumerate(columns):
            history[j] = d*d*(history[j] + u[j])
            p = sum(x*y for x, y in zip(w, col))
            u[j] = d*(d*u[j] + b*quote[j] - tau*max(-b, min(b, u[j]))) - p
        b *= d*d
        if t in wanted:
            yield t, Candidate(tuple(F(2*x, b*t*t) for x in history),
                               tuple(F(x, b*t) for x in mass))


def trace(rows, quote, horizons, tau=0, *, exact=False, priority=False):
    """Emit (T, candidate) pairs in one pass.

    Exact proportional iteration is practical only at short horizons.
    Exact priority iteration stays on an integer grid. Float iteration
    converts the requested snapshots back to rational certificates.
    """
    validate(rows, quote, tau)
    horizons = tuple(horizons)
    if not horizons or any(type(t) is not int or t <= 0 for t in horizons):
        raise ValueError("Expected positive integer horizons")
    wanted = set(horizons)
    if priority and exact:
        yield from _grid(rows, quote, wanted, tau)
        return
    cast = F if exact else float
    rows = [tuple(map(cast, row)) for row in rows]
    columns = list(zip(*rows))
    quote = list(map(cast, quote))
    zero, one, tau = cast(0), cast(1), cast(tau)
    u = [zero]*len(quote)
    history = u.copy()
    mass = [zero]*len(rows)
    for t in range(1, max(wanted)+1):
        scores = [sum(x*y for x, y in zip(u, row)) for row in rows]
        r = response(scores, one, priority)
        if not priority:
            z = max(one, sum(r))
        for i, x in enumerate(r):
            mass[i] += x if priority else x/z
        for j, col in enumerate(columns):
            history[j] += u[j]
            prediction = sum(x*y for x, y in zip(r, col))
            if not priority:
                prediction /= z
            u[j] += quote[j] - prediction - tau*max(-one, min(one, u[j]))
        if t in wanted:
            h = tuple(2*x/(t*t) for x in history)
            w = tuple(x/t for x in mass)
            yield t, Candidate(h, w) if exact else rounded(h, w)


def check(rows, quote, candidate, tau=0):
    """Check the two rational certificates independently of the iteration and LP.

    The normalized portfolio gives the lower distance bound, the average
    mixture gives the upper bound. Worst profit is over the listed worlds.
    Robust profit deducts the exposure to a sup-norm perturbation of size tau.
    """
    validate(rows, quote, tau)
    h, w = candidate
    if any(type(x) not in (int, F) for x in (*h, *w)):
        raise ValueError("Expected rational certificates")
    if len(w) != len(rows) or sum(w) != 1 or min(w) < 0:
        raise ValueError("Expected one distribution over the panel")
    if len(h) != len(quote) or any(abs(x) > 2 for x in h):
        raise ValueError("Invalid portfolio")
    projection = tuple(sum(x*y for x, y in zip(w, col)) for col in zip(*rows))
    upper = max(abs(x-y) for x, y in zip(quote, projection))
    worst = min(sum(x*(v-y) for x, v, y in zip(h, quote, row)) for row in rows)
    norm = sum(map(abs, h))
    lower = max(F(0), F(worst, norm)) if norm else F(0)
    return dict(lower=lower, upper=upper, worst=worst, robust=worst-tau*norm, projection=projection)


def demo(root=None, tau=0, horizons=HORIZONS, *, priority=False, reverse=False):
    data = audit.demo(root)
    rows, q, d = data["rows"], data["hybrid"], data["distance"]
    ordered = rows[::-1] if reverse else rows
    right, union = (data["claims"].index(name) for name in ("right", "union"))
    steps = []
    for t, candidate in trace(ordered, q, horizons, tau, priority=priority):
        if reverse:
            candidate = candidate._replace(weights=candidate.weights[::-1])
        result = check(rows, q, candidate, tau)
        if not result["lower"] <= d <= result["upper"]:
            raise ValueError("Inconsistent distance certificates")
        p = result.pop("projection")
        benchmark = max(0, d-tau)**2 - F(6*len(q)+2, t)
        steps.append(dict(t=t, **candidate._asdict(), **result, right=p[right], union=p[union],
                          switch=q[right] < q[union] and p[union] < p[right],
                          theorem_lower=benchmark, meets_reference=result["robust"] >= benchmark))
    left = data["claims"].index("left")
    short = (2, 4, 8, 64, 256) if priority else (2, 4, 8)
    exact = trace(ordered, q, short, tau, priority=priority, exact=True)
    bits = {t: c.portfolio[left].denominator.bit_length() for t, c in exact}
    return dict(iteration="float", checks="rational", tau=F(tau), distance=d,
                rule="priority" if priority else "proportional", exact_left_denominator_bits=bits,
                exact_switch=data["switch"], claims=data["claims"], worlds=data["worlds"],
                iteration_order=data["worlds"][::-1] if reverse else data["worlds"], steps=steps)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path)
    parser.add_argument("--tau", type=F, default=F(0))
    parser.add_argument("--priority", action="store_true", help="Fill weights in listed world order")
    parser.add_argument("--reverse", action="store_true", help="Process worlds in reverse order")
    args = parser.parse_args()
    print(json.dumps(demo(args.root, args.tau, priority=args.priority, reverse=args.reverse),
                     default=str, sort_keys=True, separators=(",", ":")))
