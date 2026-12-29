"""A single lottery over lemma choices for several possible workload mixes.

Rows are per-file averages for a workload. The prover can randomize over
complete action tables before a file starts. The opponent chooses a row
without seeing that random draw. No assumption on relative row frequencies
is needed. Use exact fractions and certify against *all* action tables.
"""
from fractions import Fraction
from math import lcm

if __package__:
    from . import alternative_policy as ap
else:
    import alternative_policy as ap

require = ap.b.require
MENUS = ("purchase", "joint")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def probability(xs):
    return all(x >= 0 for x in xs) and sum(xs) == 1


def restricted_game(matrix):
    """Maximize the least row payoff by mixing the supplied columns.

    Add a constant so every entry of M is positive. Solve max sum(y)
    subject to M^T y <= 1 and y >= 0. Unit slack variables give the
    initial basis. The final slack prices give the dual column weights.
    The common objective scales both solutions to probability vectors.
    """
    n = len(matrix)
    require(n and matrix[0] and all(len(row) == len(matrix[0]) for row in matrix),
            "Empty or ragged game")
    m = len(matrix[0])
    offset = 1-min(map(min, matrix))
    rows = [[Fraction(row[j]+offset) for row in matrix] +
            [Fraction(i == j) for i in range(m)] + [Fraction(1)] for j in range(m)]
    objective = [Fraction(-1)]*n + [Fraction(0)]*(m+1)
    basis = list(range(n, n+m))
    while True:
        entering = next((k for k, a in enumerate(objective[:-1]) if a < 0), None)
        if entering is None:
            break
        # Bland's rule on both indices, including pivots of length zero.
        _, _, leaving = min((r[-1]/r[entering], basis[i], i) for i, r in enumerate(rows)
                            if r[entering] > 0)
        pivot = rows[leaving][entering]
        unit = [a/pivot for a in rows[leaving]]
        for i, row in enumerate([*rows, objective]):
            if i != leaving and row[entering]:
                multiple = row[entering]
                row[:] = [a-multiple*x for a, x in zip(row, unit, strict=True)]
        basis[leaving], rows[leaving] = entering, unit
    scale = objective[-1]
    prior = [Fraction(0)]*n
    for k, row in zip(basis, rows, strict=True):
        if k < n:
            prior[k] = row[-1]/scale
    mix = [x/scale for x in objective[n:n+m]]
    value = 1/scale-offset
    require(probability(prior) and probability(mix)
            and min(dot(row, mix) for row in matrix) == value
            and max(dot(prior, col) for col in zip(*matrix, strict=True)) == value,
            "Invalid restricted game solution")
    return value, prior, mix


def combine(tables, weights):
    """Convert a mean of per-file returns into an integral activation table."""
    require(tables and probability(weights), "Invalid panel mixture")
    rates = [Fraction(w, len(t["seen"])) for t, w in zip(tables, weights, strict=True)]
    scale = lcm(*(r.denominator for r in rates))
    factors = [int(scale*r) for r in rates]
    merged = dict(seen=[row for t in tables for row in t["seen"]])
    for k in ("expand", "buy"):
        merged[k] = [dot(factors, col) for col in zip(*(t[k] for t in tables), strict=True)]
        merged[k+"_cost"] = [factor*c for t, factor in zip(tables, factors, strict=True)
                             for c in t[k+"_cost"]]
    return merged, scale


def nested(actions, mass):
    """Use one uniform threshold per file. The two resources take opposite ends.

    A threshold in (0, p] buys lookup at a signal with expansion probability
    p. A threshold in (1-q, 1] buys its lemma with probability q. This preserves
    every marginal action and minimizes both setup probabilities on every file.
    """
    require(probability(mass) and actions and all(a in (0, 1, 2) for row in actions for a in row),
            "Not a lottery")
    limits = []
    for column in zip(*actions, strict=True):
        left, right = (sum(w for a, w in zip(column, mass, strict=True) if a == k)
                       for k in (1, 2))
        require(left+right <= 1, "Overlapping actions")
        limits.append((left, 1-right))
    ends = sorted({0, 1, *(p for pair in limits for p in pair)})
    plans = [[1 if t <= low else 2 if t > high else 0 for low, high in limits]
             for t in ends[1:]]
    return plans, [y-x for x, y in zip(ends[:-1], ends[1:], strict=True)]


def units(law):
    """Store a law as integer multiplicities, normalized by their sum."""
    den = lcm(*(Fraction(x).denominator for x in law))
    return [int(x*den) for x in law]


def probabilities(counts):
    require(counts and all(ap.b.nat(n) for n in counts) and sum(counts) > 0, "Invalid weights")
    return [Fraction(n, sum(counts)) for n in counts]


def column(tables, reference, a):
    return [Fraction(ap.table_value(t, a)-r, len(t["seen"]))
            for t, r in zip(tables, reference, strict=True)]


def certify(tables, reference, menu, cert):
    """Check the attained floor and a global bound without running simplex."""
    actions = cert["actions"]
    width = len(tables[0]["buy"])
    mass = probabilities(cert["mass"])
    prior = probabilities(cert["weights"])
    n, d = cert["num"], cert["den"]
    require(menu in MENUS and type(n) is int and type(d) is int and d > 0
            and len(actions) == len(mass) and all(mass)
            and all(len(a) == width and all(ap.b.nat(s) and s <= 2 and
                    (s != 1 or menu == "joint") for s in a) for a in actions), "Invalid strategy")
    v = Fraction(n, d)
    cols = [column(tables, reference, a) for a in actions]
    scores = [dot(mass, row) for row in zip(*cols, strict=True)]
    require(min(scores) == v and dot(prior, scores) == v, "Invalid robust guarantee")
    merged, scale = combine(tables, prior)
    restricted = ap.restrict(merged, menu, False)
    avg = sum(w*Fraction(r, len(t["seen"]))
              for w, r, t in zip(prior, reference, tables, strict=True))
    optimum = ap.certify(restricted, actions[0], cert["allocation"])
    require(scale == cert["scale"] and Fraction(optimum, scale)-avg == v
            and all(dot(prior, col) == v for col in cols), "Invalid robust upper bound")
    return scores


def robust(tables, reference, menu):
    """Column generation. A min cut separates all 3^width pure responses.

    Any strict improvement at the opponent's weights is a new column.
    At equality the dual allocation is valid against every response,
    including any lottery missing from our restricted game.
    """
    require(menu in MENUS and tables, "Unknown robust action menu")
    actions = [[0]*len(tables[0]["buy"])]
    matrix = [[x] for x in column(tables, reference, actions[0])]
    while True:
        value, prior, mass = restricted_game(matrix)
        merged, scale = combine(tables, prior)
        best = ap.optimum(merged, menu)
        col = column(tables, reference, best["actions"])
        gap = dot(prior, col)-value
        if gap == 0:
            break
        require(gap > 0 and best["actions"] not in actions, "No separating response")
        for r, x in zip(matrix, col, strict=True):
            r.append(x)
        actions.append(best["actions"])
    plans, weights = nested(actions, mass)
    cert = dict(num=value.numerator, den=value.denominator, weights=units(prior), scale=scale,
                actions=plans, mass=units(weights), allocation=best["proof"], columns=len(actions))
    scores = certify(tables, reference, menu, cert)
    require(all(new >= dot(row, mass) for new, row in zip(scores, matrix, strict=True)),
            "Coupling made some panel worse")
    return cert


def compact(fit):
    return {k: fit[k] for k in ("actions", "proof", "value")}


def suite(tables):
    """Two menus, and two different references for each menu."""
    panels = [dict(table=t, **{k: compact(ap.optimum(t, k)) for k in MENUS}) for t in tables]
    result = dict(panels=panels)
    pooled, unit = combine(tables, probabilities([len(t["seen"]) for t in tables]))
    require(unit == len(pooled["seen"]), "Wrong pooled normalization")
    for k in MENUS:
        result[k] = dict(pooled=compact(ap.optimum(pooled, k)),
                         gain=robust(tables, [0]*len(tables), k),
                         regret=robust(tables, [item[k]["value"] for item in panels], k))
    return result
