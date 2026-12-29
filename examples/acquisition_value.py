"""Learn two numerical acquisition forecasts from development bills only.

Estimate the utility of Buy minus Direct and of Buy minus Pass. Validation
uses squared error, independently for each contrast. All fitting, scoring,
serialization and sign decisions are rational or integral. See
Rati.Bridge.AcquisitionValue and examples.ValueCertificate for optimality.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import lcm

if __package__:
    from . import activation_policy as signals
else:
    import activation_policy as signals

b, ex = signals.b, signals.ex
p, policy = ex.p, ex.policy
REFERENCES = ("direct", "pass")
WIDTHS = (1, 23, 47, 17)  # includes the unpenalized intercept
STRENGTHS = ((100, 1), (10, 1), (1, 1), (1, 10), (1, 100))


@dataclass(frozen=True)
class Observation:
    family: str
    group: str
    split: str
    inputs: tuple
    gains: tuple


def observe(offer, request):
    """Intercept, offer, first request and the one-hot overlap vocabulary."""
    x = tuple(policy.observe(offer, request))
    signal = signals.signal(2, offer, request, 1)
    return ((1,), (1, *x[:22]), (1, *x), (1, *(int(i == signal) for i in range(16))))


def observations(rows, cases):
    for row, case in zip(rows, cases, strict=True):
        offer, first = case["plan"]["goals"][:2]
        inputs = observe(offer["header"], first["header"])
        b.require(inputs[2] == (1, *row["first"]) and tuple(map(len, inputs)) == WIDTHS and
                  all(row[k] == case[k] for k in ("family", "split", "group")), "Unpaired forecast")
        buy = policy.utility(row["arms"]["buy"])
        gains = tuple(buy - policy.utility(row["arms"][ref]) for ref in REFERENCES)
        yield Observation(row["family"], row["group"], row["split"], inputs, gains)


def product(x, y):
    return sum(a*c for a, c in zip(x, y, strict=True))


def penalty(features, strength):
    """Return the integer multiplier and diagonal for the regularized loss.

    Divide by the multiplier to get the ordinary sum of squared errors plus
    lambda times the training sum of squared deviations for each coefficient
    (at least one even for a constant column).
    """
    n = len(features)
    a, c = strength
    b.require(n and a > 0 and c > 0, "Nonpositive scale")
    sums = [n*product(col, col) - sum(col)**2 for col in zip(*features, strict=True)]
    b.require(all(x[0] == 1 for x in features), "Need an intercept")
    return n*c, [0] + [a*max(n, t) for t in sums[1:]]


def solve(matrix, right):
    """Fraction-free Gaussian elimination for a positive definite system.

    The positive leading principal minors allow a fixed pivot order. All
    right hand sides share the same design. Check every exact division.
    """
    n = len(matrix)
    b.require(n and len(right) == n and right[0] and
              all(len(row) == n for row in matrix) and
              all(len(row) == len(right[0]) for row in right), "Nonrectangular system")
    a = [list(x) + list(y) for x, y in zip(matrix, right, strict=True)]
    divisor = 1
    for j in range(n):
        pivot = a[j][j]
        b.require(pivot > 0, "Nonpositive pivot")
        for i in range(j+1, n):
            for k in range(j+1, len(a[j])):
                q, r = divmod(pivot*a[i][k] - a[i][j]*a[j][k], divisor)
                b.require(r == 0, "Inexact elimination")
                a[i][k] = q
            a[i][j] = 0
        divisor = pivot
    for col in range(n, len(a[0])):
        beta = [Fraction()]*n
        for i in range(n-1, -1, -1):
            beta[i] = Fraction(a[i][col] - product(a[i][i+1:n], beta[i+1:]), a[i][i])
        denom = lcm(*(x.denominator for x in beta))
        nums = [int(x*denom) for x in beta]
        b.require(all(product(row, nums) == v[col-n]*denom for row, v in zip(matrix, right)),
                  "Normal equation failed")
        yield dict(numerator=nums, denominator=denom)


def valid(models):
    b.require(len(models) == len(REFERENCES), "Missing value models")
    for m in models:
        b.require(b.nat(m["scope"]) and m["scope"] < len(WIDTHS) and
                  len(m["numerator"]) == WIDTHS[m["scope"]] and b.nat(m["denominator"]) and
                  m["denominator"] > 0 and all(type(k) is int for k in m["numerator"]),
                  "Malformed value model")


def numerator(model, inputs):
    return product(model["numerator"], inputs[model["scope"]])


def predict(model, inputs):
    return Fraction(numerator(model, inputs), model["denominator"])


def candidate(train, validation, scope, strength):
    x = [r.inputs[scope] for r in train]
    y = [r.gains for r in train]
    scale, diag = penalty(x, strength)
    cols = list(zip(*x, strict=True))
    targets = list(zip(*y, strict=True))
    h = [[scale*product(v, u) + (diag[i] if i == j else 0) for j, u in enumerate(cols)]
         for i, v in enumerate(cols)]
    z = [[scale*product(v, u) for u in targets] for v in cols]
    models = [dict(scope=scope, **a) for a in solve(h, z)]
    valid(models)
    certs, losses = [], []
    for j, model in enumerate(models):
        certs.append(dict(x=x, y=targets[j], multiplier=scale, penalty=diag,
                          numerator=model["numerator"], denominator=model["denominator"]))
        loss = sum((predict(model, r.inputs)-r.gains[j])**2 for r in validation)
        losses.append(str(loss))
    return dict(scope=scope, strength=list(strength), models=models, squared=losses), certs


def fit(rows):
    train = [x for x in rows if x.split == "train"]
    validation = [x for x in rows if x.split == "val"]
    b.require(train and validation and len(rows) == len(train)+len(validation)
              and {x.group for x in train}.isdisjoint(x.group for x in validation)
              and len({r.family for r in rows}) == len(rows), "Invalid development split")
    choices = [(0, (1, 1))] + [(s, k) for s in (1, 2, 3) for k in STRENGTHS]
    candidates, inputs = [], []
    for scope, strength in choices:
        item, cases = candidate(train, validation, scope, strength)
        candidates.append(item)
        inputs.extend(cases)

    def best(j, start):
        return min(range(start, len(candidates)), key=lambda i: Fraction(candidates[i]["squared"][j]))

    selected = [best(j, 0) for j in range(len(REFERENCES))]
    alternative = [best(j, 1) for j in range(len(REFERENCES))]
    models = [candidates[k]["models"][j] for j, k in enumerate(selected)]
    recorded = dict(selected=selected, alternative=alternative, candidates=candidates)
    return recorded, models, inputs
