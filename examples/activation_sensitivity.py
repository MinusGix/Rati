"""How much can the weight of a training block change a learned activation set?

Run after fitting. This uses development data only, with no effect on the
deployed policy. See Rati/Bridge/ActivationShift.lean for the endpoint test.
"""
import argparse
from collections import Counter
from dataclasses import replace
from fractions import Fraction
from math import lcm
from pathlib import Path
import subprocess

if __package__:
    from . import activation_policy as ap
else:
    import activation_policy as ap

ex, b = ap.ex, ap.b


def scale(block, factor):
    return replace(block, setup=block.setup*factor, gains=tuple(a*factor for a in block.gains))


def endpoint(data, scope, i, fraction):
    """Multiply by n times the denominator, common to the entire objective."""
    a, c = fraction.numerator, fraction.denominator
    return ap.panel([scale(x, c-a + (len(data)*a if i == j else 0))
                     for j, x in enumerate(data)], scope)


def radius(data, scope, active):
    """Largest r preserving optimality for (1-r) uniform + r arbitrary.

    Every violation witnesses a strictly smaller candidate radius. At that
    crossing the old and new triggers tie. Finite sets ensure termination.
    Reducing the radius preserves all earlier endpoint inequalities.
    """
    baseline = ap.panel(data, scope)
    base = ap.value(baseline, active)
    b.require(ap.optimal(baseline)["reward"] == base, "Nonoptimal reference")
    current = Fraction(1)
    steps = []
    for i, row in enumerate(data):
        here = ap.panel([row], scope)
        while True:
            shifted = endpoint(data, scope, i, current)
            other = ap.optimal(shifted)
            if other["reward"] == ap.value(shifted, active):
                break
            challenger = other["active"]
            gap = base-ap.value(baseline, challenger)
            lift = ap.value(here, challenger)-ap.value(here, active)
            b.require(gap >= 0 and lift > 0, "No separating witness")
            crossing = Fraction(gap, gap+len(data)*lift)
            b.require(crossing < current, "Radius did not decrease")
            steps.append(dict(block=row.family, active=challenger, margin=gap,
                              lift=lift, crossing=str(crossing)))
            current = crossing
    results = []
    for i in range(len(data)):
        table = endpoint(data, scope, i, current)
        cert = ap.optimal(table)
        # The minimizing flow may pick another optimum in a tie. Certify the actual fit.
        cert["active"] = active
        ap.certify(table, active, cert["allocation"])
        results.append(cert)
    by_block = [ap.panel([r], scope)["gross"] for r in data]
    challenger = None
    if steps:
        last = steps[-1]
        challenger = dict(index=next(i for i, r in enumerate(data) if r.family == last["block"]),
                          active=last["active"])
    return (dict(radius=str(current), active=active, witness=steps[-1] if steps else None, steps=steps),
            dict(base=baseline, byBlock=by_block, active=active, challenger=challenger,
                 num=current.numerator, den=current.denominator,
                 checks=results))


def attribution(data, scope, active):
    """Distinguish a singleton's training value from its marginal value given the rest."""
    panel = ap.panel(data, scope)
    value = ap.value(panel, active)
    result = {}
    for j in active:
        singleton = ap.value(panel, [j])
        without = ap.value(panel, [s for s in active if s != j])
        shared = sum(a for a, labels in zip(panel["cost"], panel["seen"], strict=True)
                     if j in labels and set(active).intersection(labels) != {j})
        b.require(value-without == singleton+shared, "Invalid shared-cost attribution")
        result[str(j)] = dict(singleton=singleton, gross=panel["gross"][j], shared=shared,
                              incremental=value-without,
                              blocks=sum(j in row for row in panel["seen"]),
                              requests=sum(r.signals[scope].count(j) for r in data))
    return result


def analyze(data, model):
    scope, active = model["scope"], model["shared"]
    train, val = ([r for r in data if r.split == k] for k in ("train", "val"))
    sensitivity, evidence = radius(train, scope, active)
    counts = Counter(x.group for x in train)
    common = lcm(*counts.values())
    equal = [scale(x, common//counts[x.group]) for x in train]
    balanced = ap.optimal(ap.panel(equal, scope))["active"]
    training = {}
    for group in sorted(counts):
        other = [x for x in train if x.group != group]
        training[group] = ap.optimal(ap.panel(other, scope))["active"]
    candidates = [ap.optimal(ap.panel(train, k))["active"] for k in range(len(ap.WIDTHS))]
    selection = {}
    for group in sorted({x.group for x in val}):
        other = [x for x in val if x.group != group]
        rewards = [ap.value(ap.panel(other, k), ids) for k, ids in enumerate(candidates)]
        selection[group] = max(range(len(rewards)), key=rewards.__getitem__)
    return dict(shift=sensitivity, balanced=balanced, removed=training, selection=selection,
                training=attribution(train, scope, active),
                validation=attribution(val, scope, active)), evidence


def study(root, create):
    data = [ap.extract(root, case) for part in ("anchors", "dev") for case in ex.phase_cases(part)]
    fit = ap.fit(data)
    out = root / "activation"
    ex.persist(out / "fit.json", fit, False)
    result, evidence = analyze(data, fit["model"])
    ex.persist(out / "shift.json", result, create)
    path = out / "endpoints.json"
    ex.persist(path, evidence, create)
    subprocess.run(["lake", "env", "lean", "-j1", "--run", "examples/ActivationCertificate.lean",
                    "--endpoints", str(path.resolve())], cwd=b.ROOT, check=True)
    print("Certified endpoint radius", result["shift"]["radius"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("report", "verify"))
    parser.add_argument("root", type=Path)
    args = parser.parse_args()
    study(args.root, args.action == "report")


if __name__ == "__main__":
    main()
