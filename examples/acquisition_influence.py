"""Explain a frozen ridge forecast in terms of the training files.

    python3 -B examples/acquisition_influence.py why --family Data/ENat/Monoid
    python3 -B examples/acquisition_influence.py write STUDY
    python3 -B examples/acquisition_influence.py verify STUDY

Use no deployment labels to compute weights. Keep selection, design and
penalty fixed. Varying the price in *training labels* is distinct from
repricing a deployed action or adding a fee to Buy. See AcquisitionInfluence.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import subprocess

if __package__:
    from . import value_demo as demo
else:
    import value_demo as demo

trial, v, b, ex = demo.study, demo.v, demo.b, demo.ex


def responses(rows, strength):
    """Solve H r_i = m x_i for all unit targets, with one elimination."""
    n = len(rows)
    m, diag = v.penalty(rows, strength)
    cols = list(zip(*rows, strict=True))
    h = [[m*v.product(a, c) + (diag[i] if i == j else 0)
          for j, c in enumerate(cols)] for i, a in enumerate(cols)]
    rhs = [[m*x for x in col] for col in cols]
    return [dict(x=rows, y=[int(i == k) for k in range(n)], multiplier=m,
                 penalty=diag, **result)
            for i, result in enumerate(v.solve(h, rhs))]


def weights(basis, row):
    """Evaluate each training file's coefficient in the new prediction."""
    h = [Q(v.product(r["numerator"], row), r["denominator"]) for r in basis]
    b.require(sum(h) == 1, "Intercept was not preserved")
    return h


def pooled(rows, strength, row):
    """Independent weight formula for the intercept and single-indicator model."""
    def signal(x):
        b.require(x[0] == 1 and x[1:].count(1) == 1 and set(x) <= {0, 1}, "Not a partition")
        return x.index(1, 1)

    m, diag = v.penalty(rows, strength)
    which = [signal(x) for x in rows]
    shrink = [Q(t, m*which.count(j)+t) for j, t in enumerate(diag[1:], 1)]
    mass = sum(shrink[i-1] for i in which)
    s = signal(row)
    result = [(shrink[s-1]*shrink[i-1]/mass +
               Q(m if i == s else 0, m*which.count(s)+diag[s])) for i in which]
    b.require(min(result) >= 0 and sum(result) == 1, "Bad pooling weights")
    return result


def explain(h, train, labels):
    """Sharp effects of independent perturbations of the training targets."""
    b.require(h and len(h) == len(train) == len(labels) and sum(h) == 1,
              "Mismatched or non-affine weights")
    contributions = [q*y for q, y in zip(h, labels, strict=True)]
    price = sum(contributions)
    negative = sum(max(0, -q) for q in h)
    amp = sum(map(abs, h))
    b.require(amp == 1 + 2*negative and amp >= 1, "Wrong weight norm")
    distance = Q(abs(price), amp)
    # Move each target by at most distance to attain the zero boundary.
    step = Q(price, amp)
    perturbed = [y + (-step if q > 0 else step if q < 0 else 0)
                 for q, y in zip(h, labels, strict=True)]
    b.require(v.product(h, perturbed) == 0 and
              max(abs(y-z) for y, z in zip(labels, perturbed)) == distance,
              "Predicted boundary was not attained")

    def largest(key):
        j = key(range(len(train)), key=lambda i: contributions[i])
        return dict(family=train[j], weight=str(h[j]), gain=labels[j],
                    contribution=str(contributions[j]))

    return dict(prediction=str(price), negative=str(negative), amplification=str(amp),
                distance=str(distance), minimum=largest(min), maximum=largest(max),
                outside_span=not min(labels) <= price <= max(labels))


def observe(case):
    return v.observe(*(g["header"] for g in case["plan"]["goals"][:2]))


def margin(row, ref):
    return len(row["arms"]["buy"]["accepted"]) - len(row["arms"][ref]["accepted"])


def repriced(prediction, target, slope, count):
    """Re-fit the same design at 5,000, four million more raw units per proof."""
    delta = 1000*(5000 - v.policy.PRICE)
    changed = prediction + delta*slope
    return dict(slope=str(slope), target=target, count=count,
                forecast_5000=str(changed), target_5000=target + delta*count,
                turns_off=prediction > 0 and changed <= 0)


def basis_for(train, fit, j, cache):
    candidate = fit["candidates"][fit["selected"][j]]
    scope = candidate["scope"]
    strength = tuple(candidate["strength"])
    x = tuple(r.inputs[scope] for r in train)
    key = x, strength
    if key not in cache:
        cache[key] = (sum(len(t) for _, t in cache.values()), responses(x, strength))
    index, basis = cache[key]
    return scope, strength, index, basis


def analyze(root, cache):
    """Verify every decomposition against its live policy and fixed outcomes."""
    dev = ex.development(root)
    training = [r for r in dev if r["split"] == "train"]
    data = list(v.observations(dev, demo.cases()))
    train = [d for d in data if d.split == "train"]
    names = [q.family for q in train]
    out = root / "value"
    fit = json.loads((out / "fit.json").read_bytes())
    models = json.loads((out / "policy.json").read_bytes())
    trees = json.loads((root / "policy.json").read_bytes())
    results = json.loads((out / "results.json").read_bytes())
    study = {}
    for j, ref in enumerate(v.REFERENCES):
        scope, strength, index, basis = basis_for(train, fit, j, cache)
        if scope == 3:
            # Check even vocabulary entries never observed at deployment.
            for i in range(1, v.WIDTHS[scope]):
                indicator = [1]+[int(k == i) for k in range(1, v.WIDTHS[scope])]
                b.require(weights(basis, indicator) == pooled(basis[0]["x"], strength, indicator),
                          "Pooling formula differs from exact ridge coefficients")
        labels = [q.gains[j] for q in train]
        counts = [margin(r, ref) for r in training]
        # An independent fit directly to proof counts checks all price slopes.
        count_train = [v.Observation(q.family, q.group, q.split, q.inputs, (n, n))
                       for q, n in zip(train, counts, strict=True)]
        fitted, _ = v.candidate(count_train, [], scope, strength)
        slope_model = fitted["models"][j]
        panels = {}
        for key, folder in zip(trial.PANELS, (root, root / "prospective", out), strict=True):
            cases = trial.cases(key)
            rows = trial.p.load(folder / "test", cases, trees)
            live = [z for z in results[key]["entries"] if z["reference"] == ref]
            files = {}
            for c, row, z in zip(cases, rows, live, strict=True):
                x = observe(c)
                h = weights(basis, x[scope])
                details = explain(h, names, labels)
                estimate = v.predict(models[j], x)
                slope = v.product(h, counts)
                b.require(c["family"] == row["family"] == z["family"] and
                          details["prediction"] == z["selected"] == str(estimate) and
                          slope == v.predict(slope_model, x) and z["target"] ==
                          v.policy.utility(row["arms"]["buy"])-v.policy.utility(row["arms"][ref]),
                          "Weight decomposition does not reproduce forecast or target")
                files[c["family"]] = dict(details, **repriced(
                    estimate, z["target"], slope, margin(row, ref)))
            b.require(len(files) == len(cases), "Duplicate influence record")
            panels[key] = files
        study[ref] = dict(start=index, scope=scope, strength=strength, gains=labels,
                          counts=counts, train=names, panels=panels)
    return study


def verify(root, create):
    cache = {}
    answers = {str(i): analyze(root / f"replay{i}", cache) for i in (1, 2)}
    cases = [c for _, block in cache.values() for c in block]
    path = root / "influence-cases.json"
    ex.persist(path, cases, create)
    proc = subprocess.run(["lake", "env", "lean", "-j1", "--run", "examples/ValueCertificate.lean",
                           str(path.resolve())], cwd=b.ROOT, text=True, capture_output=True)
    b.require(not proc.returncode, proc.stdout + proc.stderr)
    b.require(json.loads(proc.stdout) == dict(checked=len(cases), unique=len(cases)),
              "Expected a unique solution for each unit target")
    ex.persist(root / "influence.json", answers, create)
    print("Verified", len(cases), "unit fits in Lean and all forecast decompositions")


def why(family):
    """Show the largest contributions using only the compact ledger."""
    all_cases = [c for key in trial.PANELS for c in trial.cases(key)] + demo.cases()
    case, = [c for c in all_cases if c["family"] == family]
    data = demo.data(demo.LEDGER.read_text())
    train = [q for q in data if q.split == "train"]
    fit, models, _ = v.fit(data)
    x, cache = observe(case), {}
    print(family, "with", len(train), "training files")
    for j, ref in enumerate(v.REFERENCES):
        scope, _, _, basis = basis_for(train, fit, j, cache)
        h = weights(basis, x[scope])
        target = v.predict(models[j], x)
        result = explain(h, [q.family for q in train], [q.gains[j] for q in train])
        b.require(result["prediction"] == str(target), "Unexplained forecast")
        print(f"Buy vs {ref}  forecast {float(target/1000):+.3f}  "
              f"weight norm {float(Q(result['amplification'])):.3f}  "
              f"distance to zero {float(Q(result['distance'])/1000):.3f} configured heartbeats")
        for k in ("maximum", "minimum"):
            item = result[k]
            print(f"  {item['family']}  {float(Q(item['weight'])):+.4f} × "
                  f"{item['gain']/1000:+.3f} = {float(Q(item['contribution'])/1000):+.3f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("why", "write", "verify"))
    parser.add_argument("root", nargs="?", type=Path)
    parser.add_argument("--family")
    args = parser.parse_args()
    if args.action == "why":
        if args.root:
            parser.error("Provide only --family for a forecast explanation")
        why(args.family or "Data/ENat/Monoid")
    else:
        if not args.root or args.family:
            parser.error("Supply a study root for the complete influence check")
        verify(args.root, args.action == "write")


if __name__ == "__main__":
    main()
