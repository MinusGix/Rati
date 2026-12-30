"""Audit the effect of a uniform extra charge on the option to buy.

The original setup has already been subtracted from y. A negative t is
a subsidy. Only the decision threshold changes. There is no new fitting,
live search, observation cost or repricing of proofs in this calculation.
"""
from fractions import Fraction as Q
import json
import subprocess

if __package__:
    from . import acquisition_value as v
else:
    import acquisition_value as v

b = v.b


def regret(y, p, t):
    """The decision at equality is the reference action."""
    return max(0, y-t) - (y-t if p > t else 0)


def area(y, p):
    """Compute twice both integrals independently by exact midpoints."""
    cuts = sorted({Q(0), Q(y), Q(p)})
    total, positive = Q(0), Q(0)
    for low, high in zip(cuts, cuts[1:]):
        val = 2*(high-low)*regret(y, p, (high+low)/2)
        total += val
        if low >= 0:
            positive += val
    b.require(total == (p-y)**2 and positive == (max(0, p)-y)**2 - max(0, -y)**2
              and 0 <= positive <= total, "Unexpected threshold area")
    return total, positive


def fee_range(y, selected, constant):
    """Extrema of selected gain minus constant gain over t >= 0.

    At a breakpoint equal to a prediction the decision has already
    switched to the reference action. The supremum or infimum can also be
    approached from below. Track both values and their locations.
    """
    b.require(y and len(y) == len(selected) == len(constant), "Different action panels")
    events = {}
    for gain, a, c in zip(y, selected, constant):
        for pred, sign in ((a, 1), (c, -1)):
            if pred > 0:
                fixed, count = events.get(pred, (0, 0))
                events[pred] = fixed + sign*gain, count + sign
    raw = sum(t for t, _ in events.values())
    slope = sum(n for _, n in events.values())
    points = [(raw, 0, "at")]
    for fee, (cash, count) in sorted(events.items()):
        points.append((raw-fee*slope, fee, "below"))
        raw, slope = raw-cash, slope-count
        points.append((raw-fee*slope, fee, "at"))
    b.require(raw == slope == 0, "Nonzero tail at arbitrarily high charges")

    # Reconstruct every endpoint independently from the original offers.
    # On each open interval the contrast is affine. These one-sided
    # limits, the attained values and the constant tail exhaust the extrema.
    def direct(fee, below):
        def utility(preds):
            return sum(gain-fee for gain, pred in zip(y, preds, strict=True)
                       if pred > fee or (below and pred == fee))
        return utility(selected)-utility(constant)

    endpoints = [(direct(0, False), 0, "at")]
    for t in sorted(x for x in set(selected) | set(constant) if x > 0):
        endpoints.extend([(direct(t, True), t, "below"), (direct(t, False), t, "at")])
    b.require(points == endpoints, "Fee sweep disagrees with direct endpoint evaluation")

    def describe(point):
        z, t, side = point
        return dict(net=str(z), fee=str(t), side=side)

    return dict(now=points[0][0], infimum=describe(min(points, key=lambda x: x[0])),
                supremum=describe(max(points, key=lambda x: x[0])))


def audit(metrics, entries):
    y = [q["target"] for q in entries]
    aggregate, inputs, forecasts = {}, [], {}
    for name, results in metrics.items():
        predictions = [Q(q[name]) for q in entries]
        forecasts[name] = predictions
        total, positive = Q(0), Q(0)
        for gain, pred in zip(y, predictions):
            a, c = area(gain, pred)
            total += a
            positive += c
            inputs.append(dict(y=gain, numerator=pred.numerator, denominator=pred.denominator))
        b.require(total == len(y)*Q(results["squared"]) and
                  sum(regret(g, p, 0) for g, p in zip(y, predictions)) == results["regret"],
                  "Forecast and fee losses disagree")
        aggregate[name] = dict(nonnegative=str(positive/len(y)), subsidy=str((total-positive)/len(y)))
    compare = {base: fee_range(y, forecasts["selected"], forecasts[base])
               for base in ("constant", "tree")}
    for k, r in compare.items():
        b.require(r["now"] == metrics[k]["regret"] - metrics["selected"]["regret"],
                  "Fee-zero action value differs")
        diff = Q(aggregate[k]["nonnegative"]) - Q(aggregate["selected"]["nonnegative"])
        b.require((diff <= 0 or Q(r["supremum"]["net"]) > 0)
                  and (diff >= 0 or Q(r["infimum"]["net"]) < 0), "Inconsistent dominance")
    return dict(twice_mean_area=aggregate, selected_vs=compare), inputs


def certify(out, result, panels, create):
    inputs = []
    for panel in panels:
        part = result[panel]
        for reference, item in part["prediction"].items():
            rows = [r for r in part["entries"] if r["reference"] == reference]
            item["thresholds"], tests = audit(item["metrics"], rows)
            inputs.extend(tests)
    path = out / "thresholds.json"
    v.ex.persist(path, inputs, create)
    proc = subprocess.run(["lake", "env", "lean", "-j1", "--run", "examples/ThresholdCertificate.lean",
                           str(path.resolve())], cwd=b.ROOT, capture_output=True, text=True)
    b.require(not proc.returncode, proc.stdout + proc.stderr)
    b.require(json.loads(proc.stdout) == dict(checked=len(inputs)), "Missing fee case")
    print("Checked", len(inputs), "pairs of threshold areas in Lean", flush=True)
