"""Score both numerical gains and measured decisions at the frozen price.

Raw heartbeats and exact fractions in the JSON, configured heartbeats
rounded to six decimal places in forecasts.csv. A positive forecast
compares Buy to the named baseline before observing any deployment bill.
"""
from collections import Counter
import csv
from fractions import Fraction
import io
import json
from math import sqrt

if __package__:
    from . import value_experiment as trial, purchase_report as report, value_thresholds
else:
    import value_experiment as trial
    import purchase_report as report
    import value_thresholds

v, b, p, ex, act = trial.v, trial.b, trial.p, trial.ex, trial.act
METHODS = ("constant", "tree", "alternative", "selected")
TREES = ("portfolio", "binary")


def estimates(r, j, fit, policy):
    """Tree cells store all four gains relative to Pass, including unchosen plans."""
    tree = policy[TREES[j]]
    leaf = v.policy.choose(tree["model"], r.inputs[2][1:])[1]
    cell = tree["cells"][str(leaf)]
    delta = Fraction(cell["sums"][2] - cell["sums"][j], len(cell["members"]))

    def pred(k):
        return v.predict(fit["candidates"][k]["models"][j], r.inputs)

    return dict(constant=pred(0), tree=delta, alternative=pred(fit["alternative"][j]),
                selected=pred(fit["selected"][j]))


def scores(y, forecasts, groups):
    """Treat a tie as a pass. Regret is for the two fixed actions at control prices."""
    b.require(y and len(y) == len(forecasts) == len(groups), "Unpaired forecasts")
    errors = [p-t for p, t in zip(forecasts, y)]
    wrong = [(p > 0) != (t > 0) for p, t in zip(forecasts, y)]
    squared = sum(e*e for e in errors)
    absolute = sum(map(abs, errors))
    gains = sum(t for t, pred in zip(y, forecasts) if pred > 0)
    missed = sum(max(0, t) for t in y) - gains
    b.require(missed == sum(abs(t) for t, error in zip(y, wrong) if error)
              and missed <= absolute and missed**2 <= sum(wrong)*squared,
              "Unexplained threshold regret")
    pieces = Counter()
    for g, e in zip(groups, errors):
        pieces[g] += e*e
    n = len(y)
    return dict(n=n, mean=str(Fraction(sum(y), n)), prediction=str(Fraction(sum(forecasts), n)),
                squared=str(Fraction(squared, n)), absolute=str(Fraction(absolute, n)),
                positive=sum(t > 0 for t in y), predicted_positive=sum(t > 0 for t in forecasts),
                correct=n-sum(wrong), regret=missed, replay=gains,
                group_sse={g: str(s) for g, s in pieces.items()})


def deletion(table):
    """Does lower squared error than the constant survive removing each group?"""
    sse = {k: {g: Fraction(t) for g, t in row["group_sse"].items()} for k, row in table.items()}
    difference = {g: sse["constant"][g] - t for g, t in sse["selected"].items()}
    total = sum(difference.values())
    return {g: str(total-t) for g, t in difference.items()}


def detail(panel, entry, live, ref, j, values):
    name = trial.ARMS[j]
    arm = live["arms"][name]
    fallback = ref["arms"][v.REFERENCES[j]]
    delta = v.policy.utility(arm)-v.policy.utility(fallback)
    replay = entry.gains[j] if values["selected"] > 0 else 0
    return dict(panel=panel, family=entry.family, group=entry.group, reference=v.REFERENCES[j],
                requests=len(ref["lines"]), target=entry.gains[j],
                **{k: str(value) for k, value in values.items()},
                action=p.FIXED[arm["action"]], setup=arm["setup"], prediction_fee=arm["fee"],
                replay=replay, live=delta, premium=replay-delta,
                extra=len(arm["accepted"])-len(fallback["accepted"]),
                uses=len(arm["used"]))


def study(panel, examples, raw, rows, fit, policy):
    joint = report.paired_controls(rows, raw, trial.ARMS)
    observations = list(v.observations(raw, examples))
    predictions, entries = {}, []
    for j, ref in enumerate(v.REFERENCES):
        y = [r.gains[j] for r in observations]
        values = [estimates(r, j, fit, policy) for r in observations]
        groups = [o.group for o in observations]
        metrics = {k: scores(y, [a[k] for a in values], groups) for k in METHODS}
        details = [detail(panel, r, live, base, j, terms) for r, live, base, terms
                   in zip(observations, rows, raw, values, strict=True)]
        entries.extend(details)
        measured = report.paired(joint, trial.ARMS[j], ref)
        replay, live = metrics["selected"]["replay"], measured["net"]
        b.require(replay == sum(x["replay"] for x in details) and
                  live == sum(x["live"] for x in details) and all(
                      (x["action"] == "buy") == (Fraction(x["selected"]) > 0) for x in details),
                  "Different predicted and billed policy")
        predictions[ref] = dict(metrics=metrics, savings_after_deletion=deletion(metrics),
                                measured=measured, premium=replay-live)
    return dict(summary=report.summary(joint, p.FIXED, trial.ARMS),
                vs_matched=report.paired(joint, "value", "matched"),
                prediction=predictions, entries=entries,
                measurements={r["family"]: r["digest"] for r in rows},
                controls={r["family"]: r["digest"] for r in raw})


def csv_text(entries):
    out = io.StringIO()
    writer = csv.DictWriter(out, fieldnames=entries[0], lineterminator="\n")
    writer.writeheader()
    for row in entries:
        values = ("target", *METHODS, "setup", "prediction_fee", "replay", "live", "premium")
        writer.writerow({**row, **{k: f"{float(Fraction(row[k])/1000):.6f}" for k in values}})
    return out.getvalue()


def reserve_controls(raw, rows, triggers, fit):
    block = dict(splits=dict(test=report.summary(raw, p.FIXED, p.LIVE)),
                 signals=report.signals(raw, fit))
    activation = report.activation(rows, triggers, act.FIXED, act.LIVE, raw, subgroups=False)
    for item, data in ((block, raw), (activation, rows)):
        item["measurements"] = {r["family"]: r["digest"] for r in data}
    return dict(block=block, activation=activation)


def verify(root, create=False):
    models, fit, trees, triggers = trial.lock(root)
    out = root / "value"
    trial.certify(out)
    policy = json.loads((root / "fit.json").read_bytes())
    result = dict(overlap=trial.reserve.audit())
    tables, entries = {}, []
    for panel, source in zip(trial.PANELS, (root, root / "prospective", out), strict=True):
        cases = trial.cases(panel)
        raw = p.load(source / "test", cases, trees)
        data = trial.load(out / panel, cases, models, raw)
        result[panel] = study(panel, cases, raw, data, fit, policy)
        tables[panel] = data
        entries.extend(result[panel]["entries"])
        if panel == "reserve":
            extra = act.runner.load(out / "activation/test", cases, triggers, raw)
            result["controls"] = reserve_controls(raw, extra, triggers, policy)
            tables["controls"] = list(ex.signatures(raw)), list(act.signatures(extra))
    value_thresholds.certify(out, result, trial.PANELS, create)
    ex.persist(out / "results.json", result, create)
    path = out / "forecasts.csv"
    if create:
        with path.open("x") as f:
            f.write(csv_text(entries))
    else:
        b.require(path.read_bytes() == csv_text(entries).encode(), "Forecast export changed")
    for key in ("block", "activation"):
        report.brief(result["controls"][key])
    for panel in trial.PANELS:
        part = result[panel]
        report.brief(dict(splits={panel: part["summary"]}))
        for ref, pred in part["prediction"].items():
            print(" Buy vs", ref, "RMSE", {k: round(sqrt(float(Fraction(a["squared"])))/1000, 3)
                                          for k, a in pred["metrics"].items()})
    return fit["selected"], tables


def compare(first, second):
    chosen, a = verify(first)
    other, c = verify(second)
    b.require(a["controls"] == c["controls"], "Different independent control decisions or proofs")
    print("Selected models", chosen, other)
    for panel in trial.PANELS:
        changed = []
        for r, s in zip(a[panel], c[panel], strict=True):
            b.require(r["family"] == s["family"], "Different deployment files")
            for k in trial.ARMS:
                x, y = r["arms"][k], s["arms"][k]
                if x["action"] != y["action"]:
                    changed.append((r["family"], k))
                else:
                    b.require(all(x[t] == y[t] for t in ("purchase", "primary", "accepted", "used")),
                              "Same decision gave different proof outcomes")
        print(panel, len(changed), "changed live decisions", changed)
    print("Rebuilt both sets of forecasts and checked every deployed numerator and outcome")
