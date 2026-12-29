"""Grouped retraining after removing the two paired counts from the offer.

This follow-up was prompted by a feature in the already frozen portfolio.
It never replaces the original. Both portfolios are charged in a new
paired deployment, with one Pass ablation and all original block controls.

    python3 -B examples/invariant_experiment.py lock RUN
    python3 -B examples/invariant_experiment.py screen RUN
    python3 -B examples/invariant_experiment.py first RUN
    python3 -B examples/invariant_experiment.py report RUN
"""
import argparse
import json
from pathlib import Path

if __package__:
    from . import prospective_experiment as follow, purchase_presentation as presentation
else:
    import prospective_experiment as follow
    import purchase_presentation as presentation

b, ex, p, report = follow.b, follow.ex, follow.p, follow.report
policy, req = p.policy, follow.act.req
ARMS = ("original", "stable", "matched")


def reduced(x):
    """Keep all other features, including request counts and the original words."""
    b.require(len(x) == len(policy.FEATURES) and x[0] >= 2*x[19], "Invalid offer counts")
    return [x[0]-2*x[19], *x[1:19], 0, *x[20:]]


def fit(rows):
    b.require({r["split"] for r in rows} == {"train", "val"}, "Non-development data")
    train, validation = (policy.points([dict(r, first=reduced(r["first"])) for r in rows
                                        if r["split"] == s], p.FIXED) for s in ("train", "val"))
    return policy.select(policy.Trainer(train), validation, p.MENUS[0])


def validate(models):
    b.require(len(models) == 2, "Need original and invariant portfolios")
    # Only the two choices that occur in the selected trees are implemented here.
    for model in models:
        policy.validate(model, (0, 2))


def lock(root, create=False):
    """Reconstruct original fitting inputs without consulting any test outcome."""
    rows, _, original = ex.lock(root)
    out = root / "invariant"
    trained = fit(rows)
    policies = [original[0], trained["model"]]
    validate(policies)
    if create:
        out.mkdir(exist_ok=False)
    for name, data in (("fit", trained), ("policy", policies)):
        ex.persist(out / f"{name}.json", data, create)
    code = ("InvariantBenchmark.lean", "invariant_experiment.py", "request_benchmark.py")
    receipt = dict(ex.environment(code), block=b.sha(root / "lock.json"),
                   challenge=b.sha(root / "prospective/lock.json"),
                   proof=b.sha(b.ROOT / "Rati/Bridge/OfferInvariance.lean"),
                   fit=b.sha(out / "fit.json"), policy=b.sha(out / "policy.json"))
    ex.persist(out / "lock.json", receipt, create)
    print("Frozen paired policies", receipt["policy"], flush=True)
    return policies


def account(models, name, goals, rows):
    x = policy.observe(goals[0]["header"], goals[1]["header"])
    original = name == "original"
    plan, leaf = policy.choose(models[0 if original else 1], x if original else reduced(x))
    if name == "matched" and plan == 2:
        plan = 1
    return req.account(rows, [(plan, leaf if i == 0 else None) for i in range(len(goals)-1)])


def decode(case, models, rows):
    return req.decode(case, models, rows, ARMS, account)


runner = req.Runner("examples/InvariantBenchmark.lean", validate, decode)


def cases(key):
    b.require(key in ("screen", "first"), "Unknown panel")
    return ex.phase_cases("test") if key == "screen" else follow.panel.cases()


def study(raw, data, examples, models, trees, trained):
    joint = report.paired_controls(data, raw, ARMS)
    changed = []
    for r, ref, case in zip(data, raw, examples, strict=True):
        a, s, m = (r["arms"][k] for k in ARMS)
        base = ref["arms"]["portfolio"]
        b.require(a["purchase"] == base["purchase"] and a["labels"] == [base["leaf"]]
                  and s["active"] == m["active"] and s["labels"] == m["labels"],
                  "Wrong original policy or unmatched control")
        if a["purchase"] != s["purchase"]:
            changed.append(r["family"])
        goals = case["plan"]["goals"]
        for form in presentation.forms(goals[0]["header"], trees):
            x = policy.observe(form["header"], goals[1]["header"])
            b.require(reduced(x) == reduced(ref["first"])
                      and policy.choose(models[1], reduced(x)) == (2 if s["active"] else 0, s["labels"][0]),
                      "Normalized view changed")
    points = policy.points([dict(r, first=reduced(r["first"])) for r in raw], p.FIXED)
    return dict(summary=report.summary(joint, p.FIXED, ARMS), changed=changed,
                vs_original=report.paired(joint, "stable", "original"),
                vs_matched=report.paired(joint, "stable", "matched"),
                forecast=report.forecast(points, p.FIXED, lambda _: trained),
                transfer=policy.transfer(trained, points),
                presentation=presentation.replay(raw, examples, trees),
                measurements={r["family"]: r["digest"] for r in data})


def verify(root, create=False):
    models = lock(root)
    out = root / "invariant"
    trees = json.loads((root / "policy.json").read_text())
    trained = json.loads((out / "fit.json").read_text())
    result, rows = {}, []
    for key in ("screen", "first"):
        examples = cases(key)
        reference = root if key == "screen" else root / "prospective"
        raw = p.load(reference / "test", examples, trees)
        data = runner.load(out / key, examples, models, raw)
        result[key] = study(raw, data, examples, models, trees, trained)
        rows.extend(data)
    ex.persist(out / "results.json", result, create)
    report.brief(dict(splits={k: r["summary"] for k, r in result.items()}))
    return rows, models


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    actions = ("lock", "screen", "first", "report", "verify", "compare")
    arg.add_argument("action", choices=actions)
    arg.add_argument("root", type=Path)
    arg.add_argument("repeat", nargs="?", type=Path)
    arg.add_argument("--jobs", type=int, default=1)
    args = arg.parse_args()
    action, root = args.action, args.root
    if (action == "compare") != bool(args.repeat):
        arg.error("Supply a second run only when comparing")
    if action == "lock":
        lock(root, create=True)
    elif action in ("screen", "first"):
        runner.measure(root / "invariant" / action, cases(action), lock(root), args.jobs)
    elif action == "compare":
        follow.history.compare_one(verify(root), verify(args.repeat))
        print("Same paired policies, activations, proofs and uses")
    else:
        verify(root, create=action == "report")


if __name__ == "__main__":
    main()
