"""Meter the already-fitted gain lottery on the third workload.

Draw once per file before collecting its action costs. Execute all five
tables alongside Direct, Expand and Buy to measure the full distribution.
The selected run is scored separately. Verification reuses the archived
draws, including any rejected words. This retrospective check never refits
a policy on the measured panel.

    python3 -B examples/lottery_experiment.py lock REPLAY
    python3 -B examples/lottery_experiment.py measure REPLAY
    python3 -B examples/lottery_experiment.py report REPLAY
    python3 -B examples/lottery_experiment.py compare REPLAY OTHER_REPLAY
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import subprocess

if __package__:
    from . import robust_pure as pure, purchase_report as report
else:
    import robust_pure as pure
    import purchase_report as report

study, rb, ap, b = pure.study, pure.rb, pure.ap, pure.b
alt, ex = study.trial, study.ex


def read(path):
    return json.loads(path.read_bytes())


def validate(models):
    b.require(len(models) == len(ap.LIVE) == 5 and all(
        len(a) == ap.WIDTH and all(b.nat(x) and x < 3 for x in a) for a in models)
        and len({tuple(a) for a in models}) == len(models), "Expected five different tables")


# The unmodified eight-way runner. Use its five model positions as
# numerical indices. The names from the original study do not apply.
runner = alt.req.Runner(alt.runner.program, validate, alt.decode)


def verify_draws(weights, draws, count):
    """Independently check rejection, selection and the number of draws."""
    b.require(weights and all(b.nat(w) and w for w in weights) and len(draws) == count,
              "Missing draw or invalid weights")
    total = sum(weights)
    size = (total.bit_length()+7)//8+4
    span = 256**size
    limit = span//total*total
    for rec in draws:
        words, i, work = rec["candidates"], rec["index"], rec["work"]
        b.require(b.nat(work) and work and b.nat(i) and i < len(weights)
                  and words and all(b.nat(x) and x < span for x in words)
                  and all(x >= limit for x in words[:-1]) and words[-1] < limit,
                  "Invalid rejection trail, index or draw charge")
        start = sum(weights[:i])
        b.require(start <= words[-1] % total < start+weights[i], "Wrong selected table")


def bundle(root):
    folder = root / "robust"
    model = read(folder / "policy.json")["joint"]["gain"]
    earlier = read(folder / "fit.json")[-1]
    narrowed = read(folder / "lookup.json")[len(study.SUITES)-1]
    b.require([p["table"] for p in narrowed["panels"]] ==
              [ap.restrict(p["table"], "lookup", False) for p in earlier["panels"]]
              and all(model[k] == earlier["joint"]["gain"][k] for k in ("actions", "mass")),
              "Mismatched earlier fit")
    lookup = narrowed["joint"]["gain"]
    actions = model["actions"]
    validate(actions)
    stripped = [[0 if x == 2 else x for x in a] for a in actions]
    b.require(all(a in actions and 2 not in a for a in lookup["actions"]+stripped),
              "Unmeasured branch in a diagnostic")
    plans = {}
    for key, tables, weights, source in (
        ("joint", actions, model["mass"], 0),
        ("without_buy", stripped, model["mass"], 0),
        ("lookup", lookup["actions"], lookup["mass"], 1),
    ):
        indices = [actions.index(a) for a in tables]
        b.require(len(weights) == len(indices), "Missing probability mass")
        plans[key] = dict(indices=indices, weights=weights, source=source)
    return actions, plans


def lock(root, create=False):
    directory = root / "lottery"
    models, plans = bundle(root)
    names = [c["family"] for c in alt.fresh.cases()]
    requests = [dict(mass=plans[key]["weights"], count=len(names)) for key in ("joint", "lookup")]
    data = directory / "draw-input.json"
    output = directory / "draws.json"
    if create:
        directory.mkdir()
    ex.persist(data, requests, create)
    if create:
        text = subprocess.check_output(
            ["lake", "env", "lean", "-j1", "--run", "examples/LotteryDraw.lean", data.resolve()],
            cwd=b.ROOT, text=True)
        with output.open("x") as f:
            f.write(text)
    draws = read(output)
    for req, sample in zip(requests, draws, strict=True):
        verify_draws(req["mass"], sample, req["count"])
    sources = ("LotteryDraw.lean", "lottery_experiment.py", "AlternativeBenchmark.lean",
               "alternative_experiment.py", "request_benchmark.py", "robust_pure.py",
               "purchase_report.py", "activation_robust.py")
    stamp = dict(ex.environment(sources), policy=b.sha(root / "robust/policy.json"),
                 inputs=b.sha(data), draws=b.sha(output), panels=study.PRIOR, names=names,
                 models=models, plans=plans, upstream=b.sha(root / "robust/lock.json"),
                 sampler=b.sha(b.ROOT / "Rati/Bridge/ActivationDraw.lean"))
    ex.persist(directory / "lock.json", stamp, create)
    return models, plans, draws


def payments(rows, models):
    """Use simultaneous controls for the differences and extreme rotations."""
    validate(models)
    for row in rows:
        base = row["arms"]["direct"]
        bill = []
        for k in ap.LIVE:
            a = row["arms"][k]
            diff = report.paired([row], k, "direct")
            bill.append(dict(net=diff["net"], low=diff["worst"], high=diff["best"],
                             added=len(diff["added"]), lost=len(diff["lost"]), fee=a["fee"],
                             lookup=a["lookup"], setup=a["setup"], cited=len(a["used"])))
            b.require(diff["net"] == diff["extra"]*ap.PRICE + base["work"]-a["work"],
                      "Inconsistent score")
        yield bill


def evaluate(bills, plan, receipts):
    """Keep one actual draw and the law over all measured outcomes separate."""
    indices, weights = plan["indices"], plan["weights"]
    verify_draws(weights, receipts, len(bills))
    probs = rb.probabilities(weights)
    chosen = [indices[r["index"]] for r in receipts]
    realized = [row[i] for row, i in zip(bills, chosen, strict=True)]
    charge = sum(r["work"] for r in receipts)
    actual = {k: sum(x[k] for x in realized) for k in realized[0]}
    means = {k: sum(rb.dot(probs, [row[i][k] for i in indices]) for row in bills)
             for k in actual}
    # These signs hold the panel's observed sampling charge fixed.
    net = [[row[i]["net"]-r["work"] for i in indices]
           for row, r in zip(bills, receipts, strict=True)]
    risk = pure.signs(net, weights)
    b.require(F(risk["mean"]) == means["net"]-charge and
              risk["minimum"] <= actual["net"]-charge <= risk["maximum"],
              "Inconsistent lottery report")
    for k in ("low", "net", "high"):
        actual[k] -= charge
        means[k] -= charge
    return dict(indices=chosen, draw=charge, realized=actual,
                average={k: str(v) for k, v in means.items()}, risk=risk)


def display(name, score):
    p, x, risk = score["average"], score["realized"], score["risk"]
    print(f"{name}   draw work {score['draw']/1000:.3f}   "
          f"realized {x['net']/1000:+.3f}  ({x['added']} added, {x['lost']} lost)")
    print(f"    mean less draw bill {float(F(p['net']))/1000:+.3f}   "
          f"range {float(F(p['low']))/1000:+.3f} to {float(F(p['high']))/1000:+.3f}   "
          f"P(gain) {float(F(risk['win'])):.3%}")


def process(root, create):
    models, plans, draws = lock(root)
    folder = root / "lottery"
    dest = folder / "test"
    cases = alt.fresh.cases()
    b.require(set(dest.iterdir()) == {dest / c["family"].replace("/", ".") for c in cases},
              "Missing or unexpected lottery file")
    earlier = root / "alternative/test"
    original = read(root / "alternative/policy.json")
    rows, signature = [], {}
    for c in cases:
        key = c["family"].replace("/", ".")
        current = runner.read_block(dest / key, c, models)
        prior = alt.runner.read_block(earlier / key, c, original)
        for name in ap.FIXED:
            a, z = current["arms"][name], prior["arms"][name]
            b.require(all(z[k] == a[k] for k in ("primary", "used", "hint")),
                      "Fixed proof outcomes differ from the earlier measurement")
        rows.append(current)
        signature[c["family"]] = [(a["primary"], a["used"], a["hint"], a["actions"])
                                  for a in current["arms"].values()]
    bills = list(payments(rows, models))
    scores = {k: evaluate(bills, v, draws[v["source"]]) for k, v in plans.items()}
    for key, value in scores.items():
        display(key, value)
    files = {s["family"]: dict(bills=costs, digest=s["digest"])
             for s, costs in zip(rows, bills, strict=True)}
    ex.persist(folder / "results.json", dict(files=files, scores=scores), create)
    return models, signature


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=("lock", "measure", "report", "verify", "compare"))
    parser.add_argument("root", type=Path)
    parser.add_argument("other", type=Path, nargs="?")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if (args.action == "compare") != bool(args.other) or args.jobs < 1:
        parser.error("Provide another replay only for compare. Jobs must be positive.")
    root = args.root.resolve()
    if args.action == "lock":
        lock(root, True)
    elif args.action == "measure":
        models, _, _ = lock(root)
        runner.measure(root / "lottery/test", alt.fresh.cases(), models, args.jobs)
    else:
        result = process(root, args.action == "report")
        if args.other:
            b.require(result == process(args.other.resolve(), False),
                      "Lottery supports, actions or proofs changed")
            print("Both passes used the same tables with matching decisions and proofs")


if __name__ == "__main__":
    main()
