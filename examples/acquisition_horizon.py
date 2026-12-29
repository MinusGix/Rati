"""What must be known at the first request if the stream might end?

Use immutable fixed-plan bills. Contrast committing for an entire file
with the value of just the first decision when a later purchase is allowed
and the remaining horizon is revealed immediately after that decision.
This is a retrospective diagnostic. No extra command is run or priced.

    python3 -B examples/acquisition_horizon.py write STUDY
    python3 -B examples/acquisition_horizon.py verify STUDY
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate, product
import json
from pathlib import Path
from statistics import median
import subprocess

if __package__:
    from . import value_experiment as trial
else:
    import value_experiment as trial

b, act, p, ex = trial.b, trial.act, trial.p, trial.ex


def minimax(low, high):
    """The worst prefix is an endpoint. Include degenerate and indifferent cases."""
    b.require(low <= high, "Reversed gain bounds")
    u, v = max(0, -low), max(0, high)
    buy = Q(v, u+v) if u+v else Q(0)
    cost = u*buy
    b.require(0 <= buy <= 1 and cost == (1-buy)*v, "Unequal endpoint losses")
    return buy, cost


def advantages(setup, gross):
    """Fixed means always activating after committing to Buy. Flexible values
    compare the two first actions assuming an optimal continuation from then on.
    """
    b.require(b.nat(setup) and gross and all(type(t) is int for t in gross), "Invalid stream")
    fixed = [total-setup for total in accumulate(gross)]
    future = accumulate((max(0, t) for t in gross[1:]), initial=0)
    flexible = [gross[0]-max(0, setup-tail) for tail in future]
    b.require(flexible[0] == fixed[0] and flexible == sorted(flexible)
              and (flexible[0] < 0 < flexible[-1]) ==
              (0 < gross[0] < setup < sum(max(0, g) for g in gross)),
              "Inconsistent continuation premium")
    return fixed, flexible


def summarize(trace, repetitions):
    """The timing sensitivity uses all pairs of recorded whole rotations."""
    lo, hi = min(trace), max(trace)
    prob, cost = minimax(lo, hi)
    bounds = [(min(t), max(t)) for t in repetitions]
    costs = [minimax(a, c)[1] for a, c in bounds]
    b.require(max(max(0, d)-prob*d for d in trace) == cost, "Invalid regret")
    return dict(low=lo, high=hi, first=trace[0], last=trace[-1],
                low_at=trace.index(lo)+1, high_at=trace.index(hi)+1,
                buy_probability=str(prob), regret=str(cost),
                switches=sum(c > 0 for c in costs), rotations=len(costs),
                min_regret=str(min(costs)), max_regret=str(max(costs)))


def analyze(setup, gross, copies, certificates):
    traces = []
    for fee, amounts in [(setup, gross), *copies]:
        fixed, flexible = advantages(fee, amounts)
        certificates.append(dict(setup=fee, gross=amounts, low=flexible[0], high=flexible[-1]))
        traces.append((fixed, flexible))
    return {k: summarize(traces[0][i], [t[i] for t in traces[1:]])
            for i, k in enumerate(("fixed", "flexible"))}


def rotation(row, directory, names, checked, certificates):
    """Keep proof results fixed. Rebuild the setup and gross medians used for fitting."""
    log = directory / row["family"].replace("/", ".") / "trials.jsonl"
    b.require(b.sha(log) == row["digest"], "Changed command trace")
    runs = {k: [[] for _ in names] for k in ("direct", "buy")}
    for line in log.read_text().splitlines()[:-1]:
        rec = json.loads(line)
        key = names[rec["arm"]]
        if key in runs:
            runs[key][rec["rep"]].append(rec)

    def combine(direct, buy):
        fee = sum(a["setup"] for a in buy)
        amounts = []
        for d, a in zip(direct, buy, strict=True):
            x, y = d["primary"], a["primary"]
            extra = (y["status"] == "accepted") - (x["status"] == "accepted")
            amounts.append(extra*p.policy.PRICE*1000 + x["work"]-y["work"])
        return fee, amounts

    copies = [combine(d, a) for d, a in product(runs["direct"], runs["buy"])]
    fee = row["arms"]["buy"]["setup"]
    gross, missed, same = [], [], []
    for i in range(len(row["lines"])):
        direct, buy = (row["arms"][k]["primary"][i] == "accepted" for k in ("direct", "buy"))
        x, y = (round(median(r[i]["primary"]["work"] for r in runs[k])) for k in ("direct", "buy"))
        gross.append((buy-direct)*p.policy.PRICE*1000 + x-y)
        missed.append(not (direct or buy))
        same.append(direct == buy)
    if checked is not None:
        b.require(fee == checked["setup"] and gross == checked["gross"]
                  and row["lines"] == checked["lines"], "Different activation ledger")

    def equalized(mask):
        def equal(values):
            return [0 if skip else x for x, skip in zip(values, mask, strict=True)]
        return analyze(fee, equal(gross), [(c, equal(t)) for c, t in copies], certificates)

    return dict(group=row["group"], lines=row["lines"], setup=fee, gross=gross,
                missed=missed, same=same, observed=analyze(fee, gross, copies, certificates),
                equal_misses=equalized(missed), equal_outcomes=equalized(same))


def panel(root, label, certificates):
    """Development has four rotations. Each deployed trigger has six."""
    original = json.loads((root / "lock.json").read_bytes())
    dev = label in ("anchors", "dev")
    if dev:
        cases = ex.phase_cases(label)
        path = root / label
        rows = p.load(path, cases)
        hashes = original["dev"]
        details, names = {}, p.FIXED
    else:
        cases = trial.cases(label)
        source = root / {"screen": ".", "first": "prospective", "reserve": "value"}[label]
        script = json.loads((root / "policy.json").read_bytes())
        rules = json.loads((root / "activation/policy.json").read_bytes())
        path = source / "activation/test"
        ref = p.load(source / "test", cases, script)
        rows = act.runner.load(path, cases, rules, ref)
        result = json.loads(((source if label != "screen" else source / "activation")
                             / "results.json").read_bytes())
        if label != "screen":
            result = (result["controls"] if label == "reserve" else result)["activation"]
        hashes, details, names = result["measurements"], result["details"], act.ARMS

    for case, row in zip(cases, rows, strict=True):
        family = row["family"]
        b.require(case["family"] == family and hashes[family] == row["digest"],
                  "Different file or proof measurement")
        record = rotation(row, path, names, None if dev else details[family], certificates)
        yield family, dict(record, split=case["split"] if dev else label, source=row["digest"])


def counts(records, cost, choice):
    totals = Counter()
    for row in records.values():
        d = row[cost][choice]
        totals[row["split"], "blocks"] += 1
        if Q(d["regret"]) > 0:
            totals[row["split"], "ambiguous"] += 1
        if d["switches"] == d["rotations"]:
            totals[row["split"], "all_pairs"] += 1
    return {part: {k: totals[part, k] for k in ("blocks", "ambiguous", "all_pairs")}
            for part in ("train", "val", *trial.PANELS)}


def verify(study, run, create):
    root = study / f"replay{run}"
    certs, data = [], {}
    for label in ("anchors", "dev", *trial.PANELS):
        for name, info in panel(root, label, certs):
            b.require(name not in data, "Shared file")
            data[name] = info
    summary = {cost: {k: counts(data, cost, k) for k in ("fixed", "flexible")}
               for cost in ("observed", "equal_misses", "equal_outcomes")}
    path = study / f"horizon-cases-{run}.json"
    ex.persist(path, certs, create)
    proc = subprocess.run(["lake", "env", "lean", "-j1", "--run", "examples/HorizonCertificate.lean",
                           str(path.resolve())], cwd=b.ROOT, capture_output=True, text=True)
    b.require(not proc.returncode, proc.stderr+proc.stdout)
    switches = sum(c["low"] < 0 < c["high"] for c in certs)
    b.require(json.loads(proc.stdout) == dict(checked=len(certs), switches=switches),
              "Different horizon certificates")
    ex.persist(study / f"horizon-{run}.json", dict(summary=summary, files=data), create)
    print("Measurement", run, len(data), "files,", len(certs), "horizon certificates", flush=True)
    for cost, methods in summary.items():
        for choice, panels in methods.items():
            print(cost, choice, {k: (v["ambiguous"], v["all_pairs"]) for k, v in panels.items()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("write", "verify"))
    parser.add_argument("root", type=Path)
    args = parser.parse_args()
    for run in (1, 2):
        verify(args.root, run, args.action == "write")


if __name__ == "__main__":
    main()
