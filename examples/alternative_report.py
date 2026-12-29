"""Audit the choices of Direct, Expand and Buy against the fixed commands."""
from collections import Counter
import json

if __package__:
    from . import alternative_experiment as trial, purchase_report as report
    from . import acquisition_review as review
else:
    import alternative_experiment as trial
    import purchase_report as report
    import acquisition_review as review

ap, b, ex, p = trial.ap, trial.b, trial.ex, trial.p


def opportunity(file, equal=False):
    """Value of being able to buy once definition lookup is already an option.

    Compute an upper bound that can activate a different command on each
    individual request with complete foresight. Both resources incur
    their respective fees at most once. Direct remains available. The
    improvement between these two hindsight values does not bound the
    improvement when both menus are restricted to one action per label.
    With equal=True, ignore savings or losses on the same proof outcome
    as Direct. Two different successes beyond Direct still pay their costs.
    """
    def amounts(q):
        return [max(0, q.gain(k)) if not equal or q.extra(k) else 0 for k in (1, 2)]

    values = [amounts(q) for q in file.requests]
    expand = sum(x for x, _ in values)-file.lookup
    buy = sum(y for _, y in values)-file.setup
    overlap = sum(min(x, y) for x, y in values)
    both = sum(max(x, y) for x, y in values)-file.lookup-file.setup
    best = max(0, expand, buy, both)
    added = best-max(0, expand)
    b.require(both == expand+buy-overlap and
              added == max(0, buy-min(overlap, max(0, expand))) and
              (both > max(0, expand, buy)) == (overlap < min(expand, buy)),
              "Displacement identity failed")
    return dict(expand=expand, buy=buy, overlap=overlap, both=both, best=best,
                expansion_only=max(0, expand), purchase_only=max(0, buy), incremental=added,
                displaced=max(0, buy)-added, joint_required=both > max(0, expand, buy))


def summarize(files, equal):
    items = {f.family: opportunity(f, equal) for f in files}
    return dict(files=items, totals={k: sum(v[k] for v in items.values())
                                   for k in next(iter(items.values()))})


def detail(files, models, panel):
    """A request ledger with the action each policy would take at that label."""
    for f in files:
        for j, q in enumerate(f.requests, 1):
            yield dict(panel=panel, family=f.family, request=j, line=q.line, hint=f.hint or "",
                       label=q.label, lookup_if_paid=f.lookup, setup_if_paid=f.setup,
                       proved_direct=int(q.solved[0]), proved_expand=int(q.solved[1]),
                       proved_buy=int(q.solved[2]), cites_helper=int(q.cited),
                       work_direct=q.work[0], work_expand=q.work[1], work_buy=q.work[2],
                       gain_expand=q.gain(1), gain_buy=q.gain(2),
                       **{k: ap.FIXED[a[q.label]] for k, a in zip(ap.LIVE, models, strict=True)})


def proof_access(records, controls):
    """Pair each request with Pass and Rescue without changing any policy.

    A command can solve a new goal over Direct without the paid lemma
    being necessary. Keep both access to the goal and actual citation
    distinct from the value in heartbeats of choosing a faster action.
    """
    indexed = {(r["family"], j): (line, r["arms"])
               for r in controls for j, line in enumerate(r["lines"], 1)}
    b.require(len(indexed) == len(records), "Wrong number of control requests")
    counts = {}
    for row in records:
        family, j = row["family"], row["request"]
        line, arms = indexed.pop((family, j))
        b.require(line == row["line"] and
                  all(row["proved_"+a] == (j in arms[a]["accepted"]) for a in ("direct", "buy"))
                  and row["cites_helper"] == (j in arms["buy"]["used"]), "Unmatched control goal")
        for a in ("pass", "rescue"):
            row["proved_"+a] = int(j in arms[a]["accepted"])
        if row["proved_pass"] and not row["proved_rescue"]:
            raise ValueError("Rescue lost a Pass proof")
        base = row["proved_direct"] or row["proved_pass"]
        x = row["proved_expand"]
        y = row["proved_buy"]
        key = ("free" if base else "both" if x and y else "expand" if x else
               "buy" if y else "neither")
        row["beyond_direct_pass"] = key
        row["joint_proved"] = row["proved_"+row["joint"]]
        counts.setdefault(row["panel"], Counter())[(key, row["cites_helper"], row["joint_proved"])] += 1
    return {name: [dict(access=k, cited=c, joint_proved=p, requests=n)
                   for (k, c, p), n in sorted(values.items())] for name, values in counts.items()}


def panel(files, models, name, records, fits):
    records.extend(detail(files, models, name))
    fit = ap.fit(files)
    fits.append(fit)
    upper = summarize(files, False)
    simulated = {key: ap.simulate(files, actions)
                 for key, actions in zip(ap.LIVE, models, strict=True)}
    ceilings = {k: fit[k]["value"] for k in ap.TRAINED}
    b.require(all(simulated[k]["net"] <= ceilings[k] for k in ap.TRAINED)
              and max(ceilings.values()) == ceilings["joint"] <= upper["totals"]["best"]
              and all(v["net"] <= ceilings["joint"] for v in simulated.values()),
              "Inconsistent hindsight values")
    masks = Counter("".join(str(int(x)) for x in q.solved) for f in files for q in f.requests)
    return dict(blocks=len(files), requests=sum(masks.values()), outcomes=dict(masks),
                hints={f.family: f.hint for f in files}, upper=upper,
                equal_outcomes=summarize(files, True), simulation=simulated, ceilings=ceilings)


def deploy(rows, controls, counterfactual):
    """Combine the simultaneous controls with Pass and Rescue and check identities."""
    fixed = (*p.FIXED, "expand")
    paired = []
    for row, original in zip(rows, controls, strict=True):
        arms = {**original["arms"], **row["arms"]}
        for k in ap.LIVE:
            a = arms[k]
            prediction = counterfactual[k]["files"][row["family"]]
            yes, base = set(a["accepted"]), set(arms["direct"]["accepted"])
            b.require(a["actions"] == prediction["actions"] and
                      (len(yes-base), len(base-yes)) == (prediction["added"], prediction["lost"]),
                      "Live and simulated proofs disagree")
        paired.append(dict(row, arms=arms))
    z = report.summary(paired, fixed, ap.LIVE, ("direct", "pass", "expand"))
    # The older report only distinguishes one assisted action. Replace its
    # counts with an exact three-way histogram in request units.
    for k in (*ap.FIXED, *ap.LIVE):
        a = [r["arms"][k] for r in paired]
        totals = z["arms"][k]
        totals["actions"] = dict(Counter(ap.FIXED[t] for s in a for t in s["actions"]))
        totals["lookups"] = sum(s["lookup"] > 0 for s in a)
        totals["found"] = sum(s["hint"] is not None for s in a)
        totals["both"] = sum(s["lookup"] > 0 and s["setup"] > 0 for s in a)
        totals["gain_vs_expand"] = report.paired(paired, k, "expand")
    for k in ("pass", "rescue"):
        z["arms"][k]["actions"] = {k: z["requests"]}
    for k, totals in z["arms"].items():
        totals["retries"] = sum(len(r["arms"][k].get("retry", ())) for r in paired)
        b.require(sum(totals["actions"].values()) == z["requests"], "Mixed action units")
    comparisons = (*fixed, *ap.LIVE[1:])
    z["joint_vs"] = {k: report.paired(paired, "joint", k) for k in comparisons}
    z["strict_win"] = all(z["joint_vs"][k]["net"] > 0 for k in (*fixed, "lookup", "purchase"))
    for group, entry in z["deletion"]["remove"].items():
        kept = [r for r in paired if r["group"] != group]
        entry["joint_vs"] = {k: report.score(kept, "joint")-report.score(kept, k)
                             for k in comparisons}
    return z


def signature(rows):
    return {r["family"]: {k: (a["primary"], a.get("retry"), a["used"], a["accepted"],
                               a.get("actions"), a.get("hint"))
                           for k, a in r["arms"].items()} for r in rows}


def study(root, create=False):
    out = root / "alternative"
    models = trial.lock(root)
    dev, files = trial.development(root)
    signatures = {"policies": models, "development": signature(dev)}
    records, fits, panels = [], [], {}
    logs = {}
    references = ex.development(root)
    for name, part in zip(("train", "val"), trial.split(files), strict=True):
        panels[name] = panel(part, models, name, records, fits)
    b.require(fits[0] == json.loads((out / "fit.json").read_bytes())[0]
              and panels["val"]["simulation"] == json.loads((out / "validation.json").read_bytes()),
              "Changed training or validation")
    for name in trial.PANELS:
        cases = trial.prior_cases(name)
        controls = trial.earlier_controls(root, name, cases)
        references.extend(controls)
        rows, files = trial.load(out / "earlier" / name, cases, [], controls)
        signatures[name] = signature(rows)
        logs[name] = {r["family"]: r["digest"] for r in rows}
        panels[name] = panel(files, models, name, records, fits)
    cases = trial.fresh.cases()
    controls = p.load(out / "controls", cases)
    rows, files = trial.load(out / "test", cases, models, controls)
    signatures.update(controls=signature(controls), third=signature(rows))
    for key, data in (("third", rows), ("controls", controls)):
        logs[key] = {r["family"]: r["digest"] for r in data}
    panels["third"] = panel(files, models, "third", records, fits)
    access = proof_access(records, references+controls)
    for name, counts in access.items():
        panels[name]["access"] = counts
    live = deploy(rows, controls, panels["third"]["simulation"])
    path = out / "ceilings.json"
    ex.persist(path, fits, create)
    trial.certify(path)
    ex.persist(out / "results.json", dict(summary=live, panels=panels, measurements=logs), create)
    live_rows = []
    for item in review.panel(live, sorted(live["arms"]), "alternative", "third", None):
        item.pop("repeat")
        arm = live["arms"][item["policy"]]
        for key in ("lookups", "lookup", "both", "found", "retries"):
            item[key] = arm.get(key, 0)
        live_rows.append(item)
    for file, data in (("requests.csv", records), ("live.csv", live_rows)):
        text = review.csv_text(data)
        path = out / file
        if create:
            with path.open("x") as target:
                target.write(text)
        else:
            b.require(path.read_text() == text, f"Changed {file}")
    for name, row in live["arms"].items():
        print(name, row["solved"], "proved,", row["gain_vs_direct"]["net"],
              "raw over Direct,", row.get("lookups", 0), "lookups,", row["paid"], "purchases")
    print("Joint beats every fixed plan and both single-resource fits:", live["strict_win"])
    return signatures
