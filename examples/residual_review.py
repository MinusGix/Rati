"""Cross-check the stopping, helper and continuation experiments.

    python3 -B examples/residual_review.py RESULTS

RESULTS contains two runs of each study as specified in LOGICAL_RESIDUALS.md.
The individual drivers remain usable independently.
"""
import argparse
from collections import defaultdict
import json
from pathlib import Path

if __package__:
    from . import bundle_search as bundle, continuation_benchmark as cont, join_hints as join
    from . import mined_bounds as mining, mixed_demand as demand, reuse_control as control
    from . import support_triggers as support
    from . import reuse_horizon as horizon
    from . import residual_benchmark as b, residual_experiment as exp, residual_report as report
else:
    import bundle_search as bundle
    import continuation_benchmark as cont
    import join_hints as join
    import mined_bounds as mining
    import mixed_demand as demand
    import support_triggers as support
    import reuse_control as control
    import reuse_horizon as horizon
    import residual_benchmark as b
    import residual_experiment as exp
    import residual_report as report


def collisions(rows):
    """The same fine vector can give different fallback outcomes."""
    groups = defaultdict(list)
    for r in rows:
        if r["features"] is not None:
            groups[tuple(r["features"])].append((r["id"], r["bills"]["full"]["ok"]))
    return [dict(features=list(xs), outcomes=dict(outcomes)) for xs, outcomes in groups.items()
            if len({win for _, win in outcomes}) > 1]


def order_room(rows):
    """Use measured costs of both actual commands, with no additivity assumption.

    Earliest arrival is a hindsight benchmark, never a combined execution.
    A missing member of the union would make any finite slack insufficient.
    """
    first, second = "rewrite_first", "original_first"
    cost = {a: sum(g["bills"][a]["hb"] for g in rows) for a in cont.ROUTES}
    arrivals = []
    for g in rows:
        bills = g["bills"]
        times = [bills[a]["hb"] for a in ("original", "rewritten") if bills[a]["ok"]]
        if times:
            b.require(all(bills[a]["ok"] for a in (first, second)), f"Lost union {g['label']}")
            times = [max(0, bills[a]["hb"] - min(times)) for a in (first, second)]
            arrivals.append((g["label"], *times))
    best = sum(min(g["bills"][a]["hb"] for a in (first, second)) for g in rows)
    return dict(costs=cost, identity_work=best, room=min(cost[first], cost[second])-best,
                available=len(arrivals), delayed={a: sum(t[i] > 0 for t in arrivals)
                                                  for i, a in enumerate((first, second), 1)},
                slack={a: max((t[i] for t in arrivals), default=0)
                       for i, a in enumerate((first, second), 1)},
                identity_slack=max((min(t[1:]) for t in arrivals), default=0))


def check_progress(out, rows):
    """A second source for the progress bit, from every native prefix trial."""
    decision = {r["id"]: bool(r["features"][1]) for r in rows if r["features"] is not None}
    checked = set()
    for phase in ("dev", "test", "challenge"):
        for path in (out / phase).glob("*.jsonl"):
            family = json.loads(path.with_suffix(".json").read_text())["family"]
            for line in path.read_text().splitlines():
                row = json.loads(line)
                if row.get("arm") != "short":
                    continue
                tag = f'{family}:{row["line"]}'
                if tag not in decision:
                    continue
                message = row["bill"]["diagnostic"].split("\n")[0]
                if decision[tag]:
                    b.require(message == "unsolved goals", f"Unconfirmed rewrite {tag}")
                else:
                    b.require(message in ("`simp` made no progress", "simp_all made no progress",
                                          "`simp_all` made no progress"), f"Other failure {tag}")
                checked.add(tag)
    b.require(checked == set(decision), "Missing progress check")
    return dict(rewrote=sum(decision.values()), stalled=len(decision) - sum(decision.values()))


def further_tests(root, number, mined):
    """Retest at new source boundaries. Treat local variations as paired probes."""
    mixed = demand.verify(root / f"mixed{number}")
    for k, section in mixed.items():
        family = "Data/Finset/Lattice/Basic" if k.startswith("finset") else join.FAMILY
        b.require(section["rules"] == mined[family]["proposals"], "Different generated rules")
    traces = {k: {a: (v["accepted"], v["used"], v["inspect"], v["purchases"])
                  for a, v in d["arms"].items()} for k, d in mixed.items()}
    wrappers = cont.verify(root / f"wrappers{number}", wrappers=True)
    screen = cont.verify(root / f"wide{number}", wide=True)
    triggers = support.verify(root / f"triggers{number}")
    cases = triggers[support.FAMILY]["cases"]
    for a in cont.ROUTES:
        ok = set(screen["splits"]["direct"]["arms"][a]["accepted"])
        b.require(all(v[a]["ok"] == (f"{support.FAMILY}:{k}" in ok)
                      for k, v in cases.items() if k.isdigit()), "Trigger baseline changed")
    outcomes = {family: {label: {a: v["ok"] for a, v in row.items()}
                         for label, row in d["cases"].items()} for family, d in triggers.items()}

    transfer = support.verify(root / f"transfer{number}", transfer=True)
    basis = support.verify(root / f"basis{number}", basis=True)
    for family, d in basis.items():
        reference = triggers if family == support.FAMILY else transfer
        b.require(len(d["cases"]) == 1 and d["cases"].keys() <= reference[family]["cases"].keys(),
                  "Changed empty-support statement")
    portable = support.verify(root / f"portable{number}", portable=True)
    for family, d in basis.items():
        reference = triggers if family == support.FAMILY else transfer
        for key in d["cases"]:
            for a in ("original", "rewritten"):
                b.require(portable[family]["cases"][key][a]["ok"] ==
                          reference[family]["cases"][key][a]["ok"], "Changed local control")
    for prefix, panel in (("transfer/", transfer), ("basis/", basis), ("portable/", portable)):
        for family, d in panel.items():
            outcomes[prefix + family] = {
                label: {a: v["ok"] for a, v in row.items()} for label, row in d["cases"].items()}

    def normalize(g):
        return "".join(g["header"].split())

    prior = {normalize(g) for c in cont.configs() for g in c["goals"]}
    seen = {c["family"] for c in cont.configs()}
    groups, new = defaultdict(list), []
    for name in ("wrappers", "wide"):
        for cfg in cont.configs(wrappers=name == "wrappers", wide=name == "wide"):
            if cfg["split"] == "pair":
                continue
            b.require(cfg["family"] not in seen, "Repeated continuation source")
            seen.add(cfg["family"])
            _, log = cont.paths(root / f"{name}{number}", cfg)
            rows = cont.decode(cfg, [json.loads(r) for r in log.read_text().splitlines()])
            groups[name].extend(rows)
            if name == "wrappers":
                for g, row in zip(cfg["goals"], rows, strict=True):
                    text = normalize(g)
                    if text not in prior:
                        new.append(row)
                    prior.add(text)
    metrics = {k: dict(cont.analyze(v), order=order_room(v)) for k, v in groups.items()}
    metrics["support"] = {family: data["real"] for family, data in triggers.items()}
    metrics["transfer"] = {family: data["real"] for family, data in transfer.items()}
    metrics["basis"] = {family: data["real"] for family, data in basis.items()}
    metrics["portable"] = {family: data["real"] for family, data in portable.items()}
    metrics.update(unique_wrappers=cont.analyze(new), synthetic=order_room(wrappers["pair"]),
                   thresholds=demand.reliability(mixed))
    stable = dict(mixed=traces, triggers=outcomes, pair=wrappers["pair"][0]["features"],
                  accepted={k: [v["arms"][a]["accepted"] for a in cont.ROUTES]
                            for d in (wrappers, screen) for k, v in d["splits"].items()})
    return metrics, stable


def study(root, number):
    files, frozen = exp.verify(root / f"run{number}")
    rows = report.flatten(files)
    controls = control.verify(root / f"control{number}")
    for f in files:
        if f["task"] != "reuse":
            continue
        family = f["family"]
        arms = controls["by_file"][family]["arms"]
        for orig, rerun in (("full", "helper"), ("unbought", "unfold")):
            for flag, key in (("ok", "accepted"), ("used", "used")):
                before = {r["id"] for r in f["rows"] if r["bills"][orig][flag]}
                after = set(arms[rerun][key])
                changed = {r["id"] for r in f["rows"] if r["bills"][orig]["depth"]}
                b.require(before ^ after <= changed, f"Changed {orig} {key} in {family}")
    known = {r["id"]: r for r in rows if r["task"] == "ordinary"}
    panels = {p: join.verify(root / f"hints{number}" / p)
              for p in ("original", "followup")}
    b.require(all(panel["panel"] == name for name, panel in panels.items()), "Swapped hint panels")
    bids = bundle.verify(root / f"bundles{number}")
    b.require(all(bids["block"]["targets"] == panels["followup"]["routes"][a]["accepted"]
                  for a in ("4", "5")), "Mismatched join targets")
    mined = mining.verify(root / f"mined{number}")
    for family, data in mined.items():
        first = next(t for k, t in bids["targets"].items() if k.startswith(family + ":"))
        position = data["checked"]["names"].index(data["match"])
        b.require(data["proposals"][position] == [cs[0] for cs in first["nominate"]["roles"]],
                  f"{family} mining and retrieval disagree on the matching triple")
    continued = root / f"continue{number}"
    details = cont.verify(continued)
    groups = defaultdict(list)
    for cfg in cont.configs():
        split = cfg["split"]
        _, log = cont.paths(continued, cfg)
        if split == "pair":
            continue
        for r in cont.decode(cfg, [json.loads(s) for s in log.read_text().splitlines()]):
            if split != "confirmation":
                baseline = known.pop(r["label"])
                b.require(r["bills"]["original"]["ok"] == baseline["bills"]["full"]["ok"],
                          f"Original route changed on {r['label']}")
            groups[split].append(r)
    b.require(not known, "Missing matched ordinary goals")
    by_id = {r["id"]: r for r in rows}
    for r in details["pair"]:
        b.require(by_id[r["label"]]["features"] == r["features"], "Context pair changed")
    improvements = {}
    for split, details_for_split in details["splits"].items():
        if split in ("confirmation", "pair"):
            continue
        added = details_for_split["arms"]["rewritten"]["added"]
        improvements[split] = dict(added=added, would_decline=[
            tag for tag in added
            if not b.decide(frozen["trees"][frozen["primary"]], by_id[tag]["features"])[0]])
    further, stable_cases = further_tests(root, number, mined)
    stable = dict(further=stable_cases, policy=frozen, decisions=list(exp.signatures(files)),
                  mined={k: (t["proposals"], t["match"], t["deferred"], t["checked"],
                             {a: (r["accepted"], r["dependencies"], r["selection"])
                              for a, r in t["arms"].items()}) for k, t in mined.items()},
                  bundles={k: {a: (r["ok"], r["roles"], r["scanned"]) for a, r in t.items()}
                           for k, t in bids["targets"].items()},
                  controls={k: [(a["accepted"], a["used"]) for a in t["arms"].values()]
                            for k, t in controls["by_file"].items()},
                  hints={p: [(r["accepted"], r["used"]) for r in panel["routes"].values()]
                         for p, panel in panels.items()},
                  continuations={k: {a: s["accepted"] for a, s in data["arms"].items()}
                                 for k, data in details["splits"].items()})
    return dict(further=further, collisions=collisions(rows), improvements=improvements,
                order={k: order_room(v) for k, v in groups.items()},
                progress=check_progress(root / f"run{number}", rows),
                horizon=horizon.join_analysis(panels["followup"])), stable


def review(root):
    a, first = study(root, 1)
    c, second = study(root, 2)
    b.require(first == second, "Changed policies, choices, proof outcomes or dependencies")
    b.require(a["collisions"] == c["collisions"], "Changed fine record collisions")
    print("Both runs agree on all decisions and kernel outcomes")
    return dict(run1=a, run2=c)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    args = parser.parse_args()
    print(b.dump(review(args.root)), end="")
