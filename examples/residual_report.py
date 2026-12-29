"""Aggregate paired decisions, compare to finite optima and price a supplied lemma."""
from collections import defaultdict
from fractions import Fraction
import json
from math import comb
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import residual_benchmark as bench, residual_purchase as purchase
else:
    import residual_benchmark as bench
    import residual_purchase as purchase


def flatten(files):
    return [row for f in files for row in f["rows"]]


def records(rows):
    """Remove the matched controls' fine-read fees before pricing the read."""
    result = []
    for r in rows:
        xs = r["features"]
        if xs is None:
            continue
        b = r["bills"]
        result.append(dict(cheap=xs[:bench.CHEAP], fine=xs, rescue=b["full"]["ok"],
                           short=b["decline"]["net"], full=b["observe"]["net"],
                           bill=b["observe"]["fee"]))
    return result


def group_by(batch, field):
    groups = defaultdict(list)
    for item in batch:
        groups[tuple(item[field])].append(item)
    return groups.values()


def safe(group):
    """All members of this group must receive the same action."""
    if any(g["rescue"] for g in group):
        return 0
    return max(0, sum(g["full"] - g["short"] for g in group))


def hindsight(batch):
    groups = group_by(batch, "cheap")
    coarse = free = always = selective = inspected = 0
    for group in groups:
        base = safe(group)
        rich = sum(map(safe, group_by(group, "fine")))
        net = rich - sum(r["bill"] for r in group)
        coarse += base
        free += rich
        always += net
        selective += max(net, base)
        inspected += net > base
    return dict(goals=len(batch), rescues=sum(r["rescue"] for r in batch),
                groups=len(groups), coarse=coarse, free=free, always=always,
                selective=selective, inspected=inspected)


def verified_hindsight(batches):
    """Independent Python grouping and Lean evaluation on the same receipt tables."""
    reports = {}
    with TemporaryDirectory() as temp:
        paths = []
        for i, (name, batch) in enumerate(batches.items()):
            p = Path(temp) / f"{i}.json"
            p.write_text(bench.dump(batch))
            paths.append(p)
            reports[name] = hindsight(batch)
        raw = subprocess.check_output(
            ["lake", "env", "lean", "-j1", "--run", "examples/ResidualReceipts.lean", *paths],
            cwd=bench.ROOT, text=True)
    lean = [json.loads(line) for line in raw.splitlines()]
    bench.require(lean == list(reports.values()), "Lean and Python disagree on inspection values")
    for name, batch in batches.items():
        fine = group_by(batch, "fine")
        reports[name].update(fine_groups=len(fine),
                             mixed_fine=sum(len({r["rescue"] for r in g}) > 1 for g in fine),
                             identity=sum(safe([r]) for r in batch))
    return reports


def chance(n, k, s):
    """Probability of finding no marked item in s uniform draws without replacement."""
    return str(Fraction(comb(n-k, s), comb(n, s)))


def compare(files, arm):
    """Bills include setup once per file when the route can use the helper."""
    rows = flatten(files)
    missed = [r for r in rows if r["features"] is not None]
    rescues = [r for r in missed if r["bills"]["full"]["ok"]]
    lost = [r["id"] for r in rows if r["bills"]["full"]["ok"] and not r["bills"][arm]["ok"]]
    bills = [r["bills"][arm] for r in rows]
    setup = [f["setup"] for f in files if f["setup"] and arm not in ("direct", "unbought")]
    out = dict(accepted=sum(b["ok"] for b in bills), used=sum(b["used"] for b in bills),
               hb=sum(b["hb"] for b in bills + setup), ns=sum(b["ns"] for b in bills + setup),
               setup=sum(b["hb"] for b in setup), lost=lost)
    out["depth"] = [r["id"] for r in rows if r["bills"][arm]["depth"]]
    if arm in bench.LEARNED:
        stops = [r for r in missed if not r["bills"][arm]["go"]]
        n, k, s = len(missed), len(rescues), len(stops)
        fee = sum(r["bills"]["observe"]["fee"] for r in missed if r["bills"][arm]["fine"])
        avoid = sum(r["bills"]["observe"]["net"] - r["bills"]["decline"]["net"] for r in stops)
        out.update(stopped=[r["id"] for r in stops], reads=sum(b.get("fine", 0) for b in bills),
                   decision_hb=sum(b.get("inspect", 0) for b in bills),
                   expected_net=avoid-fee, uniform_no_loss=chance(n, k, s),
                   audit_95_single=(19*s+19)//20, audit_half_miss=chance(s, len(lost), s//2))
    return out


def summary(files):
    rows = flatten(files)
    common = set.intersection(*(set(r["bills"]) for r in rows))
    table = {arm: compare(files, arm) for arm in sorted(common)}
    for values in table.values():
        values.update(saved=table["full"]["hb"] - values["hb"],
                      vs_observer=table["observe"]["hb"] - values["hb"])
    missed = [r for r in rows if r["features"] is not None]
    out = dict(files=len(files), goals=len(rows), misses=len(missed),
               rescues=[r["id"] for r in missed if r["bills"]["full"]["ok"]], arms=table)
    if all(f["task"] == "ordinary" for f in files):
        old = [r for r in missed if r["stress"]]
        out["old_header_rule"] = dict(stopped=len(old),
                                      lost=[r["id"] for r in old if r["bills"]["full"]["ok"]])
    return out


def blocks(files):
    result = []
    for f in files:
        if f["task"] != "reuse":
            continue
        goals = []
        for r in f["rows"]:
            goal = dict(line=r["line"])
            for arm in ("direct", "unbought", "full"):
                b = r["bills"][arm]
                goal[arm] = [b["ok"], b["hb"]]
            goals.append(goal)
        result.append(dict(family=f["family"], setup=f["setup"]["hb"], goals=goals))
    return result


def study(files):
    """Keep the challenge separate. Never count a repeated run as fresh goals."""
    splits, by_file, batches, buying = {}, {}, {}, {}
    for f in files:
        by_file[f["family"]] = summary([f])
    train = blocks([f for f in files if f["split"] == "train"])
    for name in ("train", "val", "test", "challenge"):
        sample = [f for f in files if f["split"] == name]
        if not sample:
            continue
        for task in ("all", "ordinary", "reuse"):
            here = [f for f in sample if task == "all" or f["task"] == task]
            if not here or (name == "challenge" and task == "ordinary"):
                continue
            key = f"{name}.{task}"
            splits[key] = summary(here)
            batches[key] = records(flatten(here))
        offers = blocks(sample)
        if offers:
            buying[name] = purchase.analyze(offers)
            if name != "train":
                buying[name]["transfer"] = purchase.transfer(train, offers)
    batches["combined"] = records(flatten([f for f in files if f["split"] != "challenge"]))
    return dict(splits=splits, by_file=by_file, purchase=buying, bounds=verified_hindsight(batches))
