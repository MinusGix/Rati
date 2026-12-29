"""Learn when to acquire a generated bound using whole held-out topics."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
from statistics import median
import subprocess

if __package__:
    from . import purchase_experiment as ex, transfer_streams as panel
else:
    import purchase_experiment as ex
    import transfer_streams as panel

b, policy = ex.b, ex.policy
PLANS = ("pass", "all", "notation", "first", "each", "after", "retrieve", "complete", "direct")
MENU = tuple(range(8))
LIVE = "learned"


def files(key, items, model):
    if model is not None:
        policy.validate(model, MENU)
    inputs, args = panel.files(key, items)
    return {**inputs, "model.json": b.dump(model)}, args


def collect(root, key, items, model):
    out = root / key
    if (out / "trials.jsonl").exists():
        read_block(root, key, items, model)
        print("Verified", key, flush=True)
        return
    inputs, args = files(key, items, model)
    out.mkdir(parents=True, exist_ok=False)
    for name, text in inputs.items():
        (out / name).write_text(text)
    cmd = ["lake", "env", "lean", "-j1", "--run", "examples/BoundPurchase.lean",
           str(out.resolve()), *map(str, args)]
    proc = subprocess.run(cmd, cwd=b.ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        (out / "error.log").write_text(proc.stdout)
        raise RuntimeError(f"{key}: {proc.stdout[-1024:]}")
    rows = [json.loads(s[3:]) for s in proc.stdout.splitlines() if s.startswith("C1 ")]
    (out / "trials.jsonl").write_text("".join(map(b.dump, rows)))
    print("Measured", key, len(rows), flush=True)


def measure(root, models, jobs):
    b.require(jobs > 0, "Need a worker")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(lambda pair: collect(root, *pair, models.get(pair[0])), panel.streams()))


def earlier(info):
    # Prefix declarations take priority over imported generic specializations.
    by_index = {}
    for r in sorted(info["existing"], key=lambda entry: not entry["local"]):
        by_index.setdefault(r["index"], r["name"])
    return [by_index.get(i) for i in range(info["proposals"])]


def account(info, steps, arm, x, model):
    """Reconstruct the buyer's chronology including unsuccessful attempts."""
    opening = steps[0]
    leaf, observation = None, None
    action = arm
    if arm == len(PLANS):
        action, leaf = policy.choose(model, x)
        observation = x
    plan = PLANS[action]
    direct = plan == "direct"
    ops = [] if direct else info["ops"]
    sources = [] if direct else info["sources"]
    saved = earlier(info)
    found = saved if plan in ("retrieve", "complete") else []
    rules = opening["rules"]
    b.require(opening["action"] == action and opening["found"] == found
              and opening["ops"] == ops and opening["sources"] == sources
              and len(ops) == len(rules) and all(len(rs) == 3 and rs[2] == k
              for rs, k in zip(rules, sources, strict=True)), "Wrong scan or retrieval")
    b.require(opening["observation"] == observation and opening["leaf"] == leaf
              and (opening["fee"] > 0) == (leaf is not None)
              and (opening["lookup"] > 0) == bool(found), "Wrong forecast or missing fee")
    tried = [i for i, op in enumerate(ops) if plan == "all" or
             (plan == "notation" and op in info["notation"]) or
             (plan == "complete" and found[i] is None)]
    bills = []

    def check(row):
        b.require(len(row["bills"]) == len(tried) and row["tried"] == tried
                  and row["helpers"] == [f"ratiMined{i}" for i in tried if info["established"][i]]
                  and row["bills"][:len(bills)] == bills
                  and all(b.nat(c) and c > 0 for c in row["bills"]), "Wrong attempt or proof bill")
        charges = row["bills"][len(bills):]
        bills.extend(charges)
        return sum(charges)

    cost = {k: opening[k] for k in ("scan", "work", "fee", "lookup")}
    b.require(all(map(b.nat, cost.values())) and cost["scan"] > 0 and
              cost["work"] >= check(opening) + cost["scan"] + cost["lookup"] + cost["fee"],
              "Unpaid opening")
    accepted, used, old, selected, inspected, status = [], [], [], [], [], []
    cost["search"] = 0
    for j, r in enumerate(steps[1:], 1):
        ids = r["selected"]
        b.require(ids == sorted(set(ids)) and all(b.nat(i) and i < len(ops) for i in ids),
                  "Invalid operation")
        selected.append(ids)
        inspect = plan == "first" and j == 1 or plan == "each" and len(tried) < len(ops)
        if inspect:
            inspected.append(j)
            tried.extend(i for i in ids if i not in tried)
        b.require(r["inspect"] is inspect and r["index"] == j, "Noncausal observation")
        status.append(r["status"])
        ok = r["status"] == "accepted"
        if ok:
            accepted.append(j)
        b.require(r["status"] in ("accepted", "failure", "depth", "capped")
                  and bool(r["message"]) != ok and (ok or not r["used"]), "Invalid trial")
        legal = {f"ratiMined{i}" for i in ids if i in tried and info["established"][i]}
        b.require(len(set(r["used"])) == len(r["used"]) and
                  set(r["used"]) <= legal | (set(saved)-{None}), "Impossible dependency")
        if deps := [k for k in r["used"] if k in legal]:
            used.append([j, deps])
        if deps := [k for k in r["used"] if k in saved]:
            old.append([j, deps])
        if plan == "after":
            tried.extend(i for i in ids if i not in tried)
        extra = check(r)
        b.require(all(b.nat(r[k]) for k in ("work", "search", "pre")) and r["search"] > 0
                  and r["pre"] >= (extra if inspect else 0)
                  and r["work"] >= r["pre"] + r["search"] + (extra if not inspect else 0),
                  "Unpaid inspection, retry or late acquisition")
        cost["work"] += r["work"]
        cost["search"] += r["search"]
    cost["setup"] = sum(bills)
    cost["failed"] = sum(c for i, c in zip(tried, bills, strict=True) if not info["established"][i])
    result = dict(action=action, leaf=leaf, tried=tried, bought=steps[-1]["helpers"], found=found,
                  status=status, selected=selected, accepted=accepted, used=used, old=old,
                  inspected=inspected, rules=rules)
    return result, cost


def decode(info, items, rows, model=None):
    names = PLANS + ((LIVE,) if model else ())
    n = len(names)
    b.require(len(rows) == (1+len(items))*n*n+1 and rows[-1] ==
              dict(phase="checked", names=[k for k, _ in items]), "Missing source check")
    ordered = [[[] for _ in names] for _ in names]
    stream = iter(rows)
    for j in range(len(items)+1):
        for rep in range(n):
            for pos in range(n):
                arm = (pos+rep+j) % n
                row = next(stream)
                b.require((row["rep"], row["position"], row["arm"], row["phase"]) ==
                          (rep, pos, arm, "step" if j else "open"), "Wrong schedule")
                ordered[arm][rep].append(row)
    x = policy.observe("", items[0][1], count=info["proposals"])
    results = {}
    for i, name in enumerate(names):
        copies = [account(info, seq, i, x, model) for seq in ordered[i]]
        flags = copies[0][0]
        b.require(all(f == flags for f, _ in copies), f"Outcome drift for {name}")
        if name != "direct" and i:
            b.require(all(flags[k] == results["pass"][k] for k in ("selected", "rules")),
                      "Rule selection changed")
        if name == LIVE:
            fixed = results[PLANS[flags["action"]]]
            b.require(all(fixed[k] == v for k, v in flags.items() if k != "leaf"),
                      "Live action differs from fixed control")
        charges = {k: round(median(c[k] for _, c in copies)) for k in copies[0][1]}
        results[name] = dict(flags, **charges, trials=[c["work"] for _, c in copies])
    return dict(family=info["family"], group=info["group"], lines=info["lines"], first=x,
                prior=bool(info["prior_other"] or info["prior_purchase"]), arms=results)


def read_block(root, key, items, model):
    out = root / key
    inputs, _ = files(key, items, model)
    log = out / "trials.jsonl"
    b.require(set(out.iterdir()) == {log, *(out / k for k in inputs)}
              and all((out / k).read_text() == v for k, v in inputs.items()),
              f"Input mismatch in {key}")
    rows = [json.loads(s) for s in log.read_text().splitlines()]
    result = decode(panel.metadata()[key], items, rows, model)
    return dict(result, digest=b.sha(log), key=key)


def load(root, models=None):
    models = models or {}
    b.require(set(root.iterdir()) == {root / k for k in panel.WINDOWS}, "Incomplete panel")
    return [read_block(root, k, items, models.get(k)) for k, items in panel.streams()]


def fold(rows, group):
    train = policy.points([r for r in rows if r["group"] != group], PLANS)
    model = policy.Trainer(train).fit(MENU, scope=2, depth=1, min_groups=2)
    return dict(model=model, cells=policy.cells(model, train), menu=list(MENU))


def fit(rows):
    return {group: fold(rows, group) for group in sorted({r["group"] for r in rows})}


def lock(out, create=False):
    if create:
        b.require(not (out / "test").exists(), "Refusing to fit after deployment")
    rows = load(out / "dev")
    groups = fit(rows)
    models = {r["key"]: groups[r["group"]]["model"] for r in rows}
    ex.persist(out / "fit.json", groups, create)
    ex.persist(out / "policy.json", models, create)
    ex.persist(out / "manifest.json", panel.metadata(), create)
    code = ("ProofBenchCore.lean", "SourceReuseCore.lean", "StopTree.lean", "PurchasePolicy.lean",
            "MinedBoundsCore.lean", "OrderHints.lean", "BoundRetrieval.lean", "BoundPurchase.lean",
            "source_reuse.py", "transfer_streams.py", "stop_benchmark.py", "stop_policy.py", "residual_benchmark.py",
            "purchase_policy.py", "mixed_demand.py", "bound_purchase.py", "purchase_experiment.py")
    meta = dict(ex.environment(code), prize=policy.PRICE, dev={r["key"]: r["digest"] for r in rows},
                manifest=b.sha(out / "manifest.json"), fit=b.sha(out / "fit.json"),
                policy=b.sha(out / "policy.json"))
    ex.persist(out / "lock.json", meta, create)
    print("Frozen folds", meta["policy"], flush=True)
    return rows, groups, models


def signatures(rows, controls=False):
    for r in rows:
        for name, arm in r["arms"].items():
            if controls and name == LIVE:
                continue
            yield (r["key"], r["first"], name, arm["action"], arm["leaf"], arm["tried"],
                   arm["bought"], arm["found"], arm["selected"], arm["inspected"], arm["status"],
                   arm["accepted"], arm["used"], arm["old"], arm["rules"])


def verify(out, create=False):
    if __package__:
        from . import purchase_report as report
    else:
        import purchase_report as report
    dev, groups, models = lock(out)
    rows = load(out / "test", models)
    b.require(list(signatures(dev)) == list(signatures(rows, True)), "Control outcomes changed")
    result = report.bounds(rows, groups, PLANS, LIVE)
    result["measurements"] = {r["key"]: r["digest"] for r in rows}
    ex.persist(out / "results.json", result, create)
    report.brief(result)
    return rows, models


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "dev", "lock", "test", "run", "report",
                                          "verify", "compare"))
    parser.add_argument("out", nargs="?", type=Path)
    parser.add_argument("repeat", nargs="?", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    out, action = args.out, args.action
    if action == "build":
        modules = ["Mathlib." + w.family.replace("/", ".") for w in panel.WINDOWS.values()]
        subprocess.run(["lake", "build", "examples.BoundPurchase", "examples.GeneratedRuleAudit",
                        *modules], cwd=b.ROOT, check=True)
        return
    if not out or action == "compare" and not args.repeat:
        parser.error("Specify the required data directories")
    if action in ("dev", "run"):
        measure(out / "dev", {}, args.jobs)
    if action in ("lock", "run"):
        lock(out, create=True)
    if action in ("test", "run"):
        measure(out / "test", lock(out)[2], args.jobs)
    if action in ("verify", "run", "report"):
        verify(out, create=action != "verify")
    if action == "compare":
        a, m = verify(out)
        c, n = verify(args.repeat)
        b.require(m == n and list(signatures(a)) == list(signatures(c)), "Different replays")
        print("Identical fits, decisions, proof identities, attempts and dependencies")


if __name__ == "__main__":
    main()
