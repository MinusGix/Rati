"""Same snapshot, same final route, with or without a paid simplifier rule.

    python3 -B examples/reuse_control.py run NEW_DIRECTORY
    python3 -B examples/reuse_control.py verify DIRECTORY

An exploratory comparison. For toIcoMod only, remove the inverse rewrite
from the local unfolding step in all three arms.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess

if __package__:
    from . import residual_benchmark as b, residual_blocks as blocks
else:
    import residual_benchmark as b
    import residual_blocks as blocks

ARMS = ("unfold", "free", "helper")


def configs():
    for split, family, plan in blocks.entries():
        p = dict(plan, repeats=3, routes=list(ARMS))
        yield dict(task="reuse", split=split, family=family, plan=p)


def run(out):
    out.mkdir(parents=True, exist_ok=False)
    for cfg in configs():
        config, log = b.paths(out, cfg)
        config.write_text(b.dump(cfg["plan"]))
        source = b.sources.MATHLIB / (cfg["family"] + ".lean")
        raw = subprocess.check_output(["lake", "env", "lean", "-j1", "--run",
                                       "examples/ReuseControl.lean", source, config.resolve()],
                                      text=True, env=dict(os.environ, LEAN_NUM_THREADS="1"), cwd=b.ROOT)
        log.write_text("".join(b.dump(json.loads(s[3:])) for s in raw.splitlines()
                               if s.startswith("C1 ")))
        print(cfg["family"], flush=True)

def decode(cfg, records):
    """Check the whole rotation, including failed attempts and unused helpers."""
    goals = cfg["plan"]["goals"]
    family = cfg["family"]
    n = len(ARMS)
    b.require(len(records) == n + (len(goals) - 1) * n**2, f"{family} schedule")
    for rep, r in enumerate(records[:n]):
        b.require((r["phase"], r["repeat"], r["line"]) == ("setup", rep, goals[0]["line"]),
                  f"{family} setup")
    setup = b.summary([r["bill"] for r in records[:n]])
    b.require(setup["ok"] and not setup["used"], f"{family} helper failure")
    trials, rows = iter(records[n:]), []
    for goal in goals[1:]:
        tag = f'{family}:{goal["line"]}'
        bills = {a: [] for a in ARMS}
        for rep in range(n):
            for pos in range(n):
                a = ARMS[(goal["offset"] + rep + pos) % n]
                t = next(trials)
                b.require((t["phase"], t["repeat"], t["position"], t["arm"],
                           t["line"], t["observation"]) ==
                          ("trial", rep, pos, a, goal["line"], None), f"{tag} action order")
                item = t["bill"]
                b.require(item["status"] in ("accepted", "failure")
                          and (a == "helper" or not item["used"]), f"{tag} invalid outcome")
                bills[a].append(item)
        rows.append(dict(id=tag, bills={a: b.summary(bs) for a, bs in bills.items()}))
    return dict(split=cfg["split"], family=family, setup=setup, rows=rows)


def waits(files, baseline):
    """Buy once, after k goals, if the block has another goal.

    Compare switching to the paid route with continuing the same unassisted
    route throughout. Each trial starts from the snapshot of its own arm.
    """
    def value(k):
        gain = buys = 0
        lost, added = [], []
        for f in files:
            if k >= len(f["rows"]):
                continue
            buys += 1
            gain -= f["setup"]["hb"]
            for r in f["rows"][k:]:
                a, c = (r["bills"][arm] for arm in (baseline, "helper"))
                gain += a["hb"] - c["hb"]
                if a["ok"] != c["ok"]:
                    (lost if a["ok"] else added).append(r["id"])
        return dict(buys=buys, saved=gain, added=added, lost=lost)
    return [value(k) for k in range(1 + max(len(f["rows"]) for f in files))]


def totals(files):
    rows = [r for f in files for r in f["rows"]]

    def cost(a):
        by_id = {r["id"]: r["bills"][a] for r in rows}
        setups = [f["setup"] for f in files] if a == "helper" else []
        charges = [*setups, *by_id.values()]
        return dict(accepted=[k for k, v in by_id.items() if v["ok"]],
                    used=[k for k, v in by_id.items() if v["used"]],
                    hb=sum(v["hb"] for v in charges), ns=sum(v["ns"] for v in charges),
                    setup_hb=sum(v["hb"] for v in setups))

    arms = {a: cost(a) for a in ARMS}
    helper = set(arms["helper"]["accepted"])
    for a in ("unfold", "free"):
        other = set(arms[a]["accepted"])
        arms[a].update(added=sorted(helper - other), lost=sorted(other - helper),
                       saved=arms[a]["hb"] - arms["helper"]["hb"])
    return dict(goals=len(rows), arms=arms, waits={a: waits(files, a) for a in ("unfold", "free")})


def verify(out, create=False):
    expected = {out / "summary.json"}
    files, hashes = [], {}
    for cfg in configs():
        config, log = b.paths(out, cfg)
        b.require(config.read_text() == b.dump(cfg["plan"]), f"Changed plan {config}")
        files.append(decode(cfg, [json.loads(s) for s in log.read_text().splitlines()]))
        expected.update((config, log))
        hashes[log.name] = b.sha(log)
    result = dict(sha256=hashes, by_file={f["family"]: totals([f]) for f in files},
                  splits={s: totals([f for f in files if f["split"] == s])
                          for s in ("train", "val", "test")})
    path = out / "summary.json"
    if create:
        with path.open("x") as target:
            target.write(b.dump(result))
    b.require(set(out.iterdir()) == expected, f"Unexpected files in {out}")
    b.require(path.read_text() == b.dump(result), "Changed control result")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run", "verify"))
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    if args.action == "run":
        run(args.out)
    data = verify(args.out, create=args.action == "run")
    for split, d in data["splits"].items():
        print(split, d["goals"], "goals")
        for name, a in d["arms"].items():
            print(name, len(a["accepted"]), "proofs", len(a["used"]), "uses", a["hb"], "raw")
