"""Generate all complete bound rules before opening the candidate statement.

    python3 -B examples/mined_bounds.py run NEW_DIRECTORY
    python3 -B examples/mined_bounds.py verify DIRECTORY

The source boundary and three-role template are given. The Lean process
first reads a truncated source, then one request, then the full plan. Only the lattice
file includes a later workload. The two other files check generation.
"""
import argparse
import json
import os
from pathlib import Path
from statistics import median
import subprocess

if __package__:
    from . import bundle_search as bundle, residual_benchmark as b
else:
    import bundle_search as bundle
    import residual_benchmark as b


def inputs():
    for cfg in bundle.configs():
        family = cfg["family"]
        if family == bundle.join_hints.FAMILY:
            cfg = next(bundle.configs(True))
        else:
            cfg["plan"]["goals"] = cfg["plan"]["goals"][:1]
            cfg["plan"]["predicates"] = cfg["plan"]["predicates"][:1]
        plan = cfg["plan"]
        plan["repeats"] = 10
        start = plan["goals"][0]["start"]
        src = b.sources.MATHLIB / (family + ".lean")
        lines = src.read_text().splitlines(keepends=True)
        prefix = "".join(lines[:start-1]) + "theorem ratiMarker : True := by trivial\n"
        yield cfg, src, prefix


def run(out):
    out.mkdir(parents=True, exist_ok=False)
    for cfg, src, prefix in inputs():
        config, log = b.paths(out, cfg)
        short = config.with_suffix(".lean")
        short.write_text(prefix)
        request = config.with_suffix(".request")
        predicates = cfg["plan"]["predicates"]
        request.write_text(predicates[1] if len(predicates) > 1 else "")
        config.write_text(b.dump(cfg["plan"]))
        line = cfg["plan"]["goals"][0]["start"]
        command = ["lake", "env", "lean", "-j1", "--run", "examples/MinedBounds.lean",
                   short.resolve(), cfg["plan"]["source"], str(line), src, config.resolve(), request.resolve()]
        p = subprocess.run(command, text=True, cwd=b.ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.returncode:
            raise RuntimeError(f'{cfg["family"]}: {p.stdout[-900:]}')
        log.write_text("".join(b.dump(json.loads(s[3:])) for s in p.stdout.splitlines()
                               if s.startswith("C1 ")))
        print(cfg["family"], flush=True)

def decode(plan, logs):
    n = plan["repeats"]
    goals = plan["goals"][1:]
    count = 2*n + 2 + (n if goals else 0) + 5*n*len(goals)
    b.require(len(logs) == count, "Incomplete mining panel")
    it = iter(logs)
    proposals = logs[0]["proposals"]
    b.require(proposals and all(len(a) == 3 for a in proposals), "Missing bundles")
    setups, scan, ns = [[], []], [[], []], [[], []]
    receipts = None
    for rep in range(n):
        for pos in range(2):
            r = next(it)
            buy = (pos+rep) % 2 == 1
            b.require((r["phase"], r["repeat"], r["position"]) == ("setup", rep, pos)
                      and r["buy"] is buy and r["proposals"] == proposals
                      and r["success"] == ([True] * len(proposals) if buy else [])
                      and r["helpers"] == ([f"ratiMined{i}" for i in range(len(proposals))]
                                           if buy else [])
                      and 0 < r["scan"] <= r["heartbeats"] and r["wall_ns"] > 0,
                      "Changed or failed candidate")
            setups[buy].append(r["heartbeats"])
            scan[buy].append(r["scan"])
            ns[buy].append(r["wall_ns"])
        if rep == 0:
            receipts = next(it)
            b.require(receipts["phase"] == "checked" and len(receipts["types"]) == len(proposals)
                      and receipts["names"] == [f"ratiMined{i}" for i in range(len(proposals))],
                      "Missing generated theorem")
    names = receipts["names"]
    deferred = []
    if goals:
        rs = [next(it) for _ in range(n)]
        deferred = rs[0]["helpers"]
        b.require(deferred and set(deferred) <= set(names), "Missing requested helper")
        for i, r in enumerate(rs):
            b.require((r["phase"], r["repeat"], r["position"]) == ("requested", i, 0)
                      and r["buy"] is True and r["helpers"] == deferred
                      and r["success"] == [True] * len(deferred) and r["proposals"] == proposals
                      and 0 < r["scan"] <= r["heartbeats"] and r["wall_ns"] > 0,
                      "Wrong deferred purchase")
        setups.append([r["heartbeats"] for r in rs])
        scan.append([r["scan"] for r in rs])
        ns.append([r["wall_ns"] for r in rs])
    match = next(it)
    b.require(match["phase"] == "match" and match["name"] in names, "Missing exact match")
    setups = [round(median(a)) for a in setups]
    indexes = [0, 1, 0, 1, 2] if goals else []
    arms = [dict(hb=setups[i], ns=round(median(ns[i])), accepted=[], dependencies={},
                 selection={}, work=[]) for i in indexes]
    for g in goals:
        records = [[] for _ in arms]
        for rep in range(n):
            for pos in range(5):
                r = next(it)
                mask = (g["offset"] + rep + pos) % 5
                buy, focus = mask in (1, 3, 4), mask >= 2
                b.require((r["phase"], r["repeat"], r["position"], r["line"]) ==
                          ("later", rep, pos, g["line"]) and r["buy"] is buy and r["filter"] is focus
                          and r["status"] in ("accepted", "failure") and r["heartbeats"] > 0
                          and r["wall_ns"] > 0, "Changed later measurement")
                sel = r["selected"]
                b.require(sel == sorted(set(sel)) and all(0 <= i < len(names) for i in sel)
                          and (focus or sel == list(range(len(names))))
                          and (not r["used"] or (buy and r["status"] == "accepted"))
                          and (mask != 4 or set(r["used"]) <= set(deferred))
                          and set(r["used"]) <= {names[i] for i in sel}, "Invalid operation filter")
                records[mask].append(r)
        for arm, data in zip(arms, records, strict=True):
            first = data[0]
            b.require(all(first[k] == row[k] for k in ("used", "selected", "status") for row in data),
                      "Unstable operation choice or proof")
            if first["status"] == "accepted":
                arm["accepted"].append(g["line"])
            arm["dependencies"][str(g["line"])] = first["used"]
            arm["selection"][str(g["line"])] = first["selected"]
            arm["work"].append(round(median(r["heartbeats"] for r in data)))
            arm["hb"] += arm["work"][-1]
            arm["ns"] += round(median(r["wall_ns"] for r in data))
    for i, j in ([(0, 1), (2, 3), (2, 4)] if goals else []):
        plain, paid = arms[i], arms[j]
        b.require(plain["selection"] == paid["selection"], "Different primitive menus")
        diff = [a - b for a, b in zip(plain["work"], paid["work"], strict=True)]
        paid["net"] = [setups[0] - setups[indexes[j]] + sum(diff[:h])
                       for h in range(1, len(diff)+1)]
        paid["lost"] = sorted(set(plain["accepted"]) - set(paid["accepted"]))
        paid["added"] = sorted(set(paid["accepted"]) - set(plain["accepted"]))
    if goals:
        seen = arms[2]["selection"][str(goals[0]["line"])]
        b.require(deferred == [names[i] for i in seen], "Changed first-request selection")
    menu = ("all", "all_paid", "focus", "focus_paid", "requested") if goals else ()
    return dict(proposals=proposals, checked=receipts, match=match["name"], setup=setups,
                deferred=deferred, scan=[round(median(a)) for a in scan],
                arms=dict(zip(menu, arms, strict=True)))


def verify(out, create=False):
    expected = {out / "summary.json"}
    tables, logs = {}, {}
    for cfg, _, prefix in inputs():
        config, log = b.paths(out, cfg)
        plan = cfg["plan"]
        short, request = config.with_suffix(".lean"), config.with_suffix(".request")
        b.require(config.read_text() == b.dump(plan), "Changed mining plan")
        b.require(short.read_text() == prefix, "Changed boundary")
        b.require(request.read_text() == (plan["predicates"][1] if len(plan["goals"]) > 1 else ""),
                  "Unexpected demand information")
        tables[cfg["family"]] = decode(plan, [json.loads(s) for s in log.read_text().splitlines()])
        expected.update((config, log, short, request))
        logs[log.name] = b.sha(log)
    path = out / "summary.json"
    result = dict(sha256=logs, files=tables)
    if create:
        with path.open("x") as dest:
            dest.write(b.dump(result))
    b.require(set(out.iterdir()) == expected and path.read_text() == b.dump(result),
              "Changed mining results")
    return tables


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run", "verify"))
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    if args.action == "run":
        run(args.out)
    tables = verify(args.out, create=args.action == "run")
    for name, data in tables.items():
        print(name, len(data["proposals"]), "proposals, exact match", data["match"])
        for arm, v in data["arms"].items():
            print(" ", arm, len(v["accepted"]), "accepted,", v["hb"], "raw")
