"""Measure type-based nomination, including when direct search already works.

    python3 -B examples/bundle_search.py run NEW_DIRECTORY
    python3 -B examples/bundle_search.py verify DIRECTORY

The join motivated the rule. Set and Finset are two concrete presentations
of the same structure. The earlier A2 included Set.
"""
import argparse
import json
import os
from pathlib import Path
from statistics import median
import subprocess

if __package__:
    from . import residual_benchmark as b, join_hints, source_reuse
else:
    import residual_benchmark as b
    import join_hints
    import source_reuse

SOURCES = (
    (join_hints.FAMILY, join_hints.SHA, (117,)),
    ("Data/Set/Basic", "5d61e1e40f1209ddcf671fe83893caf994ffc313e0085f1d3de47538964fb78d",
     (711, 806)),
    ("Data/Finset/Lattice/Basic", "3b88ad5092c42e65554593c9be3e790ad348ee577b0d47795b8c8722903ee9c9",
     (269, 272)),
)
ARMS = ("direct", "nominate", "live", "retry")


def configs(reuse=False):
    sources = [(join_hints.FAMILY, join_hints.SHA, join_hints.LINES)] if reuse else SOURCES
    for family, digest, numbers in sources:
        path = b.sources.MATHLIB / (family + ".lean")
        b.require(b.sha(path) == digest, f"Changed source {family}")
        lines = path.read_text().splitlines()
        goals = []
        for i, line in enumerate(numbers):
            start = line
            while lines[start-2].startswith(("@[", "/--")):
                start -= 1
            text = lines[line-1].split(" :=", 1)[0]
            kind, name, header = text.split(" ", 2)
            b.require(kind == "theorem", "Expected theorem")
            goals.append(dict(start=start, line=line, target=name, header=" " + header, offset=i))
        yield dict(family=family, plan=dict(source="Mathlib." + family.replace("/", "."),
                   goals=goals, sha256=digest, repeats=8, cap=200000, unfoldKey=None,
                   suppliedProof="", predicates=[source_reuse.signature(g["header"], infer=True)
                                                 for g in goals]))


def run(out):
    out.mkdir(parents=True, exist_ok=False)
    for reuse, cfg in ((r, spec) for r in (False, True) for spec in configs(r)):
        config, log = (out / "block.json", out / "block.jsonl") if reuse else b.paths(out, cfg)
        mode = ["reuse"] if reuse else []
        config.write_text(b.dump(cfg["plan"]))
        src = b.sources.MATHLIB / (cfg["family"] + ".lean")
        raw = subprocess.check_output(["lake", "env", "lean", "-j1", "--run",
                                       "examples/BundleSearch.lean", *mode, src, config.resolve()],
                                      text=True, cwd=b.ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"))
        log.write_text("".join(b.dump(json.loads(s[3:])) for s in raw.splitlines()
                               if s.startswith("C1 ")))
        print(cfg["family"], "reuse" if reuse else "selection", flush=True)

def decode(cfg, trials):
    goals = cfg["plan"]["goals"]
    n = cfg["plan"]["repeats"]
    b.require(len(trials) == len(goals) * n * len(ARMS), "Bundle schedule incomplete")
    records = iter(trials)
    result = {}
    for g in goals:
        key = f'{cfg["family"]}:{g["line"]}'
        by_arm = {a: [] for a in ARMS}
        for rep in range(n):
            for pos in range(len(ARMS)):
                a = ARMS[(g["offset"] + rep + pos) % len(ARMS)]
                row = next(records)
                b.require((row["line"], row["arm"], row["repeat"], row["position"]) ==
                          (g["line"], a, rep, pos), "Bundle schedule changed")
                c = row["bill"]
                b.require(all(b.nat(row[k]) for k in ("signature", "lookup", "scanned"))
                          and (row["signature"] > 0) == (a == "nominate")
                          and row["lookup"] + row["signature"] < c["heartbeats"]
                          and c["status"] in ("accepted", "failure")
                          and not c["used"], "Unexpected nomination bill")
                by_arm[a].append(row)
        arms = {}
        for a, rs in by_arm.items():
            first = rs[0]
            b.require(all((r["roles"], r["scanned"]) == (first["roles"], first["scanned"])
                          for r in rs), "Unstable nomination")
            arms[a] = dict(b.summary([r["bill"] for r in rs]),
                           roles=first["roles"], scanned=first["scanned"],
                           lookup=round(median(r["lookup"] for r in rs)),
                           signature=round(median(r["signature"] for r in rs)))
        reference = arms["nominate"]
        roles = reference["roles"]
        b.require(len(roles) == 3 and reference["scanned"] > 0 and reference["lookup"] > 0,
                  "Missing eager scan")
        if cfg["family"] == join_hints.FAMILY:
            b.require(roles == [[k] for k in join_hints.HINTS], "Different join bundle")
        for a in ("direct", "live", "retry"):
            r = arms[a]
            if r["scanned"]:
                b.require(a != "direct" and r["scanned"] == reference["scanned"]
                          and r["roles"] == roles and r["lookup"] > 0, "Different live hints")
            else:
                b.require(r["roles"] == [] and r["lookup"] == 0, "Partial scan")
        b.require(bool(arms["retry"]["scanned"]) != arms["direct"]["ok"],
                  "Retry must only fire on a direct failure")
        b.require(arms["live"]["ok"] == reference["ok"], "Changed live proof")
        result[key] = arms
    return result


def matched(plan, trials):
    """Two complete commands per goal and repetition, sharing only the starting snapshot."""
    goals, n = plan["goals"], plan["repeats"]
    b.require(len(trials) == len(goals) * 2 * n, "Incomplete reuse panel")
    costs = {a: [[] for _ in goals] for a in (False, True)}
    rows = iter(trials)
    for rep in range(n):
        for g in goals:
            for pos in range(2):
                r = next(rows)
                buy = (g["offset"] + rep + pos) % 2 == 1
                b.require((r["repeat"], r["position"]) == (rep, pos) and r["buy"] is buy
                          and all(b.nat(r[k]) and r[k] > 0 for k in ("wall_ns", "heartbeats")),
                          "Changed reuse order or charge")
                if g["offset"] == 0:
                    b.require(r["phase"] == "prepare" and r["rules"] == list(join_hints.HINTS),
                              "Expected the same independently located hints on both sides")
                else:
                    b.require(r["phase"] == "later" and r["line"] == g["line"] and r["used"] is buy,
                              "Mismatched proof identity or dependency")
                costs[buy][g["offset"]].append(r)

    def summarize(arm):
        hb = [round(median(r["heartbeats"] for r in rs)) for rs in costs[arm]]
        ns = [round(median(r["wall_ns"] for r in rs)) for rs in costs[arm]]
        return dict(hb=sum(hb), setup=hb[0], ns=sum(ns), work=hb[1:])

    base, paid = summarize(False), summarize(True)
    per_goal = [x-y for x, y in zip(base["work"], paid["work"], strict=True)]
    prefixes = [sum(per_goal[:h]) + base["setup"] - paid["setup"]
                for h in range(1, len(goals))]
    return dict(plain=base, paid=paid, net=prefixes, targets=[g["line"] for g in goals[1:]])


def verify(out, create=False):
    expected = {out / "summary.json"}
    tables, hashes = {}, {}
    for cfg in configs():
        config, log = b.paths(out, cfg)
        b.require(config.read_text() == b.dump(cfg["plan"]), "Unexpected bundle configuration")
        tables.update(decode(cfg, [json.loads(s) for s in log.read_text().splitlines()]))
        hashes[log.name] = b.sha(log)
        expected.update((config, log))
    path = out / "summary.json"
    config, log = out / "block.json", out / "block.jsonl"
    plan = next(configs(reuse=True))["plan"]
    b.require(config.read_text() == b.dump(plan), "Different block")
    block = matched(plan, [json.loads(s) for s in log.read_text().splitlines()])
    hashes[log.name] = b.sha(log)
    expected.update((config, log))
    result = dict(sha256=hashes, targets=tables, block=block)
    if create:
        with path.open("x") as dest:
            dest.write(b.dump(result))
    b.require(set(out.iterdir()) == expected and path.read_text() == b.dump(result),
              "Changed nomination receipts")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run", "verify"))
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    if args.action == "run":
        run(args.out)
    results = verify(args.out, create=args.action == "run")
    print("Later proofs", len(results["block"]["targets"]), "raw saved", results["block"]["net"][-1])
    for name, table in results["targets"].items():
        print(name, table["nominate"]["roles"])
        for arm, v in table.items():
            print(" ", arm, v["ok"], v["hb"], "raw,", v["scanned"], "scanned")
