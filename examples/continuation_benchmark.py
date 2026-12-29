"""Try grind before and after simplification in one command.

    python3 -B examples/continuation_benchmark.py build
    python3 -B examples/continuation_benchmark.py run NEW_DIRECTORY
    python3 -B examples/continuation_benchmark.py verify DIRECTORY

Use --wrappers for the targeted wrapper cases or --wide for the two later screens.
No fitting. Confirmation was set aside after the original residual experiment.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess

if __package__:
    from . import residual_benchmark as b, residual_confirmation as fresh
    from . import residual_wide, residual_wrappers
else:
    import residual_benchmark as b
    import residual_confirmation as fresh
    import residual_wide
    import residual_wrappers

ROUTES = ("original", "rewritten", "rewrite_first", "original_first")
PAIR = "Algebra/Order/Group/Unbundled/Abs"


def configs(wrappers=False, wide=False):
    if wide:
        yield from residual_wide.configs()
        return
    if wrappers:
        yield from residual_wrappers.configs()
        yield residual_wrappers.synthetic()
        return
    for spec, (split, family, goals) in zip(fresh.SOURCES, fresh.entries(), strict=True):
        yield dict(split=split, family=family, source="Mathlib." + family.replace("/", "."),
                   sha256=spec[3], cap=200000, suppliedProof="", unfoldKey=None, predicates=[],
                   goals=goals, repeats=4)
    for challenge in (False, True):
        for entry in b.plans(challenge):
            if entry["task"] != "ordinary":
                continue
            cfg = dict(entry["plan"], family=entry["family"], split=entry["split"], repeats=4)
            yield cfg
            if entry["family"] == PAIR:
                goals = [g for g in cfg["goals"] if g["line"] in (233, 236)]
                yield dict(cfg, split="pair", goals=[dict(g, offset=i) for i, g in enumerate(goals)])


def paths(out, cfg):
    name = cfg["split"] + "." + cfg["family"].replace("/", ".")
    return out / (name + ".json"), out / (name + ".jsonl")


def run_file(out, cfg):
    config, log = paths(out, cfg)
    config.write_text(b.dump(cfg))
    src = (residual_wrappers.PAIR if cfg["family"] == "ContinuationPair"
           else b.sources.MATHLIB / (cfg["family"] + ".lean"))
    raw = subprocess.check_output(
        ["lake", "env", "lean", "-j1", "--run", "examples/ContinuationBenchmark.lean",
         src, config.resolve(), "tasks" if cfg.get("tasks") else cfg["split"]],
        env=dict(os.environ, LEAN_NUM_THREADS="1"),
        text=True, cwd=b.ROOT)
    log.write_text("".join(b.dump(json.loads(l[3:])) for l in raw.splitlines() if l.startswith("C1 ")))
    return config.name


def decode(cfg, rows):
    """Check every paired outcome and all sixteen positions, including misses."""
    groups, cursor = [], 0
    for g in cfg["goals"]:
        label = f'{cfg["family"]}:{g["line"]}'
        runs = {a: [] for a in ROUTES}
        for rep in range(4):
            for pos in range(4):
                row = rows[cursor]
                cursor += 1
                arm = ROUTES[(g["offset"]+rep+pos) % 4]
                b.require((row["phase"], row["line"], row["arm"], row["repeat"], row["position"])
                          == ("trial", g["line"], arm, rep, pos), f"Schedule {label}")
                runs[arm].append(row["bill"])
        group = dict(label=label, bills={a: b.summary(data) for a, data in runs.items()})
        if cfg["split"] == "pair":
            info = rows[cursor]
            cursor += 1
            b.require(info["phase"] == "pair" and info["line"] == g["line"], "Missing pair")
            group.update(target=info["target"], features=info["features"])
        groups.append(group)
    b.require(cursor == len(rows), "Unexpected rows")
    return groups


def analyze(rows):
    table = {}
    for a in ROUTES:
        ok = [g["label"] for g in rows if g["bills"][a]["ok"]]
        table[a] = dict(accepted=ok, hb=sum(g["bills"][a]["hb"] for g in rows),
                        ns=sum(g["bills"][a]["ns"] for g in rows))
    baseline = set(table["original"]["accepted"])
    union = baseline | set(table["rewritten"]["accepted"])
    for values in table.values():
        got = set(values["accepted"])
        values.update(added=sorted(got - baseline), lost=sorted(baseline - got),
                      missing_union=sorted(union - got), beyond_union=sorted(got - union))
    return dict(goals=len(rows), union=len(union), arms=table)


def verify(out, create=False, wrappers=False, wide=False):
    expected, slices, files = set(), {}, {}
    for cfg in configs(wrappers, wide):
        config, log = paths(out, cfg)
        b.require(config.read_text() == b.dump(cfg), f"Changed source plan {config}")
        items = decode(cfg, [json.loads(s) for s in log.read_text().splitlines()])
        slices.setdefault(cfg["split"], []).extend(items)
        files[config.stem] = analyze(items)
        expected.update((config, log))
    if not wide:
        left, right = slices["pair"]
        b.require(left["features"] == right["features"] and left["target"] == right["target"],
                  "Residual pair changed")
    if wrappers:
        one, two = residual_wrappers.synthetic()["goals"]
        b.require(b.statement_features(one["header"], False) == b.statement_features(
            two["header"], False), "Different statement features")
        b.require(left["target"] == "p" and len(left["features"]) == b.SIZE
                  and [[g["bills"][a]["ok"] for a in ROUTES] for g in (left, right)] ==
                  [[True, False, True, True], [False, True, True, True]], "Changed rollback example")
    result = dict(splits={k: analyze(v) for k, v in slices.items()}, files=files,
                  pair=slices.get("pair", []), sha256={p.name: b.sha(p) for p in expected})
    results = out / "summary.json"
    if create:
        with results.open("x") as f:
            f.write(b.dump(result))
    b.require(results.read_text() == b.dump(result), "Continuation receipt mismatch")
    b.require(set(out.iterdir()) == expected | {results}, "Unexpected continuation files")
    for name, group in result["splits"].items():
        print(name, group["goals"], group["union"], "union")
        for arm, r in group["arms"].items():
            print(" ", arm, len(r["accepted"]), "accepted,", len(r["lost"]), "lost,",
                  r["hb"], "raw")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "run", "verify"))
    parser.add_argument("out", type=Path, nargs="?")
    parser.add_argument("--jobs", type=int, default=1)
    panel = parser.add_mutually_exclusive_group()
    panel.add_argument("--wrappers", action="store_true")
    panel.add_argument("--wide", action="store_true")
    args = parser.parse_args()
    if (args.action == "build") != (args.out is None) or args.jobs < 1:
        parser.error("Check directory and worker count")
    if args.action == "build":
        names = sorted({cfg["source"] for cfg in configs(args.wrappers, args.wide)})
        subprocess.run(["lake", "build", "examples.ContinuationBenchmark", *names],
                       check=True, cwd=b.ROOT)
        return
    if args.action == "run":
        args.out.mkdir(parents=True, exist_ok=False)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for name in pool.map(lambda cfg: run_file(args.out, cfg), configs(args.wrappers, args.wide)):
                print(name, flush=True)
    verify(args.out, create=args.action == "run", wrappers=args.wrappers, wide=args.wide)


if __name__ == "__main__":
    main()
