"""Train once, freeze, then launch Lean on separate files. See LOGICAL_RESIDUALS.md.

    python3 -B examples/residual_experiment.py build
    python3 -B examples/residual_experiment.py run NEW_DIRECTORY
    python3 -B examples/residual_experiment.py verify DIRECTORY
    python3 -B examples/residual_experiment.py compare DIRECTORY REPEAT_DIRECTORY
"""
import argparse
import json
from pathlib import Path
import subprocess

if __package__:
    from . import residual_benchmark as bench, residual_policy as policy
    from . import residual_purchase as purchase, residual_report as report
else:
    import residual_benchmark as bench
    import residual_policy as policy
    import residual_purchase as purchase
    import residual_report as report


def build():
    modules = ["examples.LogicalLearningAudit", "examples.ResidualBenchmark",
               "examples.ResidualReceipts", "examples.JoinHints"]
    for challenge in (False, True):
        modules.extend(f["plan"]["source"] for f in bench.plans(challenge))
    subprocess.run(["lake", "build", *modules], cwd=bench.ROOT, check=True)


def persist(path, value, create):
    text = bench.dump(value)
    if create:
        with path.open("x") as dest:
            dest.write(text)
    else:
        bench.require(path.read_text() == text, f"Recomputed content differs at {path}")


def lock(out, create=False):
    """Reproduce the choice using only development logs. No test outcomes enter."""
    files = bench.load(out / "dev", "dev")
    model, details = policy.train(report.flatten(files))
    bids = purchase.analyze(report.blocks([f for f in files if f["split"] == "train"]))
    model["offers"] = {price: [g["best"], g["best_free"]] for price, g in bids["grid"].items()}
    persist(out / "policy.json", model, create)
    persist(out / "fit.json", details, create)
    packages = json.loads((bench.ROOT / "lake-manifest.json").read_bytes())["packages"]
    code = ("ProofBenchCore.lean", "SourceReuseCore.lean", "StopTree.lean", "ResidualGate.lean",
            "ResidualBenchmark.lean", "stop_benchmark.py", "stop_policy.py", "residual_policy.py",
            "residual_purchase.py", "residual_benchmark.py", "residual_sources.py", "residual_blocks.py")
    meta = dict(toolchain=(bench.ROOT / "lean-toolchain").read_text().strip(),
                mathlib=next(p["rev"] for p in packages if p["name"] == "mathlib"),
                dev={f.name: bench.sha(f) for f in (out / "dev").iterdir()},
                sha256={f: bench.sha(bench.ROOT / "examples" / f) for f in code},
                policy=bench.sha(out / "policy.json"), fit=bench.sha(out / "fit.json"))
    persist(out / "lock.json", meta, create)
    print("Frozen policy", meta["policy"], model["primary"], flush=True)
    return files, model


def measure(out, phase, jobs):
    if phase == "dev":
        out.mkdir(parents=True, exist_ok=False)
        bench.run(out / "dev", "dev", workers=jobs)
        lock(out, create=True)
    else:
        _, model = lock(out)
        bench.run(out / phase, phase, model["trees"], workers=jobs)


def verify(out, create=False):
    files, model = lock(out)
    for phase in ("test", "challenge"):
        files.extend(bench.load(out / phase, phase, model["trees"]))
    bench.require(len({f["family"] for f in files}) == len(files), "Repeated file")
    result = report.study(files)
    for split in ("val", "test"):
        for price, row in result["purchase"][split]["transfer"].items():
            bench.require([row["policy"], row["comparator"]] == model["offers"][price],
                          f"Unfrozen purchase on {split} at {price}")
    result["measurements"] = {str(f.relative_to(out)): bench.sha(f)
                              for phase in ("test", "challenge") for f in (out / phase).iterdir()}
    persist(out / "results.json", result, create)
    for key, s in result["splits"].items():
        if not key.endswith(".all"):
            continue
        rows = s["arms"]
        print(key, s["goals"], "goals,", len(s["rescues"]), "rescues")
        for arm in bench.LEARNED:
            if arm in rows:
                b = rows[arm]
                print(" ", arm, len(b["stopped"]), "stops,", len(b["lost"]), "lost,",
                      b["saved"], "raw saved")
    return files, model


def signatures(files):
    for row in report.flatten(files):
        yield (row["id"], row["features"],
               {a: (b["ok"], b["used"], b["depth"], b.get("go"), b.get("fine"))
                for a, b in row["bills"].items()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "dev", "test", "challenge",
                                          "run", "report", "verify", "compare"))
    parser.add_argument("out", nargs="?", type=Path)
    parser.add_argument("repeat", nargs="?", type=Path)
    parser.add_argument("--jobs", type=int, default=1, help="Concurrent single-threaded Lean processes")
    args = parser.parse_args()
    if args.jobs < 1 or (args.action == "build") != (args.out is None) or (
            (args.action == "compare") != (args.repeat is not None)):
        parser.error("Check the action, paths and positive worker count")
    if args.action == "build":
        build()
    elif args.action in ("dev", "test", "challenge"):
        measure(args.out, args.action, args.jobs)
    elif args.action == "compare":
        a, first = verify(args.out)
        b, second = verify(args.repeat)
        bench.require(first == second, "Policies differ")
        bench.require(list(signatures(a)) == list(signatures(b)), "Decision or kernel receipt drift")
        print("Same policies, residual features, choices, proof outcomes and helper dependencies")
    else:
        if args.action == "run":
            for phase in ("dev", "test", "challenge"):
                measure(args.out, phase, args.jobs)
        verify(args.out, create=args.action != "verify")


if __name__ == "__main__":
    main()
