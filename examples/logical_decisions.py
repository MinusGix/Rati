"""Collect or independently recheck A3 and C1. See docs/LOGICAL_DECISIONS.md.

    python3 -B examples/logical_decisions.py build
    python3 -B examples/logical_decisions.py run NEW_DIRECTORY
    python3 -B examples/logical_decisions.py verify DIRECTORY
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys

if __package__:
    from . import reuse_analysis as reuse, reuse_transfer as transfer, source_reuse as source
    from . import stop_analysis as stop, stop_benchmark as bench, stop_challenge as stress
else:
    import reuse_analysis as reuse
    import reuse_transfer as transfer
    import source_reuse as source
    import stop_analysis as stop
    import stop_benchmark as bench
    import stop_challenge as stress


def build():
    modules = [family for _, family, _, _ in bench.SOURCES] + [s[0] for s in stress.SOURCES]
    modules.extend(b[0] for b in transfer.BLOCKS)
    subprocess.run(["lake", "build", "examples.LogicalLearningAudit", "examples.ProofBenchmark",
                    "examples.StopBenchmark", "examples.ReuseBenchmark", "examples.SourceReuse",
                    "examples.DecisionReceipts", "Mathlib.Tactic.Ring", "Mathlib.Data.List.Rotate",
                    *["Mathlib." + f.replace("/", ".") for f in modules]],
                   cwd=bench.ROOT, check=True)


def collect(root):
    """Fit before opening the evaluation split. Refuse to overwrite any experiment."""
    root.mkdir(parents=True, exist_ok=False)

    def invoke(name, *args, stdout=None):
        subprocess.run([sys.executable, "-B", f"examples/{name}.py", *args], check=True,
                       cwd=bench.ROOT, stdout=stdout)

    data = root / "a3"
    data.mkdir()
    with (data / "manifest.jsonl").open("w") as manifest:
        invoke("stop_benchmark", "manifest", stdout=manifest)
    for split in ("train", "val"):
        invoke("stop_benchmark", split, "--out", data)
    invoke("stop_policy", data, "--out", data / "frozen")
    policy = data / "frozen/policy.json"
    if stop.fit.digest(policy) != stress.POLICY:
        raise ValueError("Refit differs from the locked rule. Inspect before testing.")
    for flags in ([], ["--single"]):
        invoke("stop_benchmark", "test", *flags, "--policy", policy, "--out", data / "test1")
    invoke("stop_challenge", "run", "--out", root / "challenge")
    invoke("reuse_benchmark", "run", "--out", root / "c1")
    invoke("source_reuse", "run", "--out", root / "source")
    invoke("source_reuse", "run", "--combined", "--out", root / "combined")
    invoke("reuse_transfer", "run", "--out", root / "transfer")


def rows(path):
    return [json.loads(s) for s in path.read_text().splitlines()]


def same(value, expected, context):
    if value != expected:
        raise ValueError(f"Inconsistent {context}")


def challenge(path, policy):
    entries = list(stress.manifest())
    same(json.loads((path / "manifest.json").read_text()), entries, "challenge manifest")
    logs = rows(path / "trials.jsonl")
    by_file = {e["family"]: [] for e in entries}
    for r in logs:
        by_file[r["family"]].append(r)
    result = {}
    for e in entries:
        family = e["family"]
        data = by_file[family]
        for r in data:
            for k in ("split", "source_sha256", "policy_sha256"):
                same(r[k], e[k], k)
        bench.validate_single(e["goals"], data, policy)
        targets = [r for r in data if r["line"] >= len(bench.CONTROLS)]
        result[family] = stress.summarize(e["goals"], targets)
    same(json.loads((path / "metrics.json").read_text()), result, "challenge metrics")
    return result


def natural(path, combined):
    same(json.loads((path / "source_plan.json").read_text()), source.manifest(combined),
         "source plan")
    data = rows(path / "source.jsonl")
    result = source.combined_summary(data) if combined else source.summary(data)
    same(json.loads((path / "summary.json").read_text()), result, "natural reuse")
    if not combined:
        result["estimates"] = source.options(data)
    return result


def check(root):
    data = root / "a3"
    same(rows(data / "manifest.jsonl"), json.loads(json.dumps(list(bench.manifest()))),
         "A3 manifest")
    a3 = stop.analyze(data, data / "test1")
    same(a3["policy_sha256"], stress.POLICY, "policy on stress sample")
    same(stop.fit.digest(bench.ROOT / "examples/stop_policy.json"), stress.POLICY,
         "checked-in policy")
    extra = challenge(root / "challenge", json.loads((data / "frozen/policy.json").read_bytes()))
    manifest = json.loads((root / "c1/manifest.json").read_text())
    files = ("examples/reuse_benchmark.py", "examples/ReuseBenchmark.lean",
             "examples/ProofBenchCore.lean", "lean-toolchain", "lake-manifest.json")
    same(manifest["sha256"], {f: stop.fit.digest(bench.ROOT / f) for f in files},
         "binomial replay version")
    same(manifest["blocks"], reuse.bench.blocks(), "binomial workload")
    same(json.loads((root / "c1/offers.json").read_text()), reuse.bench.offers(), "offers")
    c1 = root / "c1/c1.jsonl"
    bills = rows(c1)
    synthetic = [reuse.analyze(bills, k) for k in ("heartbeats", "wall_ns")]
    raw = subprocess.check_output(
        ["lake", "env", "lean", "-j1", "--run", "examples/DecisionReceipts.lean",
         data / "test1/single_test.jsonl", root / "challenge/trials.jsonl", c1],
        text=True, cwd=bench.ROOT)
    test, targeted, both, *paths = map(json.loads, raw.splitlines())
    total = a3["total"]
    same(test["lost"], total["arms"]["single"]["lost"], "accepted test identities")
    same(test["actual_saved"], total["single_saved_hb"], "test saving")
    same(test["identity"]["saved"], total["arms"]["fused"]["raw_hb"]
         - total["arms"]["oracle"]["raw_hb"], "full-information optimum")
    losses = sorted(f"{f}:{line}" for f, e in extra.items() for line in e["lost"])
    same(targeted["lost"], losses, "challenge losses")
    same(both["lost"], sorted(losses + test["lost"]), "combined losses")
    same(len(paths), 12, "number of reuse paths")
    same({(p["block"], p["arm"]): p["prefix"] for p in paths},
         {(b, a): r["prefix"] for b, table in synthetic[0]["blocks"].items()
          for a, r in table.items() if a != "direct"}, "prefix bills")
    return dict(a3=a3, challenge=extra, records=[test, targeted, both], reuse=synthetic,
                source=natural(root / "source", False), combined=natural(root / "combined", True),
                transfer=transfer.replay(root / "transfer"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("build", "run", "verify"))
    parser.add_argument("directory", type=Path, nargs="?")
    args = parser.parse_args()
    if args.mode == "build":
        return build()
    if args.directory is None:
        parser.error("Specify an experiment directory")
    root = args.directory.resolve()
    if args.mode == "run":
        collect(root)
    result = check(root)
    path = root / "report.json"
    if args.mode == "run":
        path.write_text(json.dumps(result, indent=2) + "\n")
    else:
        same(json.loads(path.read_text()), result, "stored report")
    for row in result["records"]:
        print(f'{row["sample"]}: {row["full"]}/{row["goals"]} full, '
              f'{len(row["lost"])} lost, {row["actual_saved"]/1000:.2f} work saved')
    print("Validated stopping and reuse", path)


if __name__ == "__main__":
    main()
