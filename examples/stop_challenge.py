"""A3 stress check, conditioned on the frozen rule disallowing grind.

    LEAN_NUM_THREADS=1 lake build examples.ProofBenchCore examples.StopTree
    python3 examples/stop_challenge.py manifest
    python3 examples/stop_challenge.py run --out DIRECTORY

This is a deliberately selected stratum. It cannot estimate population risk.
The single-command policy arm pays for the gate even on cheap successes.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory

if __package__:
    from . import stop_benchmark as bench
else:
    import stop_benchmark as bench

POLICY = "d2d264ed2d187f4b53743e43aa4c4aeeee2cc0d0701406e9370d2b9b31249426"
SOURCES = (
    ("Data/Set/Insert", 29,
     "3033798e15252620ed967f9bd4af3f0437e6465bce3932fd46478fdd9fe94072"),
    ("Data/Set/Image", 40,
     "8d3b10fa4b497adf586a1c13a29f17657839fb59e78797eb77f9444a94d86a7f"),
    ("Data/Set/Operations", 9,
     "8986ebf6702e65dd691cda58f22d6fac4d3381c67869a447e657dbd58aafb2ca"),
    ("Order/Interval/Set/UnorderedInterval", 28,
     "f355dc22ae29fd4d32d34d640f6b34fda2624a309dd18b11c99ab745a9ad189d"),
    ("Order/OrderDual", 6,
     "0c2ac01fc5381a04bad97297cb8d55bb9cd6ad6c6f7b429c15bdd6bc06c1377c"),
    ("Order/Basic", 3,
     "4b9e851f92a9d2cd56b61cfdd39aa88652c0c8f1a13e384c970689f0815e501e"),
)


def manifest():
    for number, (family, count, digest) in enumerate(SOURCES):
        data = (bench.a2.MATHLIB / f"{family}.lean").read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Source changed: {family}")
        lines = data.decode().splitlines()
        eligible = []
        for i, line in enumerate(lines):
            match = bench.a2.HEADER.match(line)
            if not match:
                continue
            target, header = match.groups()
            if (any(x in header for x in (" :=", ": have", ": let", "--", "/-"))
                    or any(x in target for x in ("«", ".{", "»"))
                    or bench.features_of(header, 0)["binders"] < 2):
                continue
            start = i
            while (start and lines[start - 1].startswith("@[") and lines[start - 1].endswith("]")
                   and not bench.a2.HEADER.match(lines[start - 1])):
                start -= 1
            if start and lines[start - 1].endswith(("-/", " in", "-/]")):
                continue
            eligible.append(dict(line=i + 1, start=start + 1, target=target, header=header))
        if len(eligible) != count:
            raise ValueError(f"Eligibility drift: {family}")
        k = min(9, count)
        goals = [dict(eligible[j * (count - 1) // (k - 1)], offset=(number + j) % 3)
                 for j in range(k)]
        yield dict(split="challenge", family=family, source_sha256=digest,
                   policy_sha256=POLICY, goals=goals)


def summarize(goals, rows):
    index = {(g["line"], m): [q for q in rows if q["method"] == m and q["line"] == g["line"]]
             for g in goals for m in bench.SINGLE}
    accepted = {m: [g["line"] for g in goals if index[g["line"], m][0]["status"] == "accepted"]
                for m in bench.SINGLE}
    costs = {unit: {m: sum(median(q[unit] for q in index[g["line"], m]) for g in goals)
                    for m in bench.SINGLE} for unit in ("heartbeats", "wall_ns")}
    if accepted["prefix"] != accepted["single"] or any(
            q["allowed"] for q in rows if q["method"] == "single"):
        raise ValueError("The challenge must contain only disallowed continuations")
    return dict(count=len(goals), accepted=accepted, costs=costs,
                lost=sorted(set(accepted["fused"]) - set(accepted["single"])),
                gained=sorted(set(accepted["single"]) - set(accepted["fused"])))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("manifest", "run"))
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    encoded = Path(__file__).with_name("stop_policy.json").read_bytes()
    if sha256(encoded).hexdigest() != POLICY:
        raise ValueError("Expected the frozen A3 tree")
    tree = json.loads(encoded)
    bench.validate_tree(tree)
    entries = list(manifest())
    frozen = json.dumps(entries, ensure_ascii=False, indent=2)
    if args.mode == "manifest":
        print(frozen)
        return
    if not args.out:
        parser.error("Specify --out DIRECTORY")
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "manifest.json").write_text(frozen + "\n", encoding="utf-8")
    metrics = {}
    with TemporaryDirectory() as work, (args.out / "trials.jsonl").open("w", encoding="utf-8") as log:
        for entry in entries:
            rows = bench.measure(entry, tree, POLICY, Path(work), single=True)
            for row in rows:
                print(json.dumps(row, sort_keys=True), file=log)
            log.flush()
            targets = [r for r in rows if r["line"] >= len(bench.CONTROLS)]
            metrics[entry["family"]] = summarize(entry["goals"], targets)
            print(entry["family"], metrics[entry["family"]], flush=True)
    (args.out / "metrics.json").write_text(json.dumps(metrics, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
