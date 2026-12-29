"""A2. Measure a checked proof by a deadline on pinned, held-out Lean declarations.

From the repository root, after building the Mathlib modules in SOURCES, run
    LEAN_NUM_THREADS=1 python3 examples/proof_benchmark.py dev --out <directory>
Use test only after freezing decisions on dev. The manifest command just lists
the selected statements, with no tactic runs. No changes to Mathlib are needed.

Wall time is warm-process time with an existing declaration prefix. Each attempt
pays for fixed action dispatch, parsing, elaboration, tactic search, checking and
receipt. Source replay, startup, logs, controls, and post-run type comparisons
are measurement setup. There is no feature extractor or fitted selector here.

One run yields one cost and outcome. At deadline h count an acceptance iff
status == "accepted" and heartbeats <= 1000*h (or wall_ns <= h in nanoseconds).
A cap is censored. A fixed cascade is one action using the same shared meter.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
MATHLIB = ROOT / ".lake/packages/mathlib/Mathlib"
RUNNER = "examples/ProofBenchmark.lean"
METHODS = ("rfl", "simp", "grind", "rfl_grind", "rfl_simp_grind")
REPEATS = 3
SOURCES = (
    ("dev", "Data/List/Basic", 82,
     "bff917b41f8fcaa0e6af0cb8d4efb37c0ef896f86fa0ed851e4c86763acc4847"),
    ("dev", "Data/Int/Basic", 10,
     "4e65292fdac174dcc837206e84138f685c91a424830d39eafda4161bf23f105a"),
    ("dev", "Data/Prod/Basic", 28,
     "4067d771a0b0140cf46092e7dde1eadfebcaefbc3124bd0d1af9a1b98684aedd"),
    ("dev", "Data/Bool/Basic", 59,
     "ef5d16088cda817c0fbfa74e2d6b0ef58156f55854f87964c488724641146b5e"),
    ("test", "Data/Set/Basic", 219,
     "5d61e1e40f1209ddcf671fe83893caf994ffc313e0085f1d3de47538964fb78d"),
    ("test", "Data/Fin/Basic", 43,
     "b40146e2eaee91452d02bf9a18d31a2f03a181e6687c636afedf18aa4469ba78"),
    ("test", "Algebra/Group/Basic", 181,
     "48a12b3df43fb8b5ea5b75677ae93a5f16f9ad9c74dba0befc2ef45b85b1eabe"),
    ("test", "Topology/Basic", 20,
     "7ed5bc70e1b1afb811bb65e61f8820b334408d9a92c656efd74dcb79f9169f99"),
    ("test", "Logic/Relation", 84,
     "9140c7551ee07b55f8bb994062bedf1776e44a158f2827670d73df538b5ff0be"),
    ("test", "Data/Option/Basic", 25,
     "2d4e44baab648bd7c9f61fd2c431180c9ff3219e9966b305e24a052405239da3"),
)

# The same eligibility rule as proof_probe.py. Keep the entire statement
# substring in one piece, including type annotations that themselves use ':'.
HEADER = re.compile(r"^(?:@\[.*?\] )?(?:theorem|lemma) (\S+)((?: [({\[].*[)}\]])? : .+?) :=")


def sample(family, number, count, digest):
    data = (MATHLIB / f"{family}.lean").read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Source has changed: {family}")
    lines = data.decode().splitlines()
    eligible = []
    for i, line in enumerate(lines):
        match = HEADER.match(line)
        if not match or line.count(" :=") != 1:
            continue
        start = i
        while start and lines[start - 1].startswith("@[") and lines[start - 1].endswith("]"):
            start -= 1
        if start and lines[start - 1].endswith(("-/", " in")):
            continue
        target, header = match.groups()
        if (family, i + 1) == ("Data/Fin/Basic", 405):
            # The first ':=' belongs to a local 'have' in the statement.
            header += line[line.index(" :="):] + "\n" + lines[i + 1].rsplit(" :=", 1)[0]
        if (family, i + 1) == ("Algebra/Group/Basic", 64):
            # The command starts at a doc comment before a multiline attribute.
            start = 59 - 1
        eligible.append(dict(line=i + 1, start=start + 1, target=target, header=header))
    if len(eligible) != count:
        raise ValueError(f"Eligibility drift in {family}: expected {count}, found {len(eligible)}")
    # Source order, both endpoints, no dependence on proof or action outcome.
    # Rotating offsets balance each tactic position within every family.
    return [dict(eligible[j * (count - 1) // 9], offset=(number + j) % len(METHODS))
            for j in range(10)]


def validate(goals, rows):
    """Fail closed on missing measurements, ambiguous errors or control failures."""
    index = {(r["line"], r["method"], r["repeat"]): r for r in rows}
    offsets = {g["line"]: g["offset"] for g in goals}
    offsets.update(dict.fromkeys(range(4), goals[0]["offset"]))
    expected = {(line, method, rep) for line in offsets
                for method in METHODS for rep in range(REPEATS)}
    if len(index) != len(rows) or set(index) != expected:
        raise ValueError(f"Duplicate or missing observation: {set(index) ^ expected}")
    for (line, method, rep), row in index.items():
        pos = (METHODS.index(method) - offsets[line] - rep) % len(METHODS)
        if (row["position"] != pos or row["wall_ns"] <= 0 or row["heartbeats"] <= 0
                or row["cap"] != (1 if line == 2 else 200000)
                or row["status"] not in {"accepted", "failure", "capped"}):
            raise ValueError(f"Invalid or infrastructure result: {row}")
        if row["status"] != index[line, method, 0]["status"]:
            raise ValueError(f"Outcome changed across repeated trials: {row}")
        if line < 4:
            expected_status = ("accepted", "failure", "capped",
                               "accepted" if "grind" in method else "failure")[line]
            if row["status"] != expected_status:
                raise ValueError(f"Control failed: {row}")
    for rep in range(REPEATS):
        if index[3, "rfl_grind", rep]["heartbeats"] <= index[3, "grind", rep]["heartbeats"]:
            raise ValueError("Failure and backtracking cost missing")


def measure(split, family, digest, goals, work):
    manifest = work / "goals.json"
    manifest.write_text(json.dumps(goals), encoding="utf-8")
    source = MATHLIB / f"{family}.lean"
    module = "Mathlib." + family.replace("/", ".")
    process = subprocess.run(
        ["lake", "env", "lean", "-j1", "--run", RUNNER, source, module, manifest, str(REPEATS)],
        cwd=ROOT, env={**os.environ, "LEAN_NUM_THREADS": "1"},
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=240)
    if process.returncode:
        raise RuntimeError(f"Instrumentation failed in {family}:\n{process.stdout[-3000:]}")
    rows = [dict(json.loads(line[3:]), family=family, split=split, source_sha256=digest)
            for line in process.stdout.splitlines() if line.startswith("A2 ")]
    validate(goals, rows)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("split", choices=["manifest", "dev", "test"])
    parser.add_argument("--out", type=Path, help="directory for validated JSONL measurements")
    args = parser.parse_args()
    if args.split != "manifest" and args.out is None:
        parser.error("Specify --out DIRECTORY")
    observations = []
    with TemporaryDirectory() as work:
        for i, (split, family, count, digest) in enumerate(SOURCES):
            if args.split not in {"manifest", split}:
                continue
            goals = sample(family, i, count, digest)
            if args.split == "manifest":
                print(json.dumps(dict(split=split, family=family, source_sha256=digest, goals=goals),
                                 ensure_ascii=False))
                continue
            rows = measure(split, family, digest, goals, Path(work))
            print(f"{family}: {Counter(r['status'] for r in rows if r['line'] >= 4)}", flush=True)
            observations.extend(rows)
    if args.split == "manifest":
        return
    args.out.mkdir(exist_ok=True, parents=True)
    for suffix in ("", "_controls"):
        path = args.out / f"a2_{args.split}{suffix}.jsonl"
        with path.open("w", encoding="utf-8") as out:
            for row in observations:
                if (row["line"] < 4) == bool(suffix):
                    print(json.dumps(row, ensure_ascii=False, sort_keys=True), file=out)
        print(path)


if __name__ == "__main__":
    main()
