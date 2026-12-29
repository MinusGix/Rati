"""C1. Buy a checked rewrite before a block of unseen Lean goals.

    LEAN_NUM_THREADS=1 lake build Mathlib.Tactic.Ring examples.ProofBenchCore
    python3 examples/reuse_benchmark.py manifest
    LEAN_NUM_THREADS=1 python3 examples/reuse_benchmark.py run --out <directory>

Each block starts afresh. Charge the matching setup row once per block.
Lazy setup is charged in the goal that triggered it. The slot is consulted
only for rewrites. Every fallback uses the direct arm's original environment.
A skipped stage costs nothing. Heartbeats are raw Lean
allocations (1,000 per configured heartbeat). Wall time is in nanoseconds.
The four constructed blocks exercise demand and rewrite sensitivity. These
are exact instantiations and perturbations, not a sample of natural proofs.
"""
import argparse
from hashlib import sha256
import json
from math import comb
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
RUNNER = ROOT / "examples/ReuseBenchmark.lean"
ARMS = ("direct", "four", "five", "lazy")
REPEATS = 3
STAGES = ("detect", "buy", "lookup", "rewrite", "fallback")
CAP = 200_000


def expansion(d, u, v):
    def power(t, k):
        return f"({t}) ^ {k}" if k > 1 else f"({t})" if k else ""

    terms = []
    for i in range(d + 1):
        factors = (str(comb(d, i)) if 0 < i < d else "", power(u, d - i), power(v, i))
        terms.append(" * ".join(t for t in factors if t))
    return f"(({u}) + ({v})) ^ {d}", terms


def offers():
    result = []
    for d in (4, 5):
        lhs, terms = expansion(d, "x", "y")
        result.append(dict(degree=d, query=f" (x y : ℤ) : {lhs} = {' + '.join(terms)}"))
    return result


def blocks():
    # For the dense blocks two right sides have reversed summand order.
    # They are true and hit the gate, but a single rewrite won't close them.
    schedule = {
        "dense4": [4] * 8,
        "dense5": [5] * 8,
        "sparse": [2, 3, 5, 2, 3, 2, 4, 3],
        "unused": [3, 2, 2, 3, 2, 3, 3, 2],
    }
    contexts = ("{}", "f ({})", "z + ({})", "f (z * ({}))",
                "({}) - z", "f (f ({}))", "({}) * (z+1)", "z - f ({})")
    result = []
    for offset, (name, degrees) in enumerate(schedule.items()):
        goals = []
        for i, (degree, context) in enumerate(zip(degrees, contexts, strict=True)):
            k = 101 + 8 * offset + i
            u, v = (f"x + {k}", "y * z") if i % 2 else (f"{k} * x", "y + z")
            lhs, terms = expansion(degree, u, v)
            reversed_rhs = name.startswith("dense") and i in (3, 7)
            if reversed_rhs:
                terms.reverse()
            binders = " (x y z : ℤ)" + (" (f : ℤ → ℤ)" if "f" in context else "")
            query = binders + " : " + context.format(lhs) + " = " + context.format(" + ".join(terms))
            goals.append(dict(degree=degree, query=query, reversed_rhs=reversed_rhs))
        result.append(dict(name=name, goals=goals))
    return result


def meter(row, status):
    if row["status"] != status:
        raise ValueError(f"Expected {status}, got {row}")
    for unit in ("heartbeats", "wall_ns"):
        cost = row[unit]
        if type(cost) is not int or cost < 0 or (cost == 0) != (status in ("empty", "skipped")):
            raise ValueError(f"Invalid {unit} for {status}: {cost}")


def validate(rows):
    """Recompute every expected action from syntax and the earlier slot state.
    Require positive receipts, negative rewrite controls, and exact charge sums.
    """
    pending = iter(rows)

    def take(phase, rep, pos, i=0):
        row = next(pending, None)
        arm = ARMS[(rep + pos + i) % len(ARMS)]
        if not row or (row["phase"], row["arm"], row["repeat"], row["position"]) != (
                phase, arm, rep, pos):
            raise ValueError(f"Missing or unordered {phase}/{rep}/{arm}")
        return row, arm

    initial = dict(direct=0, four=4, five=5, lazy=0)
    for rep in range(REPEATS):
        for pos in range(len(ARMS)):
            row, arm = take("setup", rep, pos)
            if row["slot"] != initial[arm]:
                raise ValueError("Wrong initial slot")
            meter(row, "accepted" if row["slot"] else "empty")
    for rep in range(REPEATS):
        for block in blocks():
            slots = initial.copy()
            for i, goal in enumerate(block["goals"]):
                for pos in range(len(ARMS)):
                    row, arm = take("goal", rep, pos, i)
                    if (row["block"], row["index"]) != (block["name"], i) or any(
                            row[k] != v for k, v in goal.items()):
                        raise ValueError("Target mismatch")
                    direct = arm == "direct"
                    signal = goal["degree"] if not direct and goal["degree"] in (4, 5) else 0
                    buy = arm == "lazy" and not slots[arm] and signal != 0
                    if buy:
                        slots[arm] = signal
                    if (row["signal"], row["slot"]) != (signal, slots[arm]):
                        raise ValueError("Wrong signal or slot")
                    hit = signal != 0 and slots[arm] == signal
                    expected = hit and not goal["reversed_rhs"]
                    if row["used"] is not expected:
                        raise ValueError(f"Unexpected proof path: {row}")
                    meter(row, "accepted")
                    meter(row["detect"], "skipped" if direct else "checked")
                    meter(row["buy"], "accepted" if buy else "skipped")
                    meter(row["lookup"], "skipped" if direct else "hit" if hit else "miss")
                    meter(row["rewrite"], "accepted" if expected else "failure" if hit else "skipped")
                    meter(row["fallback"], "skipped" if expected else "accepted")
                    for unit in ("heartbeats", "wall_ns"):
                        if sum(row[stage][unit] for stage in STAGES) != row[unit]:
                            raise ValueError(f"Charge mismatch in {unit}")
    if next(pending, None) is not None:
        raise ValueError("Extra rows")


def run(out):
    out.mkdir(parents=True, exist_ok=True)
    workload = blocks()
    queries = [dict(name=b["name"], queries=[g["query"] for g in b["goals"]]) for b in workload]
    files = ("examples/reuse_benchmark.py", "examples/ReuseBenchmark.lean",
             "examples/ProofBenchCore.lean", "lean-toolchain", "lake-manifest.json")
    digests = {path: sha256((ROOT / path).read_bytes()).hexdigest() for path in files}
    manifest = dict(arms=ARMS, cap=CAP, repeats=REPEATS, blocks=workload, sha256=digests,
                    fallback="shared base", tactics=["rw [ratiC1Cached]", "ring_nf"])
    for filename, obj in (("offers", offers()), ("queries", queries), ("manifest", manifest)):
        (out / f"{filename}.json").write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n",
                                             encoding="utf-8")
    process = subprocess.run(
        ["lake", "env", "lean", "-j1", "--run", RUNNER, out / "offers.json",
         out / "queries.json", str(REPEATS)], cwd=ROOT, env={**os.environ, "LEAN_NUM_THREADS": "1"},
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    if process.returncode:
        raise RuntimeError(f"Lean instrumentation failed:\n{process.stdout[-1600:]}")
    labels = {(b["name"], i): g for b in workload for i, g in enumerate(b["goals"])}
    rows = []
    for line in process.stdout.splitlines():
        if not line.startswith("C1 "):
            raise ValueError(f"Unexpected Lean output: {line}")
        row = json.loads(line[3:])
        if row["phase"] == "goal":
            goal = labels[row["block"], row["index"]]
            row.update(degree=goal["degree"], reversed_rhs=goal["reversed_rhs"])
        rows.append(row)
    validate(rows)
    path = out / "c1.jsonl"
    with path.open("w", encoding="utf-8") as output:
        for row in rows:
            print(json.dumps(row, sort_keys=True, ensure_ascii=False), file=output)
    print(f"Validated {len(rows)} rows in {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("manifest", "run", "verify"))
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.mode == "manifest":
        print(json.dumps(dict(offers=offers(), blocks=blocks()), ensure_ascii=False, indent=2))
    elif args.out is None:
        parser.error("Specify --out DIRECTORY")
    elif args.mode == "run":
        run(args.out.resolve())
    else:
        with (args.out / "c1.jsonl").open(encoding="utf-8") as source:
            validate([json.loads(line) for line in source])
        print("Validation passed")


if __name__ == "__main__":
    main()
