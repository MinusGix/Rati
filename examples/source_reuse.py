"""Replay one natural block of Mathlib from before List.rotate_eq_rotate'.

    LEAN_NUM_THREADS=1 lake build examples.SourceReuseCore Mathlib.Data.List.Rotate
    python3 examples/source_reuse.py manifest
    LEAN_NUM_THREADS=1 python3 examples/source_reuse.py run --out DIR
    python3 examples/source_reuse.py verify --out DIR
    python3 examples/source_reuse.py options --out DIR
    python3 examples/source_reuse.py run --combined --out OTHER_DIR
    python3 examples/source_reuse.py verify --combined --out OTHER_DIR

Charge one supplied proof once per purchase arm. This measures elaboration and
checking. Discovery is excluded. Charge every lookup, attempted proof, failed attempt
and fallback. Warm-process measurements omit validation, logs and replay of the
unmodified Mathlib commands. All heartbeat costs use raw allocation counts.
The options command estimates two unmeasured cascades from the original bills.
The exploratory --combined runs each route as one command on the same block.
They charge setup to all routes mentioning the helper, even when unfolding
comes first. Branches inside one command share the declaration's one cap.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess

ROOT = Path(__file__).resolve().parents[1]
RUNNER = ROOT / "examples/SourceReuse.lean"
SOURCE = ROOT / ".lake/packages/mathlib/Mathlib/Data/List/Rotate.lean"
DIGEST = "c42fda57f173e5e6396b373d0c3cf9b39c077f23d18c84fb1473ac49e08e08c2"
LINES = (102, 109, 114, 120, 124, 128, 132, 139, 146, 150, 154, 157, 168)
ARMS = ("direct", "unfold", "purchase")
REPEATS = 3
CAP = 200_000
ROUTES = ("direct", "unfold_direct", "purchase_direct", "purchase_then_unfold",
          "unfold_then_purchase", "purchase_then_unfold_only")


def signature(header, *, infer=False):
    """Convert the fixed declaration signature to a kernel-checkable predicate."""
    depth = 0
    for i, c in enumerate(header):
        if c == ":" and depth == 0:
            proposition = header[i + 1:].strip()
            # When a binder is untyped, infer it from the statement body.
            if infer:
                return header[:i] + f":= ({proposition} : Prop)"
            return header[:i] + ": Prop := " + proposition
        depth += (c in "({[") - (c in ")}]")
    raise ValueError("Missing type")


def manifest(combined=False):
    data = SOURCE.read_bytes()
    if sha256(data).hexdigest() != DIGEST:
        raise ValueError("Review the changed Mathlib source before replay")
    lines = data.decode().splitlines()
    # The helper and exactly the next twelve declarations. Three headers
    # continue onto a second line. mem_rotate has equation-style proofs.
    goals = []
    for pos, line in enumerate(LINES):
        start = line - 1 if lines[line - 2] == "@[simp]" else line
        end = line + (line in (109, 128, 132))
        source = "\n".join(lines[line - 1:end]).split(" :=", 1)[0]
        match = re.fullmatch(r"(?:@\[simp\] )?theorem ([\w']+)( .*)", source, re.DOTALL)
        if not match:
            raise ValueError(f"Unexpected declaration at {line}")
        name, header = match.groups()
        goals.append(dict(line=line, start=start, target=name, header=header, offset=pos))
    proof = "\n".join(lines[101:107]).split(" :=", 1)[1]
    plan = dict(source="Mathlib.Data.List.Rotate", sha256=DIGEST, goals=goals,
                suppliedProof=proof, predicates=[signature(g["header"]) for g in goals],
                cap=CAP, repeats=REPEATS)
    if combined:
        plan.update(routes=list(ROUTES), repeats=len(ROUTES))
    return plan


def check_bill(bill, skip):
    if skip != (bill["status"] == "skipped") or bill["status"] not in {
            "accepted", "failure", "capped", "skipped"}:
        raise ValueError(f"Invalid stage: {bill}")
    if type(bill["used"]) is not bool or (bill["used"] and bill["status"] != "accepted"):
        raise ValueError("Missing dependency receipt")
    for unit in ("heartbeats", "wall_ns"):
        x = bill[unit]
        if type(x) is not int or x < 0 or skip != (x == 0):
            raise ValueError(f"Invalid charge: {bill}")


def check_setup(pending, repeats, first=LINES[0]):
    for rep in range(repeats):
        row = next(pending, {})
        if row.get("phase") != "setup" or row["repeat"] != rep or row["line"] != first:
            raise ValueError("Expected setup before all target trials")
        check_bill(row["bill"], False)
        if row["bill"]["status"] != "accepted" or row["bill"]["used"]:
            raise ValueError("Invalid helper")


def validate(rows):
    pending = iter(rows)
    check_setup(pending, REPEATS)
    outcomes = {}
    for offset, line in enumerate(LINES[1:], 1):
        for rep in range(REPEATS):
            for pos in range(len(ARMS)):
                arm = ARMS[(offset + rep + pos) % len(ARMS)]
                row = next(pending, {})
                if row.get("phase") != "goal" or (
                        row["line"], row["arm"], row["repeat"], row["position"]) != (
                            line, arm, rep, pos):
                    raise ValueError("Unexpected trial order or missing goal")
                extra, fallback = row["extra"], row["fallback"]
                hit = extra["status"] == "accepted"
                check_bill(extra, arm == "direct")
                check_bill(fallback, hit)
                if row["accepted"] != (hit or fallback["status"] == "accepted"):
                    raise ValueError("Invalid final status")
                if (row["used"] != extra["used"] or fallback["used"]
                        or (arm != "purchase" and row["used"])):
                    raise ValueError("Invalid helper attribution")
                for unit in ("heartbeats", "wall_ns"):
                    if row[unit] != extra[unit] + fallback[unit]:
                        raise ValueError("Wrong total charge")
                outcome = extra["status"], fallback["status"], row["used"]
                if outcome != outcomes.setdefault((line, arm), outcome):
                    raise ValueError(f"Inconsistent repeats at {line}/{arm}")
                if not hit and fallback["status"] != outcomes.setdefault(
                        (line, "base"), fallback["status"]):
                    raise ValueError(f"Different fallback outcome at {line}")
    if next(pending, None) is not None:
        raise ValueError("Extra trials")


def summary(rows):
    validate(rows)
    result = {}
    for arm in ARMS:
        setup = median(r["bill"]["heartbeats"] for r in rows[:REPEATS]) if arm == "purchase" else 0
        groups = [[r for r in rows[REPEATS:] if r["line"] == line and r["arm"] == arm]
                  for line in LINES[1:]]
        work = [median(r["heartbeats"] for r in group) for group in groups]
        result[arm] = dict(setup=setup, heartbeats=setup + sum(work),
                           solved=[g[0]["line"] for g in groups if g[0]["accepted"]],
                           used=[g[0]["line"] for g in groups if g[0]["used"]],
                           failed_work=sum(c for g, c in zip(groups, work) if not g[0]["accepted"]))
    for arm in ARMS[:2]:
        paid, free = set(result["purchase"]["solved"]), set(result[arm]["solved"])
        result[f"purchase_vs_{arm}"] = dict(gained=sorted(paid - free), lost=sorted(free - paid))
    return result


def options(rows):
    """Post-hoc estimates. On a first-stage miss, add the entire second
    trial (including its fallback if needed) instead of the first fallback.
    Pair by repeat before taking medians and always charge setup once.
    This assumes independent restarts, with no extra routing overhead.
    """
    observed = summary(rows)
    paid, direct, unfold = (observed[k]["heartbeats"] for k in ("purchase", "direct", "unfold"))
    setup = observed["purchase"]["setup"]
    result = dict(kind="offline estimates in raw heartbeats", setup=setup,
                  purchase_tie_setup_vs_direct=direct - paid + setup,
                  purchase_tie_setup_vs_unfold=unfold - paid + setup)
    index = {(r["line"], r["repeat"], r["arm"]): r for r in rows[REPEATS:]}
    solved = sorted(set(observed["purchase"]["solved"]) | set(observed["unfold"]["solved"]))
    for first, second in (("purchase", "unfold"), ("unfold", "purchase")):
        total = setup
        for line in LINES[1:]:
            costs = []
            for rep in range(REPEATS):
                attempt = index[line, rep, first]["extra"]
                rest = 0 if attempt["status"] == "accepted" else index[line, rep, second]["heartbeats"]
                costs.append(attempt["heartbeats"] + rest)
            total += median(costs)
        result[f"{first}_then_{second}"] = dict(
            solved=solved, heartbeats=total, delta_vs_purchase=total - paid,
            delta_vs_unfold=total - unfold, delta_vs_direct=total - direct)
    return result


def combined_summary(rows, lines=LINES):
    """Score all measured routes. Compare with the earlier solutions in tests."""
    pending = iter(rows)
    n = len(ROUTES)
    check_setup(pending, n, lines[0])
    costs = {(arm, line): [] for arm in ROUTES for line in lines[1:]}
    solved = {arm: set() for arm in ROUTES}
    used = {arm: set() for arm in ROUTES}
    results, dependencies = {}, {}
    for offset, line in enumerate(lines[1:], 1):
        for rep in range(n):
            for pos in range(n):
                arm = ROUTES[(offset + rep + pos) % n]
                row = next(pending, {})
                if row.get("phase") != "combined" or (
                        row["line"], row["arm"], row["repeat"], row["position"]) != (
                            line, arm, rep, pos):
                    raise ValueError("Missing or out-of-order single-command trial")
                bill = row["bill"]
                check_bill(bill, False)
                if bill["status"] != results.setdefault((line, arm), bill["status"]):
                    raise ValueError(f"Inconsistent solution at {line}/{arm}")
                if (bill["used"] and "purchase" not in arm
                        or bill["used"] != dependencies.setdefault((line, arm), bill["used"])):
                    raise ValueError(f"Inconsistent dependency at {line}/{arm}")
                costs[arm, line].append(bill["heartbeats"])
                if bill["status"] == "accepted":
                    solved[arm].add(line)
                if bill["used"]:
                    used[arm].add(line)
    if next(pending, None) is not None:
        raise ValueError("Extra single-command trials")
    result = {}
    setup = median(r["bill"]["heartbeats"] for r in rows[:n])
    for arm in ROUTES:
        fee = setup if "purchase" in arm else 0
        work = {line: median(costs[arm, line]) for line in lines[1:]}
        result[arm] = dict(setup=fee, heartbeats=fee + sum(work.values()),
                           solved=sorted(solved[arm]), used=sorted(used[arm]),
                           failed_work=sum(c for i, c in work.items() if i not in solved[arm]))
    return result


def run(out, plan, source=SOURCE):
    out.mkdir(parents=True, exist_ok=True)
    config = out / "source_plan.json"
    if config.exists() and json.loads(config.read_text(encoding="utf-8")) != plan:
        raise ValueError("Use a separate directory for a different measurement protocol")
    config.write_text(json.dumps(plan, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    flags = ["--combined"] if "routes" in plan else []
    process = subprocess.run(["lake", "env", "lean", "-j1", "--run", RUNNER, source, config, *flags],
                             cwd=ROOT, env={**os.environ, "LEAN_NUM_THREADS": "1"},
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, timeout=180)
    if process.returncode or not all(l.startswith("C1 ") for l in process.stdout.splitlines()):
        raise RuntimeError(f"Source replay failed:\n{process.stdout[-2000:]}")
    rows = [json.loads(l[3:]) for l in process.stdout.splitlines()]
    lines = [g["line"] for g in plan["goals"]]
    report = combined_summary(rows, lines) if flags else summary(rows)
    with (out / "source.jsonl").open("w", encoding="utf-8") as file:
        for row in rows:
            print(json.dumps(row, ensure_ascii=False, sort_keys=True), file=file)
    (out / "summary.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("manifest", "run", "verify", "options"))
    parser.add_argument("--out", type=Path)
    parser.add_argument("--combined", action="store_true", help="Use single-command routes")
    args = parser.parse_args()
    if args.combined and args.mode == "options":
        parser.error("options requires the original separate-command measurements")
    plan = manifest(args.combined)
    if args.mode == "manifest":
        data = plan
    elif not args.out:
        parser.error("Specify --out DIR")
    elif args.mode == "run":
        data = run(args.out.resolve(), plan)
    else:
        if json.loads((args.out / "source_plan.json").read_text(encoding="utf-8")) != plan:
            raise ValueError("Source plan changed")
        with (args.out / "source.jsonl").open(encoding="utf-8") as file:
            rows = [json.loads(l) for l in file]
        data = combined_summary(rows) if args.combined else summary(rows)
        if json.loads((args.out / "summary.json").read_text(encoding="utf-8")) != data:
            raise ValueError("Summary mismatch")
        if args.mode == "options":
            data = options(rows)
    print(json.dumps(data, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
