"""A2. Select one action on development families, then measure routing headroom.

The deadline event is successful completion of the *measured* attempt by
this cost. We do not simulate relaunching Lean with a different timeout.
Costs include failed branches of the fixed cascades.
"""
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
import json
from math import inf
from pathlib import Path
from statistics import median

if __package__:
    from . import proof_benchmark as bench
else:
    import proof_benchmark as bench

METHODS = bench.METHODS
FAMILIES = {split: tuple(f for s, f, _, _ in bench.SOURCES if s == split)
            for split in ("dev", "test")}
# One configured heartbeat is 1,000 raw heartbeats. The exploratory
# lower costs were added after a development pilot, before test scoring.
GRIDS = {"heartbeats": (1000, (10, 25, 50, 100, 250, 1000, 2000, 10000, 50000, 200000)),
         "wall_ns": (1000000, (1, 2, 5, 10, 25, 100))}


@dataclass(frozen=True)
class Cost:
    completion: float  # infinity for an unsuccessful attempt
    work: int          # also includes time spent on failures


def manifest(split):
    """Reference statement lines, order rotation and file digests."""
    return {(family, goal["line"]): (digest, goal["offset"])
            for i, (s, family, count, digest) in enumerate(bench.SOURCES) if s == split
            for goal in bench.sample(family, i, count, digest)}


def load(path, split, *, expected=None):
    """Refuse to silently drop a failed run or a poorly performing family."""
    if expected is None:
        expected = manifest(split)
    attempts = {}
    positions = set()
    for number, raw in enumerate(Path(path).read_text().splitlines(), 1):
        r = json.loads(raw)
        family, line, method = r["family"], r["line"], r["method"]
        key = (family, line, method, r["repeat"])
        run = (family, line, r["repeat"], r["position"])
        if (r["split"] != split or family not in FAMILIES[split] or
                type(line) is not int or line <= 0 or method not in METHODS or
                type(r["repeat"]) is not int or type(r["position"]) is not int or
                r["repeat"] not in range(bench.REPEATS) or r["position"] not in range(len(METHODS)) or
                key in attempts or run in positions or r["cap"] != 200000 or
                r["status"] not in ("accepted", "failure", "capped") or
                any(type(r[k]) is not int or r[k] <= 0 for k in GRIDS)):
            raise ValueError(f"{path} line {number} is invalid, duplicated or an infrastructure error")
        offset = (METHODS.index(method) - r["repeat"] - r["position"]) % len(METHODS)
        if expected.get((family, line)) != (r["source_sha256"], offset):
            raise ValueError(f"{path} line {number} is outside the frozen sampling protocol")
        attempts[key] = r
        positions.add(run)
    goals = sorted({(family, line) for family, line, _, _ in attempts})
    if set(goals) != set(expected) or len(attempts) != len(goals) * len(METHODS) * bench.REPEATS:
        raise ValueError(f"Incomplete {split} data")
    data = {g: {m: [attempts[g + (m, i)] for i in range(bench.REPEATS)]
                for m in METHODS} for g in goals}
    for g, actions in data.items():
        for m, rows in actions.items():
            if len({r["status"] for r in rows}) != 1:
                raise ValueError(f"Unstable outcomes for {g} with {m}")
    return data


def costs(runs, metric):
    """Require two of the three runs to have succeeded by the deadline."""
    def summarize(rows):
        completion = median(r[metric] if r["status"] == "accepted" else inf for r in rows)
        return Cost(completion, median(r[metric] for r in rows))

    return {g: {m: summarize(rows) for m, rows in actions.items()} for g, actions in runs.items()}


def select(goals, budget):
    """Highest coverage, then lowest charged work, then METHODS order."""
    def rank(m):
        solved = sum(actions[m].completion <= budget for actions in goals.values())
        work = sum(min(budget, actions[m].work) for actions in goals.values())
        return -solved, work
    return min(METHODS, key=rank)


def family_interval(differences):
    """Exact paired percentile bootstrap for equal-sized families, in goal counts."""
    # Sampling whole files preserves correlations among sibling declarations.
    hist = Counter({0: 1})
    for _ in differences:
        new = Counter()
        for total, multiplicity in hist.items():
            for value in differences:
                new[total + value] += multiplicity
        hist = new

    def quantile(numerator):
        count = 0
        for value in sorted(hist):
            count += hist[value]
            if count * 40 >= numerator * hist.total():
                return value
        raise ValueError("No families")
    return [quantile(1), quantile(39)]


def ceilings(goals, budget):
    """Three hindsight comparisons. None is deployable on these test outcomes."""
    counts = defaultdict(Counter)
    oracle = 0
    for (family, _), actions in goals.items():
        for m in METHODS:
            counts[family][m] += actions[m].completion <= budget
        oracle += any(a.completion <= budget for a in actions.values())
    fixed = max(sum(c[m] for c in counts.values()) for m in METHODS)
    per_family = sum(max(c.values()) for c in counts.values())
    return fixed, per_family, oracle


def frontier(goals):
    """Exact maximum gap at any integral deadline for this cost statistic.

    Coverage changes only at a successful completion. Include zero even if
    the entire sample is unsolved. Hindsight across deadlines is exploratory.
    """
    times = {a.completion for row in goals.values() for a in row.values() if a.completion < inf}
    return [(t, *ceilings(goals, t)) for t in sorted(times | {0})]


def score(goals, budget, fixed):
    """Separate recoverable coverage from savings at *the same* coverage."""
    family = defaultdict(lambda: [0, 0])
    coverage = {m: 0 for m in METHODS}
    singles = fixed_work = fastest_work = 0
    hard_fixed = hard_best = total_work = 0
    extra = []
    for (name, line), actions in goals.items():
        for m in METHODS:
            coverage[m] += actions[m].completion <= budget
        singles += any(actions[m].completion <= budget for m in METHODS[:3])
        best = min(METHODS, key=lambda m: actions[m].completion)
        completion = actions[best].completion
        ours = actions[fixed].completion
        charged = min(budget, actions[fixed].work)
        total_work += charged
        family[name][0] += ours <= budget
        family[name][1] += completion <= budget
        if ours <= budget:
            fixed_work += ours
            fastest_work += completion
        elif completion <= budget:
            extra.append([name, line, best])
        else:
            # Separate diagnostic for goals that defeat the whole menu.
            # Charge one attempt even when hindsight knows none can succeed.
            hard_fixed += charged
            hard_best += min(min(budget, a.work) for a in actions.values())
    best_fixed, per_family, oracle = ceilings(goals, budget)
    return dict(fixed=fixed, total=len(goals), coverage=coverage, oracle_singles=singles,
                best_fixed=best_fixed, per_family=per_family, oracle=oracle,
                extra=extra, by_family=dict(family),
                interval=family_interval([b-a for a, b in family.values()]),
                matched_fixed=fixed_work, matched_best=fastest_work,
                break_even=(fixed_work - fastest_work) / len(goals),
                total_work=total_work, hard_fixed=hard_fixed, hard_best=hard_best,
                hard_savings=(hard_fixed - hard_best) / len(goals))


def tight_cutoff(goals, method, cap, unit):
    """Smallest whole deadline preserving all of this method's solves at cap."""
    last = max((row[method].completion for row in goals.values()
                if row[method].completion <= cap * unit), default=0)
    return (last + unit - 1) // unit


def cutoff_comparison(dev, test):
    """Post-hoc transfer test. Apply a fixed stop time to the recorded prefixes."""
    metric = "heartbeats"
    unit, grid = GRIDS[metric]
    full = max(grid)
    development, held_out = costs(dev, metric), costs(test, metric)
    method = select(development, full * unit)
    for source, subset in (("development", development), ("hindsight", held_out),
                           ("full", None)):
        deadline = full if subset is None else tight_cutoff(subset, method, full, unit)
        lost = [[family, line] for (family, line), row in held_out.items()
                if deadline * unit < row[method].completion <= full * unit]
        yield dict(metric=metric, deadline=deadline, unit=unit, source=source, lost=lost,
                   **score(held_out, deadline * unit, method))


def analyze(dev, test=None):
    for metric, (unit, grid) in GRIDS.items():
        development = costs(dev, metric)
        choices = {h: select(development, h * unit) for h in grid}
        data = costs(test, metric) if test is not None else development
        for h, policy in choices.items():
            yield dict(metric=metric, deadline=h, unit=unit,
                       **score(data, h * unit, policy))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dev", type=Path, help="development attempts in JSONL")
    parser.add_argument("test", nargs="?", type=Path, help="held-out attempts in JSONL")
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--frontier", action="store_true", help="scan every observed deadline")
    output.add_argument("--cutoffs", action="store_true", help="compare fixed stopping times in JSON")
    output.add_argument("--json", action="store_true", help="also include each family and extra goal")
    args = parser.parse_args()
    dev = load(args.dev, "dev")
    test = load(args.test, "test") if args.test else None
    if args.frontier:
        print("metric,raw_budget,best_fixed,best_per_family,best_per_goal")
        for metric in GRIDS:
            for row in frontier(costs(test if test is not None else dev, metric)):
                print(metric, *row, sep=",")
        return
    if args.cutoffs:
        if test is None:
            parser.error("--cutoffs requires both splits")
        print(json.dumps(list(cutoff_comparison(dev, test)), indent=2, allow_nan=False))
        return
    rows = list(analyze(dev, test))
    if args.json:
        print(json.dumps(rows, indent=2, allow_nan=False))
        return

    print("Held out" if test is not None else "Development only")
    for metric in GRIDS:
        unit_name = "configured heartbeats" if metric == "heartbeats" else "milliseconds"
        print(f"Budget and savings per query in {unit_name}")
        print("   budget  dev winner         solved  best fixed  by file  by goal   extra  95%"
              "      saves on solves  on misses")
        for r in rows:
            if r["metric"] != metric:
                continue
            m = r["fixed"]
            print(f"{r['deadline']:9}  {m:18} {r['coverage'][m]:6}  {r['best_fixed']:10}  "
                  f"{r['per_family']:7}  {r['oracle']:7}   {len(r['extra']):5}  {str(r['interval']):8}  "
                  f"{r['break_even']/r['unit']:12.3f}  {r['hard_savings']/r['unit']:9.3f}")


if __name__ == "__main__":
    main()
