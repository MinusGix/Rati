"""C1. Evaluate paid proofs on the same targets, including setup on every prefix.

    python3 examples/reuse_analysis.py RUN [--json]
"""
from fractions import Fraction
from itertools import accumulate
import argparse
import json
from pathlib import Path
from statistics import median

if __package__:
    from . import reuse_benchmark as bench
else:
    import reuse_benchmark as bench

FIXED = ("direct", "four", "five")


def ledger(setup, direct, live):
    """Compare target bills at equal coverage. A first win need not persist."""
    if len(direct) != len(live) or not live or min(setup, *direct, *live) < 0:
        raise ValueError("Need nonnegative bills on the same nonempty batch")
    deltas = [a - b for a, b in zip(direct, live, strict=True)]
    prefix = list(accumulate(deltas, initial=-setup))[1:]
    return dict(setup=setup, live=sum(live), total=setup + sum(live), saved=prefix[-1],
                prefix=prefix,
                first=next((i for i, v in enumerate(prefix, 1) if v >= 0), None),
                sustained=next((i+1 for i in range(len(prefix)) if min(prefix[i:]) >= 0), None))


def mixture(blocks, names):
    """Uniform prior over named blocks, one purchase *before* the draw.

    The three fixed arms may also be compared to free announcement of
    the first target, or to perfect knowledge of the best fixed arm.
    """
    def value(name, arm):
        return blocks[name][arm]["saved"]

    totals = {a: sum(value(b, a) for b in names) for a in (*FIXED, "lazy")}
    winner = max(FIXED, key=totals.get)
    oracle = sum(max(value(b, a) for a in FIXED) for b in names)
    first = {b["name"]: {4: "four", 5: "five"}.get(b["goals"][0]["degree"], "direct")
             for b in bench.blocks()}
    return dict(blocks=names, count=len(names), totals=totals, fixed=winner, announced=oracle,
                premium=oracle-totals[winner], first_target=sum(value(b, first[b]) for b in names))


def degree_hint(blocks, names, *, random_target):
    """Optimal fixed purchase after a free signal, under a uniform block prior.

    Reveal the first degree or a degree sampled uniformly without its index.
    The latter leaves the target order unchanged. Each block contributes an
    equal number of equally weighted possibilities.
    """
    hints = {}
    sizes = set()
    for b in bench.blocks():
        if b["name"] not in names:
            continue
        degrees = [g["degree"] for g in b["goals"]]
        signals = degrees if random_target else degrees[:1]
        sizes.add(len(signals))
        for degree in signals:
            values = hints.setdefault(str(degree), {a: 0 for a in FIXED})
            for a in FIXED:
                values[a] += blocks[b["name"]][a]["saved"]
    if len(sizes) != 1:
        raise ValueError("Expected equal numbers of samples per block")
    best = {k: max(FIXED, key=v.get) for k, v in hints.items()}
    return dict(count=len(names) * sizes.pop(), choose=best,
                total=sum(hints[k][a] for k, a in best.items()), totals=hints)


def threshold(win, loss):
    """Mixture probability at which the two expected bills are equal."""
    return str(Fraction(-loss, win - loss)) if loss <= 0 < win else None


def analyze(rows, clock):
    bench.validate(rows)
    setup = {a: median(r[clock] for r in rows if r["phase"] == "setup" and r["arm"] == a)
             for a in bench.ARMS}
    blocks = {}
    for b in bench.blocks():
        name = b["name"]
        table = blocks[name] = {}
        bills = {}
        for a in bench.ARMS:
            trials = [r for r in rows if r["arm"] == a and r.get("block") == name]
            if not all(r["status"] == "accepted" for r in trials):
                raise ValueError("Comparing costs alone requires equal coverage")
            bills[a] = [median(r[clock] for r in trials if r["index"] == i)
                        for i in range(len(b["goals"]))]
            record = table[a] = ledger(setup[a], bills["direct"], bills[a])
            first = [r for r in trials if r["repeat"] == 0]
            record.update(used=sum(r["used"] for r in first),
                          failed=sum(r["rewrite"]["status"] == "failure" for r in first),
                          lazy_setup=sum(r["buy"]["status"] == "accepted" for r in first))
            # The fee below is additional to all measured costs.
            record["extra_fee_per_query"] = str(Fraction(record["saved"], len(b["goals"])))
    crossings = {}
    for n, arm in ((4, "four"), (5, "five")):
        useful = blocks[f"dense{n}"][arm]["saved"]
        crossings[arm] = {name: threshold(useful, row[arm]["saved"])
                          for name, row in blocks.items() if name != f"dense{n}"}
    return dict(metric=clock, blocks=blocks, dense_probability=crossings,
                hidden=mixture(blocks, list(blocks)),
                dense_only=mixture(blocks, ["dense4", "dense5"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--json", action="store_true", help="write both clocks and all prefixes")
    parser.add_argument("--signals", action="store_true", help="price hints about future demand")
    args = parser.parse_args()
    rows = [json.loads(s) for s in (args.folder / "c1.jsonl").read_text().splitlines()]
    reports = [analyze(rows, k) for k in ("heartbeats", "wall_ns")]
    if args.signals:
        blocks = reports[0]["blocks"]
        hints = {name: degree_hint(blocks, list(blocks), random_target=random)
                 for name, random in (("first", False), ("random", True))}
        print(json.dumps(hints, indent=2))
        return
    if args.json:
        print(json.dumps(reports, indent=2))
        return
    print("Configured heartbeats. Positive values mean a saving over direct proofs.")
    print("block     arm        setup     live    saving   used   failed  durable payback")
    for name, table in reports[0]["blocks"].items():
        for a, r in table.items():
            print(f'{name:<10}{a:<9}{r["setup"]/1000:7.2f}{r["live"]/1000:10.2f}'
                  f'{r["saved"]/1000:10.2f}{r["used"]:7}{r["failed"]:9}  {r["sustained"] or "-"}')
    for key in ("hidden", "dense_only"):
        m = reports[0][key]
        print(f'Uniform on {m["blocks"]}: best fixed arm {m["fixed"]}, '
              f'mean value of free announcement {m["premium"]/m["count"]/1000:.3f}')


if __name__ == "__main__":
    main()
