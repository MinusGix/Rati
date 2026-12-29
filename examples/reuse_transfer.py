"""Transfer six fixed proof routes from List.rotate to four new Mathlib blocks.

    python3 -B examples/reuse_transfer.py manifest
    python3 -B examples/reuse_transfer.py run --out DIRECTORY
    python3 -B examples/reuse_transfer.py verify --out DIRECTORY

Within each file, the first declaration is the purchased lemma. All target
statements use the same snapshot from before it. No tuning on these results.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

if __package__:
    from . import source_reuse as src
else:
    import source_reuse as src

MATHLIB = src.ROOT / ".lake/packages/mathlib/Mathlib"
# Source, free unfolding, helper and next eight theorem headers, pinned digest.
BLOCKS = (
    ("Data/Finset/Powerset", "Finset.powerset", (36, 42, 47, 49, 52, 56, 60, 64, 68),
     "cff2d246934cd2c1eb4d264985c863d6d5f1e364a65b62eceb695dadd0098be3"),
    ("Data/Finset/Range", "Finset.range", (63, 67, 71, 75, 78, 80, 82, 85, 87),
     "9361cb876e8cd5c1009579ba23c32f484a247f99633cc788aa9221577e999455"),
    ("Data/Nat/Count", "Nat.count", (52, 57, 61, 66, 70, 73, 76, 80, 82),
     "1204b13b6318589c880bd677c774c80cd60bebe0ae58c60bafcb863046bbbf10"),
    ("Data/Set/Piecewise", "Set.piecewise", (55, 59, 62, 70, 73, 76, 80, 86, 92),
     "dfde7fedacebe46928af382c7bdd3a8959477815916102e0c3ecac4a4f1c8d0d"),
)


def plan(family, key, numbers, digest):
    data = (MATHLIB / f"{family}.lean").read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Source changed for {family}")
    lines = data.decode().splitlines()
    goals = []
    for pos, i in enumerate(numbers):
        start = i
        while lines[start - 2].startswith(("@[", "/--")):
            start -= 1
        m = re.match(r"theorem (\w+'?)( .*?) :=", "\n".join(lines[i-1:i+4]), re.DOTALL)
        if not m:
            raise ValueError(f"Cannot parse {family} at {i}")
        target, header = m.groups()
        goals.append(dict(start=start, line=i, target=target, header=header, offset=pos))
    helper = "\n".join(lines[numbers[0]-1:goals[1]["start"]-1]).split(" :=", 1)[1].rstrip()
    return dict(source="Mathlib." + family.replace("/", "."), sha256=digest, unfoldKey=key,
                goals=goals, predicates=[src.signature(g["header"], infer=True) for g in goals],
                suppliedProof=helper, routes=list(src.ROUTES), repeats=len(src.ROUTES), cap=src.CAP)


def compare(baseline, alternative):
    before, after = set(baseline["solved"]), set(alternative["solved"])
    return dict(lost=sorted(before - after), gained=sorted(after - before),
                saved=baseline["heartbeats"] - alternative["heartbeats"])


def comparisons(report):
    direct, unfold, helper, both, reverse, short = (report[r] for r in src.ROUTES)
    return dict(stop=compare(both, short), order=compare(reverse, both),
                buy=compare(unfold, both), buy_alone=compare(direct, helper))


def replay(out, measure=False):
    results = {}
    for b in BLOCKS:
        family, key, numbers, _ = b
        config = plan(*b)
        dest = out / key
        if measure:
            src.run(dest, config, MATHLIB / f"{family}.lean")
        if json.loads((dest / "source_plan.json").read_text()) != config:
            raise ValueError(f"Plan drift for {key}")
        rows = [json.loads(s) for s in (dest / "source.jsonl").read_text().splitlines()]
        summary = src.combined_summary(rows, numbers)
        if json.loads((dest / "summary.json").read_text()) != summary:
            raise ValueError(f"Summary drift for {key}")
        results[key] = dict(routes=summary, contrasts=comparisons(summary))
    return results


def totals(results):
    """Equal weight per block. Positive work savings favor the second route.

    For a common prize per solved goal the second route ties the first at
    -saved / extra. Separate identities are needed for arbitrary prizes.
    """
    summary = {}
    for name in ("stop", "order", "buy", "buy_alone"):
        parts = [b["contrasts"][name] for b in results.values()]
        saved = sum(p["saved"] for p in parts)
        lost = sum(len(p["lost"]) for p in parts)
        gained = sum(len(p["gained"]) for p in parts)
        extra = gained - lost
        summary[name] = dict(saved=saved, lost=lost, gained=gained,
                             tie_raw_hb=-saved / extra if extra else None,
                             robust=(not lost and saved >= 0))
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("manifest", "run", "verify"))
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.mode == "manifest":
        print(json.dumps([plan(*b) for b in BLOCKS], indent=2, ensure_ascii=False))
        return
    if args.out is None:
        parser.error("Specify --out DIRECTORY")
    results = replay(args.out, args.mode == "run")
    for key, r in results.items():
        print(key)
        for arm, trial in r["routes"].items():
            print(f'  {arm:<28} {trial["heartbeats"]/1000:9.2f} '
                  f'{len(trial["solved"])}/8 solved, {len(trial["used"])} use the lemma')
        print("  Dropping the final search", r["contrasts"]["stop"])
    print("All four blocks, raw heartbeats", totals(results))


if __name__ == "__main__":
    main()
