"""Identify a purchase using incomplete information about shared setup costs.

    python3 -B examples/activation_overlap.py PILOT
    python3 -B examples/activation_overlap.py RUN --remeasured

Only the development pilot must match the literals in ActivationMarginal.lean.
Fresh panels describe the same proposed change without choosing new signals.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

if __package__:
    from . import activation_policy as ap
else:
    import activation_policy as ap

b, ex = ap.b, ap.ex
X, K = 6, {7, 15}


def describe(table):
    c, s, p = (table[k] for k in ("cost", "seen", "gross"))
    b.require(len(p) == 16 and all(row and len({i & 4 for i in row}) == 1 for row in s),
              "Each block must have just one helper relation")

    def bill(ids):
        return sum(z for z, row in zip(c, s, strict=True) if set(row) & ids)

    total = sum(z for z, row in zip(c, s, strict=True) if row[0] & 4)
    left, right, combined = bill({7}), bill({15}), bill(K)
    overlap, single = left+right-combined, bill({X})
    low = p[X]-min(single, total-combined)
    high = p[X]-max(0, single-combined)
    actual = ap.value(table, K | {X}) - ap.value(table, K)
    threshold = left+right+p[X]-total
    b.require(low <= actual <= high and low == max(p[X]-single, threshold-overlap),
              "Realized margin outside its feasible range")
    return dict(gross=p[X], cost=single, left=left, right=right, covered=combined, total=total,
                overlap=overlap, threshold=threshold, low=low, high=high, actual=actual,
                individually_profitable=all(p[j] > bill({j}) for j in K),
                optimum=ap.optimal(table)["active"])


def switch(table, move=200000):
    """Change a single pair fee while retaining the same mask support."""
    fees = Counter()
    for ids, cost in zip(table["seen"], table["cost"], strict=True):
        fees[tuple(ids)] += cost
    before = describe(table)
    masks = [(6, 7, 14), (6, 14, 15), (6, 14), (6, 7, 14, 15)]
    original = [fees[k] for k in masks]
    b.require(move > 0 and min(original[:2]) > move and min(original[2:]) > 0,
              "Cannot transfer this much mass with fixed support")
    for k, d in zip(masks, (-move, -move, move, move), strict=True):
        fees[k] += d
    alt = dict(gross=table["gross"], cost=list(fees.values()), seen=[list(v) for v in fees])
    b.require(sum(table["cost"]) == sum(alt["cost"]), "Total fees changed")
    for n in (0, 1, 2):
        for ids in combinations(range(16), n):
            diff = ap.value(alt, ids) - ap.value(table, ids)
            b.require(diff == (move if set(ids) == K else 0), "Different singleton or pair")
    changed = describe(alt)
    b.require(changed["actual"] == before["actual"]-move and
              changed["overlap"] == before["overlap"]+move, "Wrong switch")
    return dict(masks=masks, original=original, move=move, changed=changed)


def tables(root, exact=True):
    blocks = [ap.extract(root, case) for q in ("anchors", "dev") for case in ex.phase_cases(q)]
    out = {k: ap.panel([r for r in blocks if r.split == key], 2)
           for k, key in (("train", "train"), ("validation", "val"))}
    if not exact:
        b.require(ap.fit(blocks)["model"]["scope"] == 2, "Requires the 16-bin vocabulary")
        for title, location in (("test", "activation"), ("challenge", "prospective")):
            x = json.loads((root / location / "results.json").read_text())
            details = (x if title == "test" else x["activation"])["details"]
            data = [ap.Block(k, r["group"], "test", r["setup"], tuple(r["gross"]),
                             ((), (), tuple(r["signals"]))) for k, r in details.items()]
            out[title] = ap.panel(data, 2)
    return out


def report(root, exact=True):
    panels = tables(root, exact)
    result = {k: describe(t) for k, t in panels.items()}
    d = result["train"]
    if exact:
        change = switch(panels['train'])
        result["alternative"] = change
        b.require(d["optimum"] == [6, 7, 15] and d["actual"] == d["low"] > 0 and
                  change["changed"]["optimum"] == [7, 15] and change["changed"]["actual"] < 0,
                  "Pilot no longer gives the stated reversal")
        fields = ("gross", "cost", "left", "right", "total", "overlap")
        constants = [d[k] for k in fields] + change["original"] + [change["move"]]
        line = "def pilot : Inputs := ⟨" + ", ".join(map(str, constants)) + "⟩"
        source = (b.ROOT / "examples/ActivationMarginal.lean").read_text()
        b.require(line in " ".join(source.split()),
                  "Drift from the audited Lean example")
    return result


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("root", type=Path)
    arg.add_argument("--remeasured", action="store_true")
    opts = arg.parse_args()
    print(b.dump(report(opts.root, not opts.remeasured)), end="")
