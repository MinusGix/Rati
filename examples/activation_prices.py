"""Exact information audits for all trigger prices on the 16-signal example.

Run on a development pilot or a complete repeat with --remeasured. The
pair-only surrogate is fitted on the training blocks and evaluated offline.
Its gross gains need not agree with those supplied by the prover.
"""
import argparse
from itertools import combinations
from pathlib import Path

if __package__:
    from . import activation_overlap as source
else:
    import activation_overlap as source

ap, b = source.ap, source.b


def transform(xs, inverse=False):
    """Sum over subsets, or invert the sums. Each pass changes one bit."""
    n = len(xs)
    b.require(n and n & (n-1) == 0, "Need a complete subset table")
    work = list(xs)
    d = -1 if inverse else 1
    bit = 1
    while bit < n:
        for start in range(bit, n, bit*2):
            for j in range(start, start+bit):
                work[j] += d*work[j-bit]
        bit *= 2
    return work


def recover(prices):
    return transform([prices[-1]-x for x in reversed(prices)], inverse=True)


def vector(table):
    """Direct gross and fee sums. No optimizer or price inversion is needed."""
    p, c = table["gross"], table["cost"]
    n = len(p)
    b.require(0 < n <= 16, "Use the small vocabulary for full price enumeration")
    gross, fees = [0]*(1 << n), [0]*(1 << n)
    for i, g in enumerate(p):
        gross[1 << i] = g
    for row, fee in zip(table["seen"], c, strict=True):
        b.require(b.nat(fee) and len(row) == len(set(row)) and
                  all(b.nat(s) and s < n for s in row), "Incorrect mask or fee")
        fees[sum(1 << s for s in row)] += fee
    total = sum(c)
    # A file is skipped precisely when its mask is contained in the complement.
    prices = [x+y-total for x, y in zip(transform(gross), reversed(transform(fees)), strict=True)]
    record = [g-f for g, f in zip(gross, fees, strict=True)]
    record[0] = 0
    b.require(recover(prices) == record, "Inversion changed the exact fee record")
    return prices


def audit(prices, gross):
    """Two tests, allowing arbitrary gross gains or specifying them independently."""
    b.require(len(prices) == 1 << len(gross), "Wrong number of prices")
    record = recover(prices)
    higher = sum(max(0, v) for i, v in enumerate(record) if i.bit_count() > 1)
    last = [prices[-1]-prices[-1-(1 << s)] for s in range(len(gross))]
    b.require(last == [record[1 << s] for s in range(len(gross))], "Two-claim audit mismatch")
    over = [max(0, v-g) for v, g in zip(last, gross, strict=True)]
    return dict(masks=len(prices), excess=higher, over=over, violating=sum(x > 0 for x in over),
                total=sum(over), minimum_gross=last)


def estimates(table):
    """Fit all singletons, then all pairs. Apply a separate gross constraint."""
    p = table["gross"]
    ids = range(len(p))
    solo = [ap.value(table, [i]) for i in ids]
    joint = {}
    for i, j in combinations(ids, 2):
        saving = ap.value(table, [i, j])-solo[i]-solo[j]
        b.require(saving >= 0, "Negative co-occurrence")
        if saving:
            joint[i, j] = saving
    implied = [solo[i]+sum(z for pair, z in joint.items() if i in pair) for i in ids]
    pair = dict(gross=implied, cost=list(joint.values()), seen=list(map(list, joint)))
    capped = dict(pair, gross=[min(x, y) for x, y in zip(implied, p, strict=True)])
    return dict(single=dict(gross=solo, cost=[], seen=[]), pair=pair, capped=capped, full=table)


def price_study(tables):
    """All choices are fixed on the first, training, table."""
    data = tables["train"]
    p = data["gross"]
    true = vector(data)
    result = {}
    for name, t in estimates(data).items():
        prices = vector(t)
        fit = ap.optimal(t)
        active = fit["active"]
        predicted = fit["reward"]
        b.require(predicted == max(prices) == prices[sum(1 << i for i in active)],
                  "Cut and full enumeration disagree")
        if name == "pair":
            b.require(all(x == true[i] for i, x in enumerate(prices) if i.bit_count() <= 2),
                      "Lower-order prices changed")
        checks = audit(prices, p)
        b.require(checks["excess"] == 0 and (name == "pair" or not checks["total"]),
                  "Unexpected violations")
        result[name] = dict(assumed_gross=t["gross"], checks=checks, active=active,
                            predicted=predicted, differences=sum(x != y for x, y in zip(prices, true)),
                            replay={s: ap.value(table, active) for s, table in tables.items()})
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--remeasured", action="store_true")
    args = parser.parse_args()
    print(b.dump(price_study(source.tables(args.root, not args.remeasured))), end="")
