"""Exact replay of adaptation from randomized Buy or Pass observations.

    python3 -B examples/acquisition_feedback.py write STUDY
    python3 -B examples/acquisition_feedback.py verify STUDY

Freeze the original Binary leaves and their training means. Condition on
the observed control bills. Average over every independent fair assignment
of the *source* routes. No target label enters that fit. A single common
assignment determines all predictions in a given leaf on one fold.
"""
import argparse
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
import json
from math import lcm
from pathlib import Path

if __package__:
    from . import purchase_experiment as ex, prospective_blocks, purchase_overlap
else:
    import purchase_experiment as ex
    import prospective_blocks
    import purchase_overlap

b, p, policy = ex.b, ex.p, ex.policy
ARMS = ("frozen", "paired", "raw", "centered")


def signed_sums(xs):
    """Preserve multiplicities even for zero noise and repeated bills."""
    out = [0]
    for x in xs:
        out = [y + x for y in out] + [y - x for y in out]
    return out


def above_zero(base, noise):
    """Count strict purchases and ties with two half lists of integer sums."""
    base = Fraction(base)
    scale = lcm(base.denominator, *(Fraction(x).denominator for x in noise))
    xs = [int(x * scale) for x in noise]
    offset = int(base * scale)
    n = len(xs)
    low = signed_sums(xs[:n//2])
    high = sorted(signed_sums(xs[n//2:]))
    wins = ties = 0
    for x in low:
        limit = -offset - x
        k = bisect_right(high, limit)
        wins += len(high) - k
        ties += k - bisect_left(high, limit)
    size = 2**n
    b.require(0 <= wins <= size - ties <= size and 2 * abs((base > 0) * size - wins) <= size,
              "Invalid count or violation of agreement")
    return Fraction(wins, size), Fraction(ties, size)


def updates(prior, center, pairs):
    """Expected estimate, additional MSE, probability of buying and tie rate."""
    prior = Fraction(prior)
    total = prior + sum(buy - skip for buy, skip in pairs)
    weight = 1 + len(pairs)

    def deterministic(mean):
        return dict(mean=mean, variance=0, buy=int(mean > 0), tie=int(not mean))

    def randomized(c):
        noise = [buy + skip - 2*c for buy, skip in pairs]
        prob, tie = above_zero(total, noise)
        return dict(mean=total/weight, variance=Fraction(sum(t*t for t in noise), weight**2),
                    buy=prob, tie=tie)

    return dict(frozen=deterministic(prior), paired=deterministic(total/weight),
                raw=randomized(0), centered=randomized(Fraction(center)))


def utility(row, plan):
    return policy.utility(row["arms"][plan])


def pair(row):
    return utility(row, "buy"), utility(row, "pass")


def values(rows, leaf):
    """Allocate only the outcomes associated with this source leaf."""
    return [pair(r) for r in rows if r["leaf"] == leaf]


def label(rows, model):
    result = []
    for r in rows:
        action, leaf = policy.choose(model, r["first"])
        b.require(action in p.MENUS[1] and ("binary" not in r["arms"] or
                  (action, leaf) == (r["arms"]["binary"]["action"], r["arms"]["binary"]["leaf"])),
                  "Binary split disagrees with receipt")
        result.append(dict(r, leaf=leaf))
    return result


def seeds(rows, tree):
    """Derive both the prior and the center solely from the training panel."""
    training = [r for r in rows if r["split"] == "train"]
    priors = {}
    for key, cell in tree["cells"].items():
        leaf = int(key)
        pairs = values(training, leaf)
        n = len(pairs)
        names = sorted(r["family"] for r in training if r["leaf"] == leaf)
        gain = sum(y-x for y, x in pairs)
        b.require(n and names == sorted(cell["members"]) and
                  gain == cell["sums"][p.FIXED.index("buy")] and cell["sums"][1] == 0,
                  "Wrong training cell for Binary")
        priors[leaf] = dict(prior=Fraction(gain, n),
                            center=Fraction(sum(y+x for y, x in pairs), 2*n), count=n)
    b.require(sum(c["count"] for c in priors.values()) == len(training), "Missing training data")
    return priors


def directory(row):
    return row["family"].split("/", 1)[0]


def study(source, target, priors, omit=None):
    """Omit the target's group from its update, or use disjoint panels."""
    def group(r):
        return omit(r) if omit else "all"

    target_ids = {r["family"] for r in target}
    b.require(len(target_ids) == len(target) and len({r["family"] for r in source}) == len(source)
              and target and all(r["leaf"] in priors for r in source+target), "Bad feedback data")
    methods = {name: Counter() for name in ARMS}
    folds = {}
    half = Fraction()
    for block in sorted({group(r) for r in target}):
        src = [r for r in source if not omit or group(r) != block]
        dest = [r for r in target if group(r) == block]
        b.require(not ({r["family"] for r in src} & {r["family"] for r in dest}),
                  "Source and target overlap in a fold")
        cells = folds[block] = {}
        for leaf in sorted({r["leaf"] for r in dest}):
            earlier = values(src, leaf)
            prior = priors[leaf]
            models = updates(prior["prior"], prior["center"], earlier)
            later = [r for r in dest if r["leaf"] == leaf]
            gain = 0
            for r in later:
                y, x = pair(r)
                gain += y - x
                buy, skip = (r["arms"][a] for a in ("buy", "pass"))
                for name, record in models.items():
                    prob, sums = record["buy"], methods[name]
                    sums["squared"] += (record["mean"] - (y-x))**2 + record["variance"]
                    sums["noise"] += record["variance"]
                    sums["purchases"] += prob
                    sums["proved"] += prob*len(buy["accepted"]) + (1-prob)*len(skip["accepted"])
                    sums["work"] += prob*buy["work"] + (1-prob)*skip["work"]
                    sums["vs_pass"] += prob*(y-x)
                    sums["target"] += 1
            for name in ("raw", "centered"):
                diff = (models["paired"]["buy"] - models[name]["buy"])*gain
                b.require(2*abs(diff) <= abs(gain), "Violation of feedback value bound")
            half += Fraction(abs(gain), 2)
            cells[str(leaf)] = dict(source=len(earlier), target=len(later), forecasts=models, gain=gain)

    fixed = {a: sum(utility(r, a) for r in target) for a in p.FIXED}
    best = max(fixed, key=fixed.get)
    oracle = sum(max(0, y-x) for y, x in map(pair, target))
    for name, sums in methods.items():
        b.require(sums["target"] == len(target), "Incomplete feedback scoring")
        if name in ("raw", "centered"):
            b.require(sums["squared"] - sums["noise"] == methods["paired"]["squared"],
                      "Forecast error decomposition failed")
        b.require(sums["vs_pass"] == sums["proved"]*(policy.PRICE*1000)-sums["work"]-fixed["pass"]
                  and sums["vs_pass"] <= oracle, "Utility mismatch")
        sums["vs_fixed"] = sums["vs_pass"] + fixed["pass"] - fixed[best]
        sums["mse"] = Fraction(sums["squared"], len(target))
    result = dict(source=len(source), target=len(target), fixed=fixed, best=best, methods=methods,
                  oracle=oracle, half=half, folds=folds)
    if not omit:
        cost = Fraction(sum(r["arms"][a]["work"] for r in source for a in ("buy", "pass")), 2)
        audit = {}
        for name in ("raw", "centered"):
            delta = methods["paired"]["vs_pass"] - methods[name]["vs_pass"]
            ceiling = oracle - methods[name]["vs_pass"]
            b.require(abs(delta) <= half and delta <= ceiling, "Wrong price of counterfactuals")
            audit[name] = dict(extra_cost=cost, improvement=delta, net=delta-cost, ceiling=ceiling)
        result["audit"] = audit
    return result

def partial_audits(rows, x, center, gain, probability):
    """Price all precommitted sets within one leaf, pruning by symmetry.

    An audit replaces the one-route estimate by the true gain. It removes
    one independent sign but does not move the paired numerator. Commit
    before any signs are observed. The bound is invalid for conditional
    inspection. Expected extra work counts only the initially hidden bill.
    """
    base = Fraction(x)
    items = []
    for row in rows:
        buy, skip = pair(row)
        base += buy - skip
        charge = Fraction(sum(row["arms"][name]["work"] for name in ("buy", "pass")), 2)
        items.append((charge, row["family"], buy+skip-2*center))
    items.sort()
    b.require(all(c > 0 for c, _, _ in items), "Need positive audit cost")
    cap = (Fraction(int(base > 0) + int(gain > 0), 2) - probability) * gain
    b.require(cap >= 0, "Wrong baseline probability")
    n = len(items)
    checked = []
    pruned = 0
    bounds = []

    def visit(start, selected, cost):
        nonlocal pruned
        chance, ties = above_zero(base, [t for j, (_, _, t) in enumerate(items) if j not in selected])
        uplift = (chance-probability)*gain
        b.require((selected or chance == probability) and uplift <= cap, "Invalid selection bound")
        checked.append(dict(files=[items[j][1] for j in selected], cost=cost, buy=chance,
                            tie=ties, improvement=uplift, net=uplift-cost))
        if selected:
            bounds.append(uplift-cost)
        for k in range(start, n):
            new = cost + items[k][0]
            if new > cap:
                # Every nonempty subset of the sorted tail costs at least this much.
                pruned += (1 << (n-k)) - 1
                bounds.append(cap-new)
                break
            visit(k+1, (*selected, k), new)

    visit(0, (), 0)
    best = max(checked, key=lambda entry: entry["net"])
    b.require(pruned+len(checked) == 1 << n and best["net"] == max([0, *bounds]),
              "Unreconciled audit search")
    return dict(n=n, total=1 << n, pruned=pruned, ceiling=cap, checked=checked,
                best=best, upper_nonempty=max(bounds, default=None))


def subsets(rows, seeds, transfer):
    """The costs, gains and updates add across leaves. Target labels here
    upper bound the best possible subset, without training another policy.
    """
    result = {}
    cells = transfer["folds"]["all"]
    b.require(set(cells) == {str(r["leaf"]) for r in rows}, "Unpaired audit leaf")
    for arm in ("raw", "centered"):
        table = {}
        for key, cell in cells.items():
            leaf = int(key)
            seed = seeds[leaf]
            table[key] = partial_audits([r for r in rows if r["leaf"] == leaf],
                seed["prior"], seed["center"] if arm == "centered" else 0,
                cell["gain"], cell["forecasts"][arm]["buy"])
        total = sum(t["n"] for t in table.values())
        best = sum(t["best"]["net"] for t in table.values())
        b.require(total == len(rows) and best >= transfer["audit"][arm]["net"],
                  "Full pairing was better than the maximum over all subsets")
        result[arm] = dict(leaves=table, total=1 << total, best_net=best,
                           unique_empty=all(t["upper_nonempty"] < 0 for t in table.values()))
    return result


def encode(value):
    """Write every nonintegral expectation as an exact rational."""
    if isinstance(value, Fraction):
        return value.numerator if value.denominator == 1 else str(value)
    if isinstance(value, dict):
        return {str(k): encode(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [encode(x) for x in value]
    return value


def report(path):
    # The paid experiments have their own comparison commands that recheck
    # training and the fit. Reconcile the leaf assignment and ledgers here.
    models = json.loads((path / "policy.json").read_bytes())
    tree = json.loads((path / "fit.json").read_bytes())["binary"]
    model = tree["model"]
    b.require(model == models[p.LIVE.index("binary")] and model["scope"] == 1,
              "Expected the frozen offer-only Binary tree")
    dev = label(ex.development(path), model)
    priors = seeds(dev, tree)
    screen = label(p.load(path / "test", ex.phase_cases("test"), models), model)
    first = label(p.load(path / "prospective/test", prospective_blocks.cases(), models), model)
    data = dev+screen+first
    digests = {r["family"]: r["digest"] for r in data}
    b.require(len(digests) == len(data) and all(directory(r) == r["group"] for r in first),
              "Overlapping feedback panels or changed first-offer directories")
    visible = set().union(*(purchase_overlap.dependencies(r["family"], raw=True) for r in screen))
    b.require(visible.isdisjoint(r["family"] for r in first), "New feedback source imports a target")
    transfer = study(screen, first, priors)
    return encode(dict(priors=priors, measurements=digests, policy=b.sha(path / "policy.json"),
                       fit=b.sha(path / "fit.json"), transfer=transfer, subsets=subsets(screen, priors, transfer),
                       disjoint=study(screen, first, priors, directory),
                       screen=study(screen, screen, priors, lambda r: r["group"]),
                       first=study(first, first, priors, directory)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("write", "verify"))
    parser.add_argument("root", type=Path)
    opts = parser.parse_args()
    for i in (1, 2):
        path = opts.root / f"feedback-{i}.json"
        result = report(opts.root / f"replay{i}")
        ex.persist(path, result, create=opts.action == "write")
        b.require(path.read_bytes() == b.dump(result).encode(), "Feedback report differs")
        print("Checked", path.name, b.sha(path), flush=True)


if __name__ == "__main__":
    main()
