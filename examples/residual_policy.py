"""Small lossless-on-training trees with a price for reading a richer record."""
from dataclasses import dataclass
from functools import cache

if __package__:
    from . import residual_benchmark as bench, stop_benchmark, stop_policy
else:
    import residual_benchmark as bench
    import stop_benchmark
    import stop_policy

FEATURES = ("reuse", "progress", "goals", "eq", "iff", "forall", "order", "connective",
            "membership", "exists", "locals", "depth", "nodes", "fvars", "bvars", "binders",
            "literals", "arithmetic", "orders", "equalities", "memberships", "connectives")
STATEMENT = (*stop_policy.INPUTS, "reuse")
MODES = bench.LEARNED


@dataclass(frozen=True)
class Point:
    label: str
    family: str
    x: tuple[int, ...]
    rescue: bool
    delta: int
    fee: int


def points(rows, mode):
    """Only prefix misses. All prices use raw heartbeats."""
    bench.require(mode in MODES, "Unknown observation mode")
    data = []
    for row in rows:
        if row["features"] is None:
            continue
        bills = row["bills"]
        features = tuple(row["features"])
        if mode == "statement":
            features = tuple(bench.statement_features(row["header"], features[0]))
        data.append(Point(row["id"], row["family"], features, bills["full"]["ok"],
                          bills["observe"]["net"] - bills["decline"]["net"],
                          bills["observe"]["fee"]))
    return data


def fit(data, mode, depth, min_goals, min_files):
    """Exact empirical maximum subject to support and zero training losses.

    Each set of examples is represented by a bit mask. At the first fine
    split we charge all examples reaching it, including those for which
    the chosen action will be to continue. Its children inherit paid=True.
    For rich the fee is a constant and for cheap the fine splits are absent.
    Signed savings allow a second split even in a rescue-free region.
    """
    if mode not in MODES or not data or depth not in (1, 2) or min(min_goals, min_files) < 1:
        raise ValueError("Invalid fitting request")
    if any(len(p.x) != len(FEATURES) or p.fee < 0 for p in data):
        raise ValueError("Invalid training record")
    rescue = sum(1 << i for i, p in enumerate(data) if p.rescue)
    # The first column achieving any partition is at least as cheap as
    # every subsequent one. Keep the lowest index and threshold on ties.
    partitions = {}
    for j in range(bench.CHEAP if mode == "cheap" else len(FEATURES)):
        buckets = {}
        for i, p in enumerate(data):
            buckets[p.x[j]] = buckets.get(p.x[j], 0) | (1 << i)
        mask = 0
        for cut in sorted(buckets)[:-1]:
            mask |= buckets[cut]
            partitions.setdefault(mask, (j, cut))

    def members(mask):
        while mask:
            bit = mask & -mask
            yield data[bit.bit_length() - 1]
            mask ^= bit

    @cache
    def solve(mask, levels, paid):
        if mask.bit_count() < min_goals:
            return 0, 0, True
        gain, size, tree = 0, 0, True
        if not (mask & rescue) and len({p.family for p in members(mask)}) >= min_files:
            delta = sum(p.delta for p in members(mask))
            if delta > 0:
                gain, tree = delta, False
        if levels:
            fee = 0 if paid else sum(p.fee for p in members(mask))
            for part, (j, cut) in partitions.items():
                left = part & mask
                if left in (0, mask):
                    continue
                fine = j >= bench.CHEAP
                # At depth two, requiring a first fine query to cover
                # strictly fewer than half the sample also prevents both
                # children of the root from making one.
                if mode == "budgeted" and fine and not paid and 2*mask.bit_count() >= len(data):
                    continue
                a, s, low = solve(left, levels - 1, paid or fine)
                b, t, high = solve(mask ^ left, levels - 1, paid or fine)
                net = a + b - (fee if fine else 0)
                if (net, -(s+t+1)) > (gain, -size):
                    gain, size, tree = net, s+t+1, (j, cut, low, high)
        return gain, size, tree

    try:
        _, _, rule = solve((1 << len(data)) - 1, depth, mode not in ("selective", "budgeted"))
        nodes = stop_policy.encode(rule)
        stop_benchmark.validate_tree(nodes)
        return nodes
    finally:
        solve.cache_clear()


def explain(nodes, mode, i=0):
    j, cut, left, right = nodes[i]
    if left == right:
        return "continue" if left else "stop"
    name = (STATEMENT if mode == "statement" else FEATURES)[j]
    return (f"if {name} <= {cut} then ({explain(nodes, mode, left)}) "
            f"else ({explain(nodes, mode, right)})")


def score(data, mode, nodes):
    skipped, lost, inspected, avoided, charge, files = 0, [], 0, 0, 0, set()
    for p in data:
        go, query = bench.decide(nodes, p.x)
        if mode == "rich" or (mode in ("selective", "budgeted") and query):
            inspected += 1
            charge += p.fee
        if not go:
            skipped += 1
            avoided += p.delta
            files.add(p.family)
            if p.rescue:
                lost.append(p.label)
    return dict(skipped=skipped, files=len(files), lost=lost, inspected=inspected,
                avoided=avoided, charge=charge, net=avoided-charge)


def rank(candidate):
    val = candidate["val"]
    return len(val["lost"]), -val["net"], len(candidate["nodes"])


def train(rows):
    """Freeze a single challenger per record, including rejected diagnostics."""
    if any(r["split"] not in ("train", "val") for r in rows):
        raise ValueError("Unexpected split in fitting data")
    training = [r for r in rows if r["split"] == "train"]
    validation = [r for r in rows if r["split"] == "val"]
    if {r["family"] for r in training} & {r["family"] for r in validation}:
        raise ValueError("Fitting and validation families overlap")
    search, selected = {}, {}
    for mode in MODES:
        fit_on, validate = points(training, mode), points(validation, mode)
        if not all(any(p.rescue for p in data) for data in (fit_on, validate)):
            raise ValueError("Missing rescue supervision")
        candidates = []
        for depth in (1, 2):
            for goals, files in stop_policy.SUPPORT:
                tree = fit(fit_on, mode, depth, goals, files)
                candidates.append(dict(depth=depth, goals=goals, files=files, nodes=tree,
                                       rule=explain(tree, mode),
                                       train=score(fit_on, mode, tree),
                                       val=score(validate, mode, tree)))
        useful = [c for c in candidates if len(c["nodes"]) > 1]
        selected[mode] = min(useful or candidates, key=rank)
        search[mode] = candidates
    primary = min(bench.RESIDUAL, key=lambda m: rank(selected[m]))
    val = selected[primary]["val"]
    return (dict(primary=primary, validated=not val["lost"] and val["net"] > 0,
                 trees={m: selected[m]["nodes"] for m in bench.LEARNED}), dict(selected=selected, search=search))
