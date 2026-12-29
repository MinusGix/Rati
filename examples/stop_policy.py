"""Fit a decision tree on the cost of continuing a failed proof search.

A3 only uses the public statement. Each fitting example represents one failed
prefix, including the result and cost of the unconditionally tried grind.
The chosen tree runs in StopBenchmark.lean.
"""
from dataclasses import dataclass
from functools import cache
from hashlib import sha256
import argparse
import json
from pathlib import Path
from statistics import median

if __package__:
    from . import stop_benchmark as bench
else:
    import stop_benchmark as bench

# The last measured feature, prefix_hb, can vary from run to run. Exclude it.
INPUTS = ("length", "binders", "arrows", "forall", "exists", "iff", "eq",
          "ne", "le", "lt", "member", "and", "or", "not", "dot", "mul",
          "add", "numeral", "colon", "open", "upper")
SUPPORT = ((5, 2), (12, 3), (25, 4))


@dataclass(frozen=True)
class Example:
    family: str
    x: tuple[int, ...]
    success: bool
    cost: int  # grind only, raw heartbeats


def encode(tree):
    """Flatten a Boolean or (column, threshold, left, right) tree in preorder."""
    nodes = []

    def visit(t):
        here = len(nodes)
        nodes.append(None)
        if type(t) is bool:
            nodes[here] = [0, 0, int(t), int(t)]
        else:
            j, cut, left, right = t
            nodes[here] = [j, cut, visit(left), visit(right)]
        return here

    visit(tree)
    return nodes


def check_tree(nodes):
    bench.validate_tree(nodes)
    if any(row[0] >= len(INPUTS) for row in nodes):
        raise ValueError("Only statement features are admissible")


def predict(nodes, x):
    """The deployed Boolean is True when the policy asks for grind."""
    i = 0
    for _ in nodes:
        j, cut, left, right = nodes[i]
        if left == right:
            return bool(left)
        i = left if x[j] <= cut else right
    raise ValueError("Nonterminating tree")


def explain(nodes, i=0):
    j, cut, left, right = nodes[i]
    if left == right:
        return "continue" if left else "stop"
    return f"if {INPUTS[j]} <= {cut} then ({explain(nodes, left)}) else ({explain(nodes, right)})"


def fit(points, depth, min_goals, min_files):
    """Search exactly over all splits at observed feature values.

    A solution is (avoided raw work, number of splits, tree). A stop leaf
    must have enough support and no successful continuation. For a fixed
    split those constraints and the objective separate across its children.
    Searching both subtrees independently therefore gives a global optimum.
    """
    if not points or depth not in (1, 2) or min_goals < 1 or min_files < 1:
        raise ValueError("Invalid fitting sample or constraints")
    if any(p.cost <= 0 or len(p.x) != len(INPUTS) for p in points):
        raise ValueError("Invalid continuation bill or feature count")
    data = tuple(points)
    # Identical partitions on the fitting sample are tied by feature then cut.
    splits = {}
    for j in range(len(INPUTS)):
        values = sorted(set(p.x[j] for p in data))
        for cut in values[:-1]:
            group = frozenset(i for i, p in enumerate(data) if p.x[j] <= cut)
            splits.setdefault(group, (j, cut))

    @cache
    def solve(ids, levels):
        if len(ids) < min_goals or len({data[i].family for i in ids}) < min_files:
            return 0, 0, True
        if not any(data[i].success for i in ids):
            return sum(data[i].cost for i in ids), 0, False
        best = (0, 0, True)
        if levels:
            for group, (j, cut) in splits.items():
                left = group & ids
                if not left or len(left) == len(ids):
                    continue
                a, sa, low = solve(left, levels - 1)
                b, sb, high = solve(ids - left, levels - 1)
                if (a + b, -(sa + sb + 1)) > (best[0], -best[1]):
                    best = a + b, sa + sb + 1, (j, cut, low, high)
        return best

    try:
        _, _, tree = solve(frozenset(range(len(data))), depth)
        return encode(tree)
    finally:
        solve.cache_clear()


def estimate(tree, rows):
    stop = [r for r in rows if not predict(tree, r.x)]
    return dict(skipped=len(stop), lost=sum(r.success for r in stop),
                avoided_hb=sum(r.cost for r in stop), files=len({r.family for r in stop}))


def train(training, validation):
    if {p.family for p in training} & {p.family for p in validation}:
        raise ValueError("Fitting and validation families overlap")
    if not validation:
        raise ValueError("No validation failures of the prefix")
    candidates = []
    for depth in (1, 2):
        for min_goals, min_files in SUPPORT:
            nodes = fit(training, depth, min_goals, min_files)
            check_tree(nodes)
            candidates.append(dict(depth=depth, min_goals=min_goals, min_files=min_files,
                                   nodes=nodes, rule=explain(nodes), train=estimate(nodes, training),
                                   val=estimate(nodes, validation)))
    usable = [i for i, c in enumerate(candidates) if len(c["nodes"]) > 1]
    if not usable:
        raise ValueError("No nonconstant learned rule satisfies the training constraints")

    def rank(i):
        c = candidates[i]
        return (c["val"]["lost"], -c["val"]["avoided_hb"], len(c["nodes"]), i)

    return candidates, min(usable, key=rank)


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


@dataclass(frozen=True)
class Run:
    accepted: bool
    work: int
    ns: int
    prefix_ok: bool
    prefix: int
    decision: int
    grind: int
    continued: bool


@dataclass(frozen=True)
class Goal:
    family: str
    line: int
    fused: Run
    always: Run
    policy: Run
    x: tuple[int, ...]

    @property
    def key(self):
        return f"{self.family}:{self.line}"

    def point(self):
        if self.always.prefix_ok or not self.always.continued:
            raise ValueError("Need an observed continuation")
        return Example(self.family, self.x, self.always.accepted, self.always.grind)


def aggregate(family, line, runs, tree):
    """Fold three trials per method. Outcomes must be stable for this analysis."""
    def summarize(method):
        trials = runs[method]

        def med(key):
            return median(r[key] for r in trials)

        def fixed(key):
            values = {r[key] for r in trials}
            if len(values) != 1:
                raise ValueError(f"Unstable {key} for {family}:{line}")
            return values.pop()
        if len(trials) != 3 or fixed("status") == "capped":
            raise ValueError("Cannot use missing or censored search labels")
        return Run(fixed("status") == "accepted", med("heartbeats"), med("wall_ns"),
                   fixed("prefix_status") == "accepted", med("prefix_hb"), med("decision_hb"),
                   med("grind_hb"), fixed("continued"))

    fused, always, policy = map(summarize, ("fused", "always", "policy"))
    if policy.prefix_ok != always.prefix_ok or always.prefix_ok == always.continued:
        raise ValueError("Different prefix or incomplete reference arm")
    x = ()
    if not always.prefix_ok:
        features = {tuple(r["features"][f] for f in INPUTS) for r in runs["policy"]}
        if len(features) != 1:
            raise ValueError("Unstable header features")
        x = features.pop()
        if predict(tree, x) != policy.continued:
            raise ValueError("Policy and actual decision disagree")
    if policy.accepted != (always.prefix_ok or (policy.continued and always.accepted)):
        raise ValueError("Policy changed the result of a retained search")
    return Goal(family, line, fused, always, policy, x)


def trials(folder, split, tree, policy_hash, *, single=False):
    """Require the whole split, control suite and the exact deployed policy."""
    methods = bench.SINGLE if single else bench.METHODS
    mode = "single" if single else "a3"
    action = "allowed" if single else "continued"
    meters = ("line", "repeat", "cap", "position", "heartbeats", "wall_ns", "decision_hb")
    if not single:
        meters += ("prefix_hb", "grind_hb")
    check_tree(tree)
    if bench.FEATURES[:-1] != INPUTS:
        raise ValueError("Feature order changed")
    families = {f: (h, bench.sample(f, i, n, h))
                for i, (s, f, n, h) in enumerate(bench.SOURCES) if s == split}
    if not families:
        raise ValueError("Unknown split")
    groups = {name: [] for name in families}
    for suffix in ("", "_controls"):
        path = folder / f"{mode}_{split}{suffix}.jsonl"
        for text in path.read_text().splitlines():
            r = json.loads(text)
            f = r["family"]
            if (f not in groups or r["split"] != split or r["source_sha256"] != families[f][0]
                    or r["policy_sha256"] != policy_hash or type(r[action]) is not bool
                    or any(type(r[k]) is not int for k in meters)
                    or any(type(v) is not int for v in r["features"].values())
                    or (r["line"] < len(bench.CONTROLS)) != bool(suffix)):
                raise ValueError(f"Wrong sample, meter or policy in {path} at {f}:{r['line']}")
            groups[f].append(r)
    for family, rows in groups.items():
        targets = families[family][1]
        (bench.validate_single if single else bench.validate)(targets, rows, tree)
        grouped = {t["line"]: {m: [] for m in methods} for t in targets}
        for r in rows:
            if r["line"] in grouped:
                grouped[r["line"]][r["method"]].append(r)
        for line, runs in grouped.items():
            yield family, line, runs


def read_split(folder, split, tree=None, policy_hash=None):
    if tree is None:
        tree = bench.ALWAYS
        policy_hash = sha256(json.dumps(tree).encode()).hexdigest()
    return [aggregate(family, line, runs, tree)
            for family, line, runs in trials(folder, split, tree, policy_hash)]


def pack(model):
    return (json.dumps(model) + "\n").encode()


def freeze(data):
    train_goals, val_goals = (read_split(data, split) for split in ("train", "val"))
    samples = [[g.point() for g in rows if g.x] for rows in (train_goals, val_goals)]
    candidates, chosen = train(*samples)
    model = candidates[chosen]["nodes"]
    # Smallest whole configured heartbeat cap retaining all observed successes.
    times = [g.fused.work for g in train_goals + val_goals if g.fused.accepted]
    cutoff = (max(times, default=0) + 999) // 1000
    files = [data / f"a3_{s}{suffix}.jsonl" for s in ("train", "val")
             for suffix in ("", "_controls")]
    stats = {s: dict(goals=len(goals), prefixes_failed=len(points),
                     grind_successes=sum(p.success for p in points))
             for s, goals, points in zip(("train", "val"), (train_goals, val_goals),
                                         samples, strict=True)}
    return model, dict(sources={p.name: digest(p) for p in files}, features=list(INPUTS),
                       data=stats, candidates=candidates, chosen=chosen, fused_cutoff=cutoff,
                       policy_sha256=sha256(pack(model)).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path, help="directory of train and val trials and controls")
    parser.add_argument("--out", type=Path, required=True, help="new policy directory")
    args = parser.parse_args()
    model, report = freeze(args.data)
    args.out.mkdir(parents=True, exist_ok=False)
    (args.out / "policy.json").write_bytes(pack(model))
    (args.out / "selection.json").write_text(json.dumps(report, indent=2) + "\n")
    print(report["data"])
    print(report["candidates"][report["chosen"]])
    print("Frozen", report["policy_sha256"], "cutoff", report["fused_cutoff"])


if __name__ == "__main__":
    main()
