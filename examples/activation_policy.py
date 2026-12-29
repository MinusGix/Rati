"""Learn a reusable-lemma trigger. One setup is shared across every activation in a block."""
from collections import deque
from dataclasses import dataclass
import json
import re
from statistics import median

if __package__:
    from . import purchase_experiment as ex
else:
    import purchase_experiment as ex

b = ex.b
WIDTHS = (1, 4, 16, 64)
OPERATORS = "∈∉∪∩⊔⊓∅≤<≠∣•^+-*/∑∏↑↓01⊤⊥×∘⊕∼↦"
TOKENS = re.compile("[a-zA-Z_]{2,}|[" + re.escape(OPERATORS) + "]")


def lhs(header):
    """A literal prefix proxy, deliberately independent of the Lean environment."""
    depth, start = 0, 0
    for i, c in enumerate(header):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth = max(depth-1, 0)
        elif c == ":" and depth == 0:
            start = i+1
            break
    return header[start:].split(" = ", 1)[0].split(" ↔ ", 1)[0]


def signal(scope, offer, request, index):
    if scope == 0:
        return 0
    words = set(TOKENS.findall(lhs(offer)))
    hits = len(words.intersection(TOKENS.findall(request)))
    j = 0 if not words else 1 if hits == 0 else 3 if hits == len(words) else 2
    if scope >= 2:
        j += 4*("↔" in offer) + 8*(len(request) > len(offer))
    if scope >= 3:
        j += 16*(index <= 2) + 32*("↔" in request)
    return j


@dataclass(frozen=True)
class Block:
    family: str
    group: str
    split: str
    setup: int
    gains: tuple
    signals: tuple


def extract(root, case):
    """Counterfactual command costs and outcomes, prior to the inspection fee."""
    b.require(case["split"] in ("train", "val"), "Test case entered trigger fitting")
    phase = "anchors" if case["prior"] else "dev"
    path = root / phase / case["family"].replace("/", ".")
    plan = case["plan"]
    verified, _ = ex.p.read_block(path, plan, ())
    rows = [json.loads(s) for s in (path / "trials.jsonl").read_text().splitlines()][:-1]
    goals = plan["goals"]
    commands = {}
    for index in range(1, len(goals)):
        for action, name in ((0, "direct"), (2, "buy")):
            costs = [r["primary"]["work"] for r in rows
                     if r["arm"] == action and r["index"] == index]
            ok = index in verified[name]["accepted"]
            commands[index, name] = 1000 * ex.policy.PRICE * ok - round(median(costs))
    gains = tuple(commands[i, "buy"]-commands[i, "direct"] for i in range(1, len(goals)))
    signals = tuple(tuple(signal(k, goals[0]["header"], g["header"], i)
                          for i, g in enumerate(goals[1:], 1)) for k in range(len(WIDTHS)))
    return Block(case["family"], case["group"], case["split"], verified["buy"]["setup"],
                 gains, signals)


def panel(data, scope):
    """Aggregate gross gains by signal. Only the incidence of a signal incurs a setup bill."""
    width = WIDTHS[scope]
    gross, per_use = [0] * width, [0] * width
    seen, cost = [], []
    b.require(data and len({r.family for r in data}) == len(data), "Missing or repeated block")
    for r in data:
        labels = r.signals[scope]
        b.require(labels and b.nat(r.setup) and all(b.nat(j) and j < width for j in labels),
                  "Invalid trigger labels")
        seen.append(sorted(set(labels)))
        cost.append(r.setup)
        for j, g in zip(labels, r.gains, strict=True):
            gross[j] += g
            per_use[j] += r.setup
    return dict(gross=gross, seen=seen, cost=cost, per_use=per_use)


def value(table, active):
    return sum(table["gross"][s] for s in active) - sum(
        c for c, mask in zip(table["cost"], table["seen"], strict=True)
        if not set(active).isdisjoint(mask))


def certify(table, active, allocation):
    """Weak duality plus equality. The Lean checker verifies the same inequalities."""
    gross, costs = table["gross"], table["cost"]
    b.require(sorted(set(active)) == active and all(b.nat(s) and s < len(gross) for s in active),
              "Bad trigger set")
    residual = list(gross)
    for row, seen, cost in zip(allocation, table["seen"], costs, strict=True):
        b.require(len(row) == len(residual) and all(b.nat(x) for x in row) and
                  all(x == 0 or s in seen for s, x in enumerate(row)) and sum(row) <= cost,
                  "Infeasible cost allocation")
        residual = [a-x for a, x in zip(residual, row, strict=True)]
    upper = sum(max(0, a) for a in residual)
    b.require(upper == value(table, active), "Nonoptimal activation set")
    return upper


def optimal(table):
    """A finite min cut. Selecting a signal forces paying every incident block.

    Positive signal weights come from a source. Edges to blocks have more
    capacity than any optimum needs. Block-to-sink edges carry setup fees.
    Residual reachability chooses the smallest optimum, passing on ties.
    """
    gross, seen, cost = table["gross"], table["seen"], table["cost"]
    width = len(gross)
    source, sink = width+len(cost), width+len(cost)+1
    arcs = [{} for _ in range(sink+1)]

    def edge(i, j, weight):
        arcs[i][j] = weight
        arcs[j][i] = 0

    limit = 1+sum(max(0, a) for a in gross)
    for s, a in enumerate(gross):
        if a > 0:
            edge(source, s, a)
    for i, (mask, fee) in enumerate(zip(seen, cost, strict=True)):
        for s in mask:
            edge(s, width+i, limit)
        edge(width+i, sink, fee)

    while True:
        queue = deque([source])
        parent = {source: source}
        while queue and sink not in parent:
            i = queue.popleft()
            for j, capacity in arcs[i].items():
                if capacity and j not in parent:
                    parent[j] = i
                    queue.append(j)
        if sink not in parent:
            break
        path = []
        j = sink
        while j != source:
            path.append((parent[j], j))
            j = parent[j]
        more = min(arcs[a][z] for a, z in path)
        for a, z in path:
            arcs[a][z] -= more
            arcs[z][a] += more

    active = [s for s in range(width) if s in parent]
    allocation = [[arcs[width+i].get(s, 0) for s in range(width)] for i in range(len(cost))]
    reward = certify(table, active, allocation)
    return dict(active=active, allocation=allocation, reward=reward)


def fit(data):
    b.require({r.split for r in data} == {"train", "val"}, "Wrong development splits")
    train, val = ([r for r in data if r.split == k] for k in ("train", "val"))
    b.require({r.group for r in train}.isdisjoint(r.group for r in val), "Shared groups")
    candidates = []
    for scope in range(len(WIDTHS)):
        table = panel(train, scope)
        shared = optimal(table)
        fresh = [s for s, g in enumerate(table["gross"]) if g > table["per_use"][s]]
        sunk = [s for s, g in enumerate(table["gross"]) if g > 0]
        active = shared["active"]
        b.require(set(fresh) <= set(active) <= set(sunk), "Nested trigger sets violated")
        models = dict(scope=scope, shared=active, repeated=fresh, sunk=sunk)
        v = panel(val, scope)
        validation = {k: value(v, models[k]) for k in ("shared", "repeated", "sunk")}
        candidates.append(dict(table=table, certificate=shared, model=models, val=validation))
    selected = max(range(len(candidates)), key=lambda i: candidates[i]["val"]["shared"])
    return dict(candidates=candidates, selected=selected, model=candidates[selected]["model"],
                train=[r.family for r in train], val=[r.family for r in val])


def validate(model):
    k = model["scope"]
    b.require(b.nat(k) and k < len(WIDTHS), "Bad vocabulary")
    for name in ("shared", "repeated", "sunk"):
        ids = model[name]
        b.require(sorted(set(ids)) == ids and all(b.nat(i) and i < WIDTHS[k] for i in ids),
                  "Bad signal set")
    b.require(set(model["repeated"]) <= set(model["shared"]) <= set(model["sunk"]),
              "Unnested signal sets")
