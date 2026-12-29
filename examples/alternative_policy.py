"""Learn when to look up a definition or buy a lemma, sharing both setup fees.

The two resources are substitutes on any one request, but may both be
used within a file. Optimize one action per cheap signal and certify its
value by allocating each kind of setup separately. All costs are in raw
heartbeats. Training and explanatory simulations use command medians.
"""
from dataclasses import dataclass

if __package__:
    from . import activation_policy as act
else:
    import activation_policy as act

b, p = act.b, act.ex.p
PRICE = 1000*p.policy.PRICE
WIDTH = 16
FIXED = ("direct", "expand", "buy")
TRAINED = ("joint", "lookup", "purchase")
LIVE = (*TRAINED, "replace", "shared")


def table_value(table, actions):
    """Gross is relative to Direct. Each action has its own incidence bill."""
    value = 0
    for k, kind in enumerate(FIXED[1:], 1):
        selected = {s for s, a in enumerate(actions) if a == k}
        value += sum(table[kind][s] for s in selected)
        value -= sum(c for c, row in zip(table[kind+"_cost"], table["seen"], strict=True)
                     if not selected.isdisjoint(row))
    return value


def restrict(source, name, tie):
    """Assign zero gross to an unavailable action, which Direct dominates.

    To break ties, first minimize the number of active labels, then the
    base-three action vector. Scaling by (width+1)*3^width preserves any
    strict difference in the original integer objective.
    """
    width = len(source["buy"])
    unit = 3**width
    scale = (width+1)*unit if tie else 1
    table = dict(seen=source["seen"])
    for i, key in enumerate(FIXED[1:], 1):
        penalty = [unit+i*3**j for j in reversed(range(width))] if tie else [0]*width
        available = name in ("joint", TRAINED[i])
        table[key] = [(scale*g if available else 0)-d
                      for g, d in zip(source[key], penalty, strict=True)]
        table[key+"_cost"] = [c*scale for c in source[key+"_cost"]]
    return table


def certify(table, actions, allocations):
    residual = []
    width = len(actions)
    b.require(len(allocations) == 2 and width == len(table["buy"]) > 0 and
              all(b.nat(i) and i < 3 for i in actions), "Invalid purchase table")
    for kind, matrix in zip(FIXED[1:], allocations, strict=True):
        gross = list(table[kind])
        for row, seen, cost in zip(matrix, table["seen"], table[kind+"_cost"], strict=True):
            b.require(len(row) == width and all(b.nat(x) and (not x or j in seen)
                                               for j, x in enumerate(row))
                      and sum(row) <= cost, "Infeasible resource allocation")
            gross = [g-x for g, x in zip(gross, row, strict=True)]
        residual.append(gross)
    upper = sum(max(0, x, y) for x, y in zip(*residual, strict=True))
    b.require(upper == table_value(table, actions), "Unmatched alternative bounds")
    return upper


def cut(table):
    """Reduce to the existing shared-setup optimizer.

    By default use Expand on every positive-gross signal. There are two
    ways to change it. Saving a file's lookup fee gives up expansion on
    all its signals. Choosing Buy on a signal gives up expansion there
    and incurs that signal's file fees. Giving up a signal is paid once
    however many changes require it. Each flow on the resulting graph
    allocates either an original lookup or an original purchase fee.
    """
    seen = table["seen"]
    n, width = len(seen), len(table["buy"])
    expand = [max(0, g) for g in table["expand"]]
    incidence = [[i for i, mask in enumerate(seen) if s in mask]+[n+s]
                 for s in range(width)] + [[n+s for s in mask] for mask in seen]
    data = dict(gross=table["expand_cost"]+table["buy"],
                cost=expand+table["buy_cost"], seen=incidence)
    opt = act.optimal(data)
    chosen, flow = set(opt["active"]), opt["allocation"]
    actions = [2 if n+s in chosen else
               1 if expand[s] and chosen.isdisjoint(incidence[s]) else 0
               for s in range(width)]
    lookup = [[flow[s][i] for s in range(width)] for i in range(n)]
    purchase = [row[n:] for row in flow[width:]]
    value = certify(table, actions, [lookup, purchase])
    b.require(value == opt["reward"]+sum(expand)-sum(table["expand_cost"]),
              "Wrong reduction to shared costs")
    return actions, [lookup, purchase]


def optimum(source, name="joint"):
    b.require(name in TRAINED, "Unknown family of actions")
    plain, scaled = (restrict(source, name, tie) for tie in (False, True))
    actions, tie = cut(scaled)
    _, proof = cut(plain)
    value = certify(plain, actions, proof)
    ranked = certify(scaled, actions, tie)
    b.require((name == "joint" or set(actions) <= {0, TRAINED.index(name)})
              and value == table_value(source, actions), "Unavailable action")
    return dict(actions=actions, value=value, ranked=ranked, proof=proof, tie=tie)


@dataclass(frozen=True)
class Request:
    line: int
    label: int
    solved: tuple
    work: tuple
    cited: bool

    def extra(self, action):
        return int(self.solved[action]) - int(self.solved[0])

    def gain(self, action):
        return PRICE*self.extra(action) - self.work[action]+self.work[0]


@dataclass(frozen=True)
class File:
    family: str
    hint: str | None
    lookup: int
    setup: int
    requests: tuple


def panel(files):
    costs, fees, seen = [], [], []
    gains = [[0]*WIDTH for _ in FIXED]
    b.require(files and len({x.family for x in files}) == len(files), "Missing or repeated file")
    for x in files:
        b.require(x.requests and b.nat(x.lookup) and b.nat(x.setup), "Invalid resource fee")
        costs.append(x.lookup)
        fees.append(x.setup)
        seen.append(sorted({q.label for q in x.requests}))
        for q in x.requests:
            b.require(b.nat(q.label) and q.label < WIDTH and len(q.work) == len(q.solved) == 3
                      and all(b.nat(t) for t in q.work) and all(type(z) is bool for z in q.solved)
                      and (not q.cited or q.solved[2]), "Invalid alternative bill")
            for i in (1, 2):
                gains[i][q.label] += q.gain(i)
    return dict(expand=gains[1], buy=gains[2], expand_cost=costs, buy_cost=fees, seen=seen)


def fit(files):
    table = panel(files)
    return dict(table=table, **{name: optimum(table, name) for name in TRAINED})


def policies(fitted, shared):
    joint = fitted["joint"]["actions"]
    return [*[fitted[k]["actions"] for k in TRAINED],
            [1 if a else 0 for a in joint],
            [2 if j in shared else 0 for j in range(WIDTH)]]


def simulate(files, actions):
    """Hold requests fixed. Pay each activated resource once per file."""
    details = {}
    for x in files:
        choices = [actions[q.label] for q in x.requests]
        lookup = x.lookup if 1 in choices else 0
        setup = x.setup if 2 in choices else 0
        gain = sum(q.gain(i) for i, q in zip(choices, x.requests, strict=True))
        extra = [q.extra(i) for i, q in zip(choices, x.requests, strict=True)]
        details[x.family] = dict(actions=choices, net=gain-lookup-setup, added=extra.count(1),
                                 lost=extra.count(-1), setup=setup, lookup=lookup)
    totals = {k: sum(z[k] for z in details.values()) for k in ("net", "added", "lost", "setup", "lookup")}
    b.require(totals["net"] == table_value(panel(files), actions), "Different activation totals")
    return dict(totals, files=details)
