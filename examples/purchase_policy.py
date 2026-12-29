"""Forecast the signed gain of each available action on a new block."""
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
import re

if __package__:
    from . import residual_benchmark as b, stop_policy
else:
    import residual_benchmark as b
    import stop_policy

PRICE = 1000
GRID = (0, 100, 209, 500, 655, PRICE, 5000)
LIMIT = (0, 22, 46)
FEATURES = (*(f"offer_{k}" for k in stop_policy.INPUTS), "candidates",
            *(f"request_{k}" for k in stop_policy.INPUTS), "request_index",
            "shared_words", "request_words")


def observe(offer, request, count=1, index=1):
    """Anonymous character counts. Words are distinct runs of at least two ASCII letters or _."""
    def words(header):
        return set(re.findall(r"[a-zA-Z_]{2,}", header))
    x, y = words(offer), words(request)
    return [*b.statement_features(offer, count), *b.statement_features(request, index),
            len(x & y), len(y)]


def validate(model, menu):
    scope, nodes = model["scope"], model["nodes"]
    b.require(b.nat(scope) and scope < len(LIMIT) and 1 <= len(nodes) <= 63, "Invalid policy")
    seen = {0}
    for i, row in enumerate(nodes):
        b.require(i in seen and len(row) == 4 and all(map(b.nat, row)), "Invalid node")
        j, cut, left, right = row
        if left == right:
            b.require(j == cut == 0 and left in menu, "Invalid action")
        else:
            b.require(j < LIMIT[scope] and all(i < k < len(nodes) and k not in seen
                                             for k in (left, right)), "Invalid split")
            seen.update((left, right))


def choose(model, x):
    i = 0
    for _ in model["nodes"]:
        j, cut, a, c = model["nodes"][i]
        if a == c:
            return a, i
        i = a if x[j] <= cut else c
    raise ValueError("Tree cycle")


def utility(arm, prize=PRICE):
    return 1000 * prize * len(arm["accepted"]) - arm["work"]


@dataclass(frozen=True)
class Point:
    family: str
    group: str
    x: tuple
    gain: tuple


def points(rows, arms, which="first", prize=PRICE):
    """Gains are signed net utilities relative to passing on the same block."""
    data = []
    for row in rows:
        if row[which] is None:
            continue
        base = utility(row["arms"]["pass"], prize)
        data.append(Point(row["family"], row["group"], tuple(row[which]),
                          tuple(utility(row["arms"][a], prize)-base for a in arms)))
    return data


def encode(tree):
    nodes = []

    def push(t):
        place = len(nodes)
        nodes.append(None)
        if isinstance(t, int):
            nodes[place] = [0, 0, t, t]
        else:
            j, cut, left, right = t
            nodes[place] = [j, cut, push(left), push(right)]
        return place

    push(tree)
    scope = max((1 if j < LIMIT[1] else 2 for j, _, a, c in nodes if a != c), default=0)
    return dict(nodes=nodes, scope=scope)


class Trainer:
    """Exact optimization over trees of depth ≤2 on finitely many observed cuts.

    There is no additive cost for a split in fitting. The observation scope
    and depth are selected on other groups. A leaf needs min_groups distinct
    training groups. For a small development set a constant is always feasible.
    """

    def __init__(self, data):
        b.require(data and len({p.family for p in data}) == len(data), "Need distinct blocks")
        width = len(data[0].gain)
        b.require(width and all(len(p.x) == len(FEATURES) and all(map(b.nat, p.x))
                              and len(p.gain) == width for p in data), "Bad fitting data")
        self.data = data
        self.width = width
        self.full = (1 << len(data))-1
        bits = {k: 1 << i for i, k in enumerate(sorted({p.group for p in data}))}
        self.groups = [bits[p.group] for p in data]
        self.cuts = []
        seen = set()
        for j in range(len(FEATURES)):
            for cut in sorted({p.x[j] for p in data})[:-1]:
                mask = sum(1 << i for i, p in enumerate(data) if p.x[j] <= cut)
                if mask not in seen and (self.full ^ mask) not in seen:
                    self.cuts.append((j, cut, mask))
                    seen.add(mask)
        self.memo = {}

    def stats(self, mask):
        if mask not in self.memo:
            total, groups = [0] * self.width, 0
            rest = mask
            while rest:
                bit = rest & -rest
                rest ^= bit
                i = bit.bit_length()-1
                groups |= self.groups[i]
                for a, g in enumerate(self.data[i].gain):
                    total[a] += g
            self.memo[mask] = (groups.bit_count(), tuple(total))
        return self.memo[mask]

    def fit(self, menu, scope, depth, min_groups):
        b.require(menu and len(set(menu)) == len(menu) and 0 <= min(menu) <= max(menu) < self.width
                  and scope in (0, 1, 2) and depth in (0, 1, 2) and min_groups > 0,
                  "Invalid fitting parameters")
        cuts = [(j, t, subset) for j, t, subset in self.cuts if j < LIMIT[scope]]

        @cache
        def solve(mask, d):
            count, total = self.stats(mask)
            a = max(menu, key=total.__getitem__)
            best = (total[a], 0, a)
            if not d or count < min_groups or mask.bit_count() < 2*min_groups:
                return best
            for j, t, subset in cuts:
                lo, hi = mask & subset, mask & ~subset
                if min(lo.bit_count(), hi.bit_count()) < min_groups:
                    continue
                if min(self.stats(lo)[0], self.stats(hi)[0]) < min_groups:
                    continue
                v, i, left = solve(lo, d-1)
                w, k, right = solve(hi, d-1)
                if (v+w, i+k-1) > best[:2]:
                    best = v+w, i+k-1, (j, t, left, right)
            return best

        score, _, tree = solve(self.full, depth)
        model = encode(tree)
        validate(model, menu)
        b.require(score == reward(model, self.data), "Training score mismatch")
        return model


def reward(model, data):
    return sum(p.gain[choose(model, p.x)[0]] for p in data)


def cells(model, data):
    """A leaf contains a conditional mean vector, including unchosen actions."""
    stats = {}
    for p in data:
        act, leaf = choose(model, p.x)
        row = stats.setdefault(str(leaf), dict(action=act, members=[], sums=[0]*len(p.gain)))
        row["members"].append(p.family)
        row["sums"] = [a+c for a, c in zip(row["sums"], p.gain, strict=True)]
    return stats


def select(trainer, valid, menu, support=(5, 10)):
    """Hold out whole groups for selection. Evaluation outcomes stay unopened."""
    b.require(valid and not {x.group for x in trainer.data} & {x.group for x in valid},
              "Need distinct development and selection groups")
    candidates = []
    specs = [(0, 0, 1)] + [(s, d, k) for s in (1, 2) for d in (1, 2) for k in support]
    for s, d, k in specs:
        m = trainer.fit(menu, s, d, k)
        if any(x["model"] == m for x in candidates):
            continue
        candidates.append(dict(scope=s, depth=d, minimum=k, model=m,
                               train=reward(m, trainer.data), val=reward(m, valid)))
    chosen = max(range(len(candidates)),
                 key=lambda i: (candidates[i]["val"], -candidates[i]["model"]["scope"],
                                -len(candidates[i]["model"]["nodes"])))
    m = candidates[chosen]["model"]
    table = cells(m, trainer.data)
    b.require(all(row["action"] == max(menu, key=row["sums"].__getitem__) for row in table.values()),
              "Nonoptimal training choice")
    return dict(menu=list(menu), candidates=candidates, chosen=chosen, cells=table, model=m)


def fit(rows, arms, names, menus):
    """Fit on one split, select complexity on another, never refit after selection."""
    b.require({r["split"] for r in rows} == {"train", "val"}, "Test labels in fitting")
    result = {}
    for which in ("first", "gate"):
        train, val = (points([r for r in rows if r["split"] == s], arms, which)
                      for s in ("train", "val"))
        trainer = Trainer(train)
        for name, menu in zip(names, menus, strict=True):
            if (name == "gate") == (which == "gate"):
                result[name] = select(trainer, val, menu)
    return result


def transfer(fitted, test):
    """Check the exact regret identity of AcquisitionTransfer for each observed leaf.

    The prediction and the deployment conditional mean use *the same* reference
    utility. A shift common to every action in a cell cancels. Costs and gains
    here are whole-block raw heartbeats, summed over the test sample.
    """
    menu = fitted["menu"]
    prior = fitted["cells"]
    current = cells(fitted["model"], test)
    result = {}
    sums = dict(regret=0, realized=0, hindsight=0, bound=Fraction(0))
    for leaf, d in current.items():
        b.require(leaf in prior, "No training support for a deployed action")
        n, m = len(d["members"]), len(prior[leaf]["members"])
        best = max(menu, key=d["sums"].__getitem__)
        choice = d["action"]
        actual = [Fraction(a, n) for a in d["sums"]]
        pred = [Fraction(a, m) for a in prior[leaf]["sums"]]
        errors = [actual[a]-pred[a] for a in range(len(pred))]
        margin = pred[choice]-pred[best]
        regret = d["sums"][best] - d["sums"][choice]
        radius = max(errors[a] for a in menu)-min(errors[a] for a in menu)
        b.require(margin >= 0 and regret == n * (errors[best]-errors[choice]-margin)
                  and 0 <= regret <= n*radius, "Regret identity or bound failed")
        if len(menu) == 2:
            i, j = menu
            h, k = pred[j]-pred[i], actual[j]-actual[i]
            b.require(regret == (abs(n*k) if (h > 0) != (k > 0) else 0)
                      and radius == abs(k-h), "Purchase threshold disagreement")
        sums["regret"] += regret
        sums["hindsight"] += d["sums"][best]
        sums["realized"] += d["sums"][choice]
        sums["bound"] += n*radius
        result[leaf] = dict(d, train_count=m, best=best, predicted=list(map(str, pred)),
                            actual=list(map(str, actual)), regret=regret,
                            spread=str(radius), margin_vs_best=str(margin))
    sums["bound"] = str(sums["bound"])
    b.require(sums["regret"] == sums["hindsight"] - sums["realized"], "Bad total regret")
    return dict(**sums, leaves=result, unseen_on_test=sorted(prior.keys()-current.keys()))
