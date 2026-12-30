"""C1. Choose a fixed time to buy a supplied proof before drawing a file.

Uniform over files. A prize is paid per accepted later goal. Each policy
adds measured median raw heartbeats including misses. This counterfactual
assumes no carry-over beyond the helper, unchanged bills after waiting, and
no cost of discovering the supplied proof. A wait of k runs U→D for k goals,
then pays setup once if another goal arrives and runs H→U→D from then on.
Never means U→D throughout, equivalent to waiting the longest file length.
Direct runs D alone. Choices cannot use file or goal identity or outcomes.

Grid keys are configured heartbeats per proof. Prices within reports and
all costs are raw heartbeats. Rational outputs use exact fraction strings.
Ties prefer no purchase, then lower total work, then later purchase, with
never preferred to direct on a complete tie.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

PRICES = (0, 100, 209, 500, 1000, 5000)
FREE = ("never", "direct")


@dataclass
class Result:
    solved: set[tuple[str, int]]
    raw: int = 0
    setup: int = 0
    buys: int = 0

    def net(self, price):
        return price * len(self.solved) - self.raw


def _check(blocks):
    if not blocks or len({b["family"] for b in blocks}) != len(blocks):
        raise ValueError("Need nonempty, distinct files")
    for b in blocks:
        if not b["goals"] or type(b["setup"]) is not int or b["setup"] < 0:
            raise ValueError("Invalid block or setup")
        prev = 0
        for g in b["goals"]:
            if type(g["line"]) is not int or g["line"] <= prev:
                raise ValueError("Goals must follow source order")
            prev = g["line"]
            for route in ("direct", "unbought", "full"):
                accepted, raw = g[route]
                if type(accepted) is not bool or type(raw) is not int or raw < 0:
                    raise ValueError("Expected a Boolean and a nonnegative raw bill")


def _run(blocks, action):
    wait = None if action in FREE else int(action.removeprefix("wait_"))
    result = Result(set())
    for b in blocks:
        route = "direct" if action == "direct" else "unbought"
        for i, goal in enumerate(b["goals"]):
            if i == wait:
                route = "full"
                result.setup += b["setup"]
                result.buys += 1
            accepted, work = goal[route]
            result.raw += work
            if accepted:
                result.solved.add((b["family"], goal["line"]))
    result.raw += result.setup
    return result


def _table(blocks):
    _check(blocks)
    longest = max(len(b["goals"]) for b in blocks)
    actions = [*FREE, *(f"wait_{i}" for i in reversed(range(longest)))]
    return {a: _run(blocks, a) for a in actions}


def _best(table, price, *, free=False):
    # max keeps insertion order on ties. Later waits come first.
    return max(FREE if free else table, key=lambda a: (
        table[a].net(price), a in FREE, -table[a].raw))


def _ratio(n, d):
    return str(Fraction(n, d)) if d else None


def _compare(r, baseline):
    extra = len(r.solved) - len(baseline.solved)
    cost = r.raw - baseline.raw
    return dict(extra=extra, extra_raw_hb=cost, tie_raw_hb=_ratio(cost, extra),
                gained=[list(x) for x in sorted(r.solved - baseline.solved)],
                lost=[list(x) for x in sorted(baseline.solved - r.solved)])


def _frontier(table):
    """Only intersections that attain the best fixed value at nonnegative prices."""
    prices = {Fraction(0)}
    for r, s in combinations(table.values(), 2):
        extra = len(r.solved) - len(s.solved)
        if extra:
            price = Fraction(r.raw - s.raw, extra)
            if price > 0 and r.net(price) == s.net(price) == table[_best(table, price)].net(price):
                prices.add(price)
    pts = sorted(prices)
    return [dict(price_raw_hb=str(p), at=_best(table, p), above=_best(table, (p+q)/2))
            for p, q in zip(pts, [*pts[1:], pts[-1]+1])]


def _headroom(r, baseline, price, n):
    """Signed gross setup ceiling and spare discovery budget after setup.

    The per-buy limit is a constant additional fee charged exactly when a
    purchase occurs. Negative means a subsidy would be needed to tie.
    """
    gain = r.net(price) - baseline.net(price)
    return dict(advantage_per_file=_ratio(gain, n),
                setup_ceiling_per_file=_ratio(gain + r.setup, n) if r.buys else None,
                discovery_per_buy=_ratio(gain, r.buys))


def _summary(r, table, n):
    return dict(solved=len(r.solved), total_raw_hb=r.raw, setup_raw_hb=r.setup, buys=r.buys,
                expected_proofs=_ratio(len(r.solved), n), expected_raw_hb=_ratio(r.raw, n),
                expected_setup_raw_hb=_ratio(r.setup, n),
                vs_never=_compare(r, table["never"]), vs_direct=_compare(r, table["direct"]))


def analyze(blocks):
    """Descriptive values and thresholds on this sample. No transfer choice here."""
    table = _table(blocks)
    n = len(blocks)
    grid = {}
    for p in PRICES:
        raw = 1000 * p
        free = _best(table, raw, free=True)
        grid[str(p)] = dict(
            best=_best(table, raw), best_free=free,
            expected_net={a: _ratio(r.net(raw), n) for a, r in table.items()},
            vs_best_free={a: _headroom(r, table[free], raw, n) for a, r in table.items()})
    return dict(files=n, goals=sum(len(b["goals"]) for b in blocks),
                never_wait=len(table) - len(FREE), frontier=_frontier(table), grid=grid,
                actions={a: _summary(r, table, n) for a, r in table.items()})


def transfer(train, test):
    """Freeze policy and no-buy comparator on train, then score both on test."""
    table = _table(train)
    choices = [(p, _best(table, 1000*p), _best(table, 1000*p, free=True)) for p in PRICES]
    _check(test)
    if {b["family"] for b in train} & {b["family"] for b in test}:
        raise ValueError("Files shared between train and test")
    n = len(test)
    grid = {}
    for p, policy, comparator in choices:
        r, free = _run(test, policy), _run(test, comparator)
        grid[str(p)] = dict(
            policy=policy, comparator=comparator, solved=len(r.solved), total_raw_hb=r.raw,
            buys=r.buys, expected_net=_ratio(r.net(1000*p), n),
            vs_comparator=_compare(r, free), **_headroom(r, free, 1000*p, n))
    return grid
