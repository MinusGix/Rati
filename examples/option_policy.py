"""Learn the value of owning a helper conditional on the history of signals.

Payoffs are totals over all training paths with the same observable prefix.
Terminating paths have no children. Setup on continuing paths therefore never
exceeds setup over all paths at the prefix. An unknown prefix stays unknown.
"""
if __package__:
    from . import activation_policy as ap
else:
    import activation_policy as ap

b = ap.b
ARMS = ("option", "myopic", "pooled", "shadow")


def blank(width):
    return dict(next=[1]*width, acquireNow=False, myopic=False, reuse=False)


def validate(model):
    """Check every transition and the nesting implied by consistent fees."""
    fallback = model["pooled"]
    ap.validate(fallback)
    width = ap.WIDTHS[fallback["scope"]]
    nodes = model["nodes"]
    b.require(len(nodes) > 2 and nodes[1] == blank(width), "Missing or invalid fallback")
    counts = [0]*len(nodes)
    for i, row in enumerate(nodes):
        flags = [row[k] for k in ("myopic", "acquireNow", "reuse")]
        b.require(len(row["next"]) == width and all(type(v) is bool for v in flags)
                  and flags == sorted(flags), "Invalid ownership decisions")
        for j in row["next"]:
            b.require(b.nat(j) and (j == 1 or i < j < len(nodes)), "Invalid transition")
            counts[j] += 1
    b.require(all(n == 1 for n in counts[2:]), "Not a prefix tree")


def path(model, arm, signals):
    """Consume the stream in order. The shadow tracks a virtual purchase."""
    b.require(arm in ARMS, "Bad history plan")
    nodes, pool = model["nodes"], model["pooled"]
    cursor, owned = 0, False
    for label in signals:
        cursor = 1 if arm == "pooled" else nodes[cursor]["next"][label]
        if cursor == 1:
            take = label in pool["sunk" if owned else "repeated"]
        else:
            field = "reuse" if owned else "myopic" if arm == "myopic" else "acquireNow"
            take = nodes[cursor][field]
        yield cursor, owned, (1 if arm == "shadow" else 2) if take else 0
        owned |= take


def replay(model, data, arm):
    """Value before decision work. Requires independent potential outcomes."""
    b.require(arm != "shadow", "Pass bills are measured independently")
    reward = used = unknown = bought = 0
    for block in data:
        signals = block.signals[model["pooled"]["scope"]]
        for (cursor, owned, plan), g in zip(path(model, arm, signals), block.gains, strict=True):
            unknown += cursor == 1 and arm != "pooled"
            if plan:
                reward += g if owned else g - block.setup
                used += 1
                bought += not owned
    return dict(value=reward, active=used, bought=bought, unknown=unknown)


def fit(data, pooled):
    """One backward pass. Never charge setup twice on any path."""
    ap.validate(pooled)
    scope = pooled["scope"]
    b.require(data and all(t.split == "train" for t in data), "Only training histories may be fit")
    base = ap.panel(data, scope)
    width = len(base["gross"])
    nodes = [blank(width), blank(width)]
    ledger = [None, None]
    for block in data:
        j = 0
        for label, gain in zip(block.signals[scope], block.gains, strict=True):
            edges = nodes[j]["next"]
            if edges[label] == 1:
                edges[label] = len(nodes)
                nodes.append(blank(width))
                ledger.append(dict(signal=label, n=0, gross=0, cost=0))
            j = edges[label]
            ledger[j]["n"] += 1
            ledger[j]["gross"] += gain
            ledger[j]["cost"] += block.setup

    def children(j):
        return [ledger[k] for k in nodes[j]["next"] if k != 1]

    for j in range(len(nodes)-1, 1, -1):
        row = ledger[j]
        gross, cost = row["gross"], row["cost"]
        future = children(j)
        u = sum(r["unowned"] for r in future)
        p = sum(r["owned"] for r in future)
        credit = p-u
        paid = max(0, gross)+p
        fresh = max(u, gross-cost+p)
        b.require(0 <= credit <= sum(r["cost"] for r in future) <= cost
                  and paid-fresh == min(cost, max(gross, 0)+credit), "Invalid option price")
        nodes[j].update(acquireNow=gross+credit > cost, myopic=gross > cost, reuse=gross > 0)
        row.update(owned=paid, unowned=fresh, credit=credit)
    model = dict(nodes=nodes, pooled=pooled)
    validate(model)
    benchmark = {a: replay(model, data, a) for a in ARMS[:-1]}
    optimum = sum(r["unowned"] for r in children(0))
    b.require(benchmark["option"]["value"] == optimum >= ap.value(base, pooled["shared"])
              and all(r["value"] <= optimum for r in benchmark.values()),
              "Policy does not achieve the optimal training bill")
    paths = [dict(labels=list(t.signals[scope]), gains=list(t.gains), setup=t.setup) for t in data]
    return dict(model=model, ledger=ledger, replay=benchmark, optimum=optimum, paths=paths)
