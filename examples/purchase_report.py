"""Ex post comparisons. Every model is already frozen before this module is needed."""
from collections import Counter
from fractions import Fraction

if __package__:
    from . import purchase_benchmark as p
else:
    import purchase_benchmark as p

b, policy = p.b, p.policy


def score(rows, name, price=policy.PRICE):
    return sum(policy.utility(r["arms"][name], price) for r in rows)


def paired(rows, name, baseline):
    """Compute the identity-level contrast and a conservative rotation sensitivity range."""
    def identities(arm):
        return {(r["family"], r["lines"][j-1]) for r in rows for j in r["arms"][arm]["accepted"]}

    actual, ref = identities(name), identities(baseline)
    contrasts = [(r["arms"][baseline]["trials"], r["arms"][name]["trials"]) for r in rows]
    diff = len(actual)-len(ref)
    reward = 1000 * policy.PRICE * diff
    net = score(rows, name)-score(rows, baseline)
    gains = [policy.utility(r["arms"][name])-policy.utility(r["arms"][baseline]) for r in rows]
    b.require(net == sum(gains), "Block accounting changed")
    return dict(added=sorted(actual-ref), lost=sorted(ref-actual), extra=diff,
                net=net, saved=net-reward, wins=sum(x > 0 for x in gains),
                losses=sum(x < 0 for x in gains),
                worst=reward+sum(min(a)-max(c) for a, c in contrasts),
                best=reward+sum(max(a)-min(c) for a, c in contrasts))


def totals(rows, name, fixed):
    arms = [r["arms"][name] for r in rows]
    if "active" in arms[0]:
        use = sum(len(a["active"]) for a in arms)
        actions = {"pass" if name in ("matched", "shadow") else "buy": use,
                   "direct": sum(len(a["primary"]) for a in arms)-use}
    else:
        actions = dict(Counter(fixed[a["action"]] for a in arms))
    data = dict(solved=sum(len(a["accepted"]) for a in arms),
                used=sum(len(a["used"]) for a in arms),
                actions=actions,
                paid=sum(a["setup"] > 0 for a in arms),
                gain_vs_direct=paired(rows, name, "direct"))
    if "pass" in rows[0]["arms"]:
        data["gain_vs_pass"] = paired(rows, name, "pass")
    for k in ("work", "fee", "setup", "scan", "lookup", "failed", "search"):
        if k in arms[0]:
            data[k] = sum(a[k] for a in arms)
    if "bought" in arms[0]:
        data.update(old=sum(len(a["old"]) for a in arms),
                    attempts=sum(len(a["tried"]) for a in arms),
                    bought=sum(len(a["bought"]) for a in arms),
                    retrieved=sum(sum(n is not None for n in a["found"]) for a in arms))
    else:
        data.update(constrained=[(r["family"], attempt) for r, a in zip(rows, arms, strict=True)
                                 for attempt in a["constrained"]],
                    saw=sum(len(a["labels"]) if "labels" in a else a["decision"] is not None
                            for a in arms))
    return data


def frontier(rows, name, fixed):
    """Open inequalities against every fixed plan. The domain includes price zero."""
    a = [r["arms"][name] for r in rows]
    z = sum(len(t["accepted"]) for t in a)
    work = sum(t["work"] for t in a)
    lo, hi = None, None
    lower, upper = [], []
    equal_or_better = []
    for k in fixed:
        other = [r["arms"][k] for r in rows]
        extra = z-sum(len(t["accepted"]) for t in other)
        premium = work-sum(t["work"] for t in other)
        if not extra:
            if premium >= 0:
                equal_or_better.append(k)
            continue
        threshold = Fraction(premium, extra*1000)
        if extra > 0:
            if lo is None or threshold > lo:
                lo, lower = threshold, [k]
            elif threshold == lo:
                lower.append(k)
        else:
            if hi is None or threshold < hi:
                hi, upper = threshold, [k]
            elif threshold == hi:
                upper.append(k)
    possible = not equal_or_better and (hi is None or hi > max(0, lo or 0))
    for prize in policy.GRID:
        yes = possible and (lo is None or lo < prize) and (hi is None or prize < hi)
        b.require(yes == (score(rows, name, prize) > max(score(rows, k, prize) for k in fixed)),
                  "Threshold interval disagrees with grid")
    return dict(possible=possible, above=None if lo is None else str(lo), lower=lower,
                below=None if hi is None else str(hi), upper=upper, blocked=equal_or_better)


def best_fixed(rows, fixed, price=policy.PRICE):
    return max(fixed, key=lambda a: score(rows, a, price))


def grid(rows, fixed, live, free, price):
    """Reprice the exact same deployed choices. No new fitting or tuning."""
    values = {a: score(rows, a, price) for a in (*fixed, *live)}
    leader = max(fixed, key=values.get)

    def oracle(menu):
        return sum(max(policy.utility(r["arms"][a], price) for a in menu) for r in rows)

    base = values[leader]
    return dict(leader=leader, values=values, vs_best={a: v-base for a, v in values.items()},
                oracle=oracle(fixed), free_oracle=oracle(free))


def deletions(rows, fixed, live):
    """Re-evaluate after withholding each group, including the fixed-plan comparison."""
    groups = sorted({r["group"] for r in rows})
    grouped = {g: [r for r in rows if r["group"] == g] for g in groups}
    means = {a: sum(Fraction(score(members, a), len(members))
                    for members in grouped.values()) / len(groups) for a in (*fixed, *live)}
    ref = max(fixed, key=means.get)
    result = {}
    for group, subset in grouped.items():
        other = [r for r in rows if r["group"] != group]
        best = best_fixed(other, fixed)
        result[group] = dict(removed=len(subset), best=best,
                             margin={a: score(other, a)-score(other, best) for a in live})
    return dict(leader=ref, group_mean={a: str(v-means[ref]) for a, v in means.items()},
                remove=result)


def summary(rows, fixed, live=(), free=("direct", "pass")):
    b.require(rows and len({r["family"] for r in rows}) == len(rows), "Empty or repeated block")
    main = best_fixed(rows, fixed)
    return dict(blocks=len(rows), groups=len({r["group"] for r in rows}),
                requests=sum(len(r["lines"]) for r in rows),
                arms={a: totals(rows, a, fixed) for a in (*fixed, *live)},
                frontier={a: frontier(rows, a, fixed) for a in live},
                fixed=list(fixed), winner=main, live={a: paired(rows, a, main) for a in live},
                grid={str(k): grid(rows, fixed, live, free, k) for k in policy.GRID},
                deletion=deletions(rows, fixed, live) if live else None)


def decomposition(rows, fixed, name, menu, free, fitted):
    """Isolate purchases by replacing them with the best free action in the *same* leaf.

    Use a training mean to choose each replacement. Keep the model fixed on
    the evaluation panel. This is a replay at control prices. The difference
    from running the controller includes decision work and any timing jitter.
    """
    leader = best_fixed(rows, [fixed[i] for i in menu])
    fixed_net = score(rows, leader)
    live = score(rows, name)
    paid, without = 0, 0
    decisions = []
    for r in rows:
        a = r["arms"][name]
        i = a["action"]
        choice = fixed[i]
        j = i
        if a["leaf"] is not None:
            table = fitted(r)["cells"][str(a["leaf"])]["sums"]
            b.require(i == max(menu, key=table.__getitem__), "Unfitted decision")
            j = max(free, key=table.__getitem__)
        b.require(i in menu and j in free, "Unseen purchase")
        ideal = policy.utility(r["arms"][choice])
        fallback = policy.utility(r["arms"][fixed[j]])
        paid += ideal
        without += fallback
        decisions.append(dict(family=r["family"], group=r["group"], action=choice,
                              changed=choice != fixed[j], substitute=fixed[j],
                              purchase_net=ideal-fallback, premium=ideal-policy.utility(a)))
    selection = without-fixed_net
    purchase = paid-without
    cost = paid-live
    b.require(live-fixed_net == selection+purchase-cost, "Incorrect gain attribution")
    return dict(leader=leader, fixed=fixed_net, selection=selection, purchase=purchase,
                premium=cost, replay=paid, live=live, margin=live-fixed_net, blocks=decisions)


def forecast(data, fixed, fitted):
    """Evaluate the numerical gains in fitted leaves, including actions not taken.

    Compare with a single training mean per action on the same training
    points. Its calculation is independent of every held-out bill. Grouped
    folds can supply a different training menu for each point.
    """
    if not data:
        return {}
    menu = fitted(data[0])["menu"]
    sums = {fixed[a]: Counter() for a in menu}
    for point in data:
        fit = fitted(point)
        b.require(fit["menu"] == menu and len(point.gain) == len(fixed), "Forecast menu changed")
        cells = fit["cells"]
        leaf = cells[str(policy.choose(fit["model"], point.x)[1])]
        rows = [i for c in cells.values() for i in c["members"]]
        b.require(point.family not in rows and len(rows) == len(set(rows)),
                  "Training and evaluation overlap")
        for a in menu:
            value = point.gain[a]
            pred = Fraction(leaf["sums"][a], len(leaf["members"]))
            constant = Fraction(sum(c["sums"][a] for c in cells.values()), len(rows))
            s = sums[fixed[a]]
            s["gain"] += value
            s["prediction"] += pred
            s["constant"] += constant
            s["squared"] += (pred-value)**2
            s["constant_squared"] += (constant-value)**2
            s["absolute"] += abs(pred-value)
            s["constant_absolute"] += abs(constant-value)
            s["positive"] += value > 0
            s["predict_positive"] += pred > 0
            s["right_sign"] += (pred > 0) == (value > 0)
            s["constant_right_sign"] += (constant > 0) == (value > 0)
    averages = ("gain", "prediction", "constant", "squared", "constant_squared",
                "absolute", "constant_absolute")
    return {a: dict(n=len(data), **{k: str(Fraction(v, len(data))) if k in averages else v
                                   for k, v in scores.items()})
            for a, scores in sums.items()}


def signals(rows, fit):
    out = {}
    for name in p.LIVE:
        which = "gate" if name == "gate" else "first"
        data = policy.points(rows, p.FIXED, which)
        fitted = fit[name]
        d = decomposition(rows, p.FIXED, name, fitted["menu"],
                          (0, 1) if name == "portfolio" else (1,), lambda r: fitted)
        shift = policy.transfer(fitted, data)
        b.require(shift["realized"] == d["replay"]-score(rows, "pass"),
                  "Leaf gain and control replay disagree")
        out[name] = dict(transfer=shift, attribution=d,
                         forecast=forecast(data, p.FIXED, lambda _: fitted))
    return out


def study(rows, fit):
    if __package__:
        from . import purchase_overlap
    else:
        import purchase_overlap
    by_split = {k: [r for r in rows if r["split"] == k] for k in ("train", "val", "test")}
    test = by_split["test"]
    overlap = purchase_overlap.audit()
    used = set(overlap["imports"]["dev_to_test"]["provider_counts"])
    groups = {r["group"] for r in test if r["family"] in used}
    splits = {k: summary(by_split[k], p.FIXED) for k in ("train", "val")}
    panels = dict(test=test, isolated=[r for r in test if r["family"] not in used],
                  whole=[r for r in test if r["group"] not in groups])
    for k, values in panels.items():
        splits[k] = summary(values, p.FIXED, p.LIVE)
    return dict(splits=splits, overlap=overlap["test_exposure"]["dev"],
                signals={k: signals(values, fit) for k, values in panels.items()})


def bounds(rows, groups, fixed, live):
    def describe(chosen):
        return summary(chosen, fixed, (live,), ("pass", "retrieve", "direct"))

    splits = dict(test=describe(rows), fresh=describe([r for r in rows if not r["prior"]]))
    d = decomposition(rows, fixed, live, tuple(range(len(fixed)-1)), (0, 6),
                      lambda r: groups[r["group"]])
    shifts = {g: policy.transfer(fit, policy.points([r for r in rows if r["group"] == g], fixed))
              for g, fit in groups.items()}
    b.require(sum(t["realized"] for t in shifts.values()) == d["replay"]-score(rows, "pass"),
              "Folds and replay disagree")
    details = {}
    for r in rows:
        arms = r["arms"]
        details[r["key"]] = dict(
            family=r["family"], group=r["group"], prior=r["prior"], lines=r["lines"],
            refs=arms["retrieve"]["found"], proposals=arms["pass"]["rules"],
            visible=arms["pass"]["selected"], live=fixed[arms[live]["action"]],
            outcomes={k: {f: a[f] for f in ("accepted", "used", "old", "tried", "bought",
                                           "setup", "lookup", "status", "work")}
                      for k, a in arms.items()})
    return dict(splits=splits, transfer=shifts, attribution=d,
                forecast=forecast(policy.points(rows, fixed), fixed, lambda r: groups[r.group]),
                attribution_menu=list(fixed[:-1]), streams=details)


def brief(result):
    for name, split in result["splits"].items():
        print(name, split["blocks"], "blocks", split["requests"], "requests. Best fixed",
              split["winner"])
        grid_point = split["grid"][str(policy.PRICE)]
        for k, t in split["arms"].items():
            print(" ", k, t["solved"], "proved", t["used"], "using purchases",
                  t["work"], "raw", grid_point["vs_best"][k], "net vs best fixed")


def paired_controls(rows, reference, live):
    """Preserve all four block-run controls when comparing across runs."""
    paired_board = []
    for r, s in zip(rows, reference, strict=True):
        b.require(r["family"] == s["family"] and r["lines"] == s["lines"]
                  and r["group"] == s["group"], "Unmatched proof controls")
        arms = {**{k: s["arms"][k] for k in p.FIXED}, **{k: r["arms"][k] for k in live}}
        paired_board.append(dict(r, arms=arms))
    return paired_board


def activation(rows, model, fixed, live, reference, *, subgroups=True):
    """Within-run comparisons use the two measured controls.
    The separate four-control comparison draws every baseline from the block run.
    """
    if __package__:
        from . import activation_policy as ap, purchase_overlap
    else:
        import activation_policy as ap
        import purchase_overlap
    panels = dict(test=rows)
    if subgroups:
        exposure = set(purchase_overlap.audit()["imports"]["dev_to_test"]["provider_counts"])
        touched = {r["group"] for r in rows if r["family"] in exposure}
        panels.update(isolated=[r for r in rows if r["family"] not in exposure],
                      whole=[r for r in rows if r["group"] not in touched])

    def describe(subset):
        result = summary(subset, fixed, live, ("direct",))
        result["matched"] = paired(subset, "shared", "matched")
        result["vs_repeated"] = paired(subset, "shared", "repeated")
        result["vs_sunk"] = paired(subset, "shared", "sunk")
        return result

    blocks = []
    scope = model["scope"]
    for r in rows:
        base, buyer = (r["arms"][a] for a in fixed)
        gains = []
        for j, (a, c) in enumerate(zip(base["commands"], buyer["commands"], strict=True), 1):
            extra = (j in buyer["accepted"]) - (j in base["accepted"])
            gains.append(1000*policy.PRICE*extra + a-c)
        labels = tuple(r["arms"]["shared"]["labels"])
        blocks.append(ap.Block(r["family"], r["group"], "test", buyer["setup"],
                               tuple(gains), (labels,)*(scope+1)))
    table = ap.panel(blocks, scope)
    oracle = ap.optimal(table)
    hindsight = sum(max(0, sum(max(0, x) for x in r.gains) - r.setup) for r in blocks)
    b.require(hindsight >= oracle["reward"], "Small signal exceeds perfect information")
    direct = score(rows, "direct")
    transfer = {}
    for name in ("shared", "repeated", "sunk"):
        replay = ap.value(table, model[name])
        measured = score(rows, name)-direct
        fees = sum(r["arms"][name]["fee"] for r in rows)
        transfer[name] = dict(replay=replay, measured=measured, fees=fees, premium=replay-measured,
                              further=oracle["reward"]-replay)
    comparisons = {k: score(rows, "shared")-score(reference, k) for k in (*p.FIXED, *p.LIVE)}
    paired_board = paired_controls(rows, reference, live)
    # The same reference bills determine gains, price intervals and group deletions.
    cross_run = summary(paired_board, p.FIXED, live)
    b.require(cross_run["live"]["shared"]["net"] == comparisons[cross_run["winner"]],
              "Cross-run references disagree")
    details = {r["family"]: dict(group=r["group"], lines=r["lines"], setup=tr.setup,
                                 gross=tr.gains, signals=tr.signals[scope],
                                 paid=r["arms"]["shared"]["purchase"],
                                 used=r["arms"]["shared"]["used"],
                                 activated=r["arms"]["shared"]["active"])
               for r, tr in zip(rows, blocks, strict=True)}
    return dict(splits={k: describe(v) for k, v in panels.items()}, transfer=transfer,
                clairvoyant=hindsight, table=table, oracle=oracle, details=details,
                shared_vs_other_run=comparisons, vs_block_controls=cross_run)
