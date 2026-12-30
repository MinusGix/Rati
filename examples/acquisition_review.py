"""Compare verified acquisition reports in raw heartbeats, with exact price checks.

Rebuild the individual reports with the experiment 'compare' commands first.
The extra pre-scan replay and the ceilings below are exploratory. They neither
change a frozen model nor create a new deployment policy.

    python3 -B examples/acquisition_review.py write DATA_ROOT
    python3 -B examples/acquisition_review.py verify DATA_ROOT
"""
import argparse
from collections import Counter
import csv
from fractions import Fraction
import io
import json
from pathlib import Path
import subprocess

if __package__:
    from . import acquisition_returns, activation_policy as ap, bound_purchase as bp
    from . import invariant_experiment as invariant, activation_support as support
else:
    import acquisition_returns
    import activation_policy as ap
    import bound_purchase as bp
    import invariant_experiment as invariant
    import activation_support as support

b, policy, value = bp.b, bp.policy, acquisition_returns.value


def prescan(dev, test):
    """Would allowing Direct before discovery fix the generated rule selector?

    Replay only. Give even the learner a free decision. The number of
    candidates is unknown until after the scan, so it must be masked.
    A whole topic is excluded for each prediction, including its duals.
    """
    plans = bp.PLANS
    j = policy.FEATURES.index("candidates")

    def masked(rows):
        for point in policy.points(rows, plans):
            yield policy.Point(point.family, point.group, point.x[:j]+(0,)+point.x[j+1:], point.gain)

    fit = list(masked(dev))
    folds = {}
    decisions = {}
    for row, point in zip(test, masked(test), strict=True):
        group = point.group
        if group not in folds:
            train = [t for t in fit if t.group != group]
            model = policy.Trainer(train).fit(range(len(plans)), scope=2, depth=1, min_groups=2)
            b.require(all(k != j for k, _, a, c in model["nodes"] if a != c), "Scan leakage")
            folds[group] = model
        i, _ = policy.choose(folds[group], point.x)
        direct = point.gain[plans.index("direct")]
        best = max(range(len(plans)), key=point.gain.__getitem__)
        decisions[row["key"]] = dict(group=group, decision=plans[i], net=point.gain[i]-direct,
                                     best=plans[best], potential=point.gain[best]-direct)
    b.require(len(decisions) == len(test), "Repeated stream")
    return dict(folds=folds, decisions=decisions, net=sum(x["net"] for x in decisions.values()),
                potential=sum(x["potential"] for x in decisions.values()))


def ceilings(activation):
    """In-panel value upper bounds over Direct, before charging decisions.

    Reuse exactly the trigger study's command and setup medians. Sum over
    all equal prefixes, ignoring whether or not they are in the fitted
    policy. A unique prefix can effectively expose the rest of a file in
    this calculation. No choices made here are evaluated as predictions.
    """
    frequencies, gross, setup = Counter(), Counter(), Counter()
    clairvoyant = 0
    for row in activation["details"].values():
        prefix = ()
        for s, g in zip(row["signals"], row["gross"], strict=True):
            prefix += (s,)
            frequencies[prefix] += 1
            gross[prefix] += g
            setup[prefix] += row["setup"]
        clairvoyant += max(0, sum(max(g, 0) for g in row["gross"]) - row["setup"])

    owned, waiting = Counter(), Counter()
    for h in sorted(frequencies, key=len, reverse=True):
        # Child values were accumulated when visiting the longer histories.
        waiting[h[:-1]] += max(waiting[h], gross[h]-setup[h]+owned[h])
        owned[h[:-1]] += max(gross[h], 0) + owned[h]
    static = ap.optimal(activation["table"])["reward"]
    b.require(0 <= static == activation["oracle"]["reward"] <= waiting[()]
              <= clairvoyant == activation["clairvoyant"], "Order of value bounds")
    return dict(static=static, history=waiting[()], clairvoyant=clairvoyant,
                prefixes=len(frequencies), singletons=sum(n == 1 for n in frequencies.values()),
                requests=frequencies.total())


def credit_cuts(fit, families):
    """All distinct strategies obtained by scaling the fitted future credit.

    Store the threshold at every node where a change is possible and the
    training files supporting that node. Myopic wins a tie at the threshold.
    For the endpoint theorem see Rati.Bridge.AcquisitionCredit.
    """
    nodes, ledger = fit["model"]["nodes"], fit["ledger"]
    b.require(len(nodes) == len(ledger) and len(set(families)) == len(families),
              "Invalid option fit or training names")
    support = [[] for _ in nodes]
    for family, path in zip(families, fit["paths"], strict=True):
        j = 0
        for x in path["labels"]:
            j = nodes[j]["next"][x]
            b.require(j >= 2 and ledger[j]["signal"] == x, "Invalid training history")
            support[j].append(family)

    changes = []
    for j in range(2, len(nodes)):
        row = ledger[j]
        gross, cost, credit = row["gross"], row["cost"], row["credit"]
        b.require(len(support[j]) == row["n"] > 0 and 0 <= credit <= cost
                  and (gross > cost) == nodes[j]["myopic"]
                  and (gross+credit > cost) == nodes[j]["acquireNow"]
                  and (gross > 0) == nodes[j]["reuse"], "Inconsistent credit decision")
        if gross <= cost < gross+credit:
            cutoff = Fraction(cost-gross, credit)
            changes.append(dict(cursor=j, cutoff=str(cutoff), gross=gross, cost=cost,
                                credit=credit, signal=row["signal"], train=support[j]))
    return dict(histories=len(nodes)-2, strategies=1+len({x["cutoff"] for x in changes}),
                changes=changes)


def input_support(train, cases):
    """How often did training contain this exact first-request input?"""
    def inputs(case):
        offer, first = case["plan"]["goals"][:2]
        return value.v.observe(offer["header"], first["header"])

    b.require(all(c["split"] == "train" for c in train), "Non-training inputs")
    original = [inputs(c) for c in train]
    full, signals = (Counter(row[k] for row in original) for k in (2, 3))
    result = {}
    for c in cases:
        _, _, x, y = inputs(c)
        result[c["family"]] = dict(first_signal=y[1:].index(1), signal_training_files=signals[y],
                                   vector_training_files=full[x])
    b.require(len(result) == len(cases), "Repeated support case")
    return result


def panel(split, names, series, study, run):
    """Compare live plans with the strongest original fixed plan at each price."""
    fixed, arms = split["fixed"], split["arms"]
    leader = split["winner"]
    primary = split["grid"][str(policy.PRICE)]
    b.require(primary["leader"] == leader, "Changed comparison")
    for name in names:
        arm = arms[name]
        gain = arm["gain_vs_direct"]
        added, lost = len(gain["added"]), len(gain["lost"])
        b.require(arm["solved"] == arms["direct"]["solved"]+added-lost,
                  "Incorrect number of proofs")
        row = dict(repeat=run, panel=study, series=series, policy=name, blocks=split["blocks"],
                   groups=split["groups"], requests=split["requests"], proved=arm["solved"],
                   added_vs_direct=added, lost_vs_direct=lost, paid_blocks=arm["paid"],
                   uses=arm["used"], work=arm["work"], setup=arm["setup"], decision=arm["fee"],
                   fixed=leader, net_vs_direct=gain["net"], net_vs_fixed=primary["vs_best"][name])
        for price in policy.GRID:
            board = split["grid"][str(price)]
            values = {k: 1000*price*arms[k]["solved"]-arms[k]["work"] for k in arms}
            margin = values[name]-max(values[k] for k in fixed)
            b.require(board["values"] == values and board["vs_best"][name] == margin,
                      "Repricing mismatch")
            row[f"net_vs_fixed_at_{price}"] = margin
        if name in split["live"]:
            contrast = split["live"][name]
            b.require(contrast["net"] == row["net_vs_fixed"]
                      and contrast["worst"] <= contrast["net"] <= contrast["best"],
                      "Invalid rotation range")
            row["strict_win_possible"] = split["frontier"][name]["possible"]
            row["deletions_won"] = sum(r["margin"][name] > 0
                                       for r in split["deletion"]["remove"].values())
            row["equal_group_margin"] = split["deletion"]["group_mean"][name]
        yield row


def summarize(block, activation, option, charges, study, run):
    """Every cross-run comparison shares the block run's fixed bills."""
    primary = block["splits"]["test"]
    trigger = activation["vs_block_controls"]
    parts = [(primary, "block"), (trigger, "trigger")]
    if option is not None:
        parts.append((option["splits"]["test"], "history"))
    rows = []
    for board, series in parts:
        fixed = primary["fixed"]
        b.require(board["fixed"] == fixed
                  and all(primary["arms"][k] == board["arms"][k] for k in fixed)
                  and all(primary[k] == board[k] for k in ("blocks", "requests", "groups")),
                  "Inconsistent control ledger")
        names = (fixed if board is primary else []) + sorted(board["live"])
        rows.extend(panel(board, names, series, study, run))
    net = {r["policy"]: r["net_vs_direct"] for r in rows}
    b.require(len(net) == len(rows), "Repeated policy")
    for pair, cost in charges.items():
        a, c = pair.split("_vs_")
        if pair == "shared_vs_direct":
            # A second Direct was measured in the trigger run.
            margin = activation["splits"]["test"]["arms"]["shared"]["gain_vs_direct"]["net"]
        else:
            margin = net[a] - net[c.removeprefix("block_")]
        b.require(margin == cost["net"] == cost["equal_miss_work"] +
                  cost["attempts"]["missed"]["saved"], "Unreconciled paired expense")
    signals = block["signals"]["test"] if study == "screen" else block["signals"]
    grid = primary["grid"][str(policy.PRICE)]
    ceiling = ceilings(activation)
    b.require(ceiling["requests"] == primary["requests"], "Missing requests")
    result = dict(winner=primary["winner"], triggers=ceiling,
                  hindsight_vs_fixed=grid["oracle"]-grid["values"][primary["winner"]],
                  hindsight_purchase=grid["oracle"]-grid["free_oracle"],
                  forecasts={k: s["forecast"] for k, s in signals.items()},
                  purchases={k: s["attribution"]["purchase"] for k, s in signals.items()},
                  forecast_regret={k: s["transfer"]["regret"] for k, s in signals.items()})
    if option is not None:
        result["unknown"] = option["unknown"]
        result["extra_activations"] = sum(len(s["extra"]) for s in option["streams"].values())
    return rows, result


def audit_rival(source, target):
    """Evaluate the one-comparison bound on an observed panel after settlement.

    The separately priced components 6 and {7,15} ignore fee overlap.
    Commit to {7,15} over {6,7,15} using only training prices. Quoted
    leads are rescaled from training means to summed raw units on the
    new panel. Target primitive values use its actual command ledger.
    """
    proposed, rival = [7, 15], [6, 7, 15]
    quoted = -ap.value(source, [6])
    b.require(quoted > 0, "Expected the separately priced signal to lose")
    lead = Fraction(quoted * len(target["cost"]), len(source["cost"]))
    best = ap.optimal(target)["reward"]
    t, u = (ap.value(target, ids) for ids in (proposed, rival))
    excess = lead - (t-u)
    allowance = max(0, best-u-lead)
    regret = best-t
    b.require(0 <= regret <= max(0, excess) + allowance, "Invalid comparison bound")
    return dict(terms=2 + 2*len(target["gross"]) + len(target["cost"]),
                price_lead=str(lead), actual_lead=t-u, excess=str(excess), regret=regret,
                rival_slack=best-u, allowance=str(allowance), rival_optimal=best == u)


def resolution(cases, activation, source):
    """Hindsight ceilings at all four nested resolutions, with Lean certificates."""
    data = []
    for c in cases:
        row = activation["details"][c["family"]]
        offer, *requests = c["plan"]["goals"]
        signals = tuple(tuple(ap.signal(k, offer["header"], g["header"], j)
                              for j, g in enumerate(requests, 1)) for k in range(len(ap.WIDTHS)))
        b.require(list(signals[2]) == row["signals"] and row["lines"] == [g["line"] for g in requests],
                  "Wrong held-out labels")
        data.append(ap.Block(c["family"], c["group"], "test", row["setup"], tuple(row["gross"]), signals))
    candidates, values = [], []
    for k in range(len(ap.WIDTHS)):
        table = ap.panel(data, k)
        cert = ap.optimal(table)
        candidates.append(dict(table=table, certificate=cert))
        values.append(cert["reward"])
    b.require(candidates[2]["table"] == activation["table"] and values == sorted(values)
              and values[-1] <= activation["clairvoyant"], "Unreconciled ceiling")
    return dict(candidates=candidates, ceiling=values,
                comparison=audit_rival(source, activation["table"]))


def intersection(windows):
    """A common nonnegative proof price, with strict inequalities at each end."""
    lo = [(Fraction(w["above"]), k) for k, w in windows.items() if w["above"] is not None]
    hi = [(Fraction(w["below"]), k) for k, w in windows.items() if w["below"] is not None]
    blocked = [k for k, w in windows.items() if w["blocked"]]
    lower = max(lo, default=None)
    upper = min(hi, default=None)
    possible = not blocked and (upper is None or upper[0] > max(Fraction(0), lower[0] if lower else 0))
    return dict(possible=possible, blocked=blocked,
                above=str(lower[0]) if lower else None, lower=lower[1] if lower else None,
                below=str(upper[0]) if upper else None, upper=upper[1] if upper else None)


def live_windows(rows, live, series):
    """Price intervals on one set of matched live and fixed actions."""
    report, p = invariant.report, acquisition_returns.p
    windows = {}
    groups = sorted({r["group"] for r in rows})
    for name in live:
        all_groups = report.frontier(rows, name, p.FIXED)
        deleted = {g: report.frontier([r for r in rows if r["group"] != g], name, p.FIXED)
                   for g in groups}
        joint = intersection(dict(deleted, full=all_groups))
        windows[series+"/"+name] = dict(full=all_groups, deleted=deleted, robust=joint)
    return windows


def price_windows(root, key, charges):
    """Hold every live decision fixed. Reprice after dropping one entire group."""
    returns, base, triggers, histories = acquisition_returns.measured(root, key, charges)
    report, p = invariant.report, acquisition_returns.p
    models = json.loads((root / "value/policy.json").read_bytes())
    scored = value.load(root / "value" / key, value.cases(key), models, base)
    # Decompose the measured (not simulated) forecasts, including the
    # charge for trying a different search when neither route succeeds.
    source = root / {"screen": ".", "first": "prospective", "reserve": "value"}[key]
    bills = acquisition_returns.bills
    controls = bills.bills(source / "test", base, p.FIXED + p.LIVE)
    metered = bills.bills(root / "value" / key, scored, value.ARMS)
    accounts = {**controls, **metered}
    returns["forecasts"] = {f"{a}_vs_{z}": bills.contrast(accounts[a], accounts[z])
                            for a, z in (("value", "direct"), ("value", "matched"),
                                         ("marginal", "pass"), ("marginal", "direct"))}
    inputs = [("block", base, p.LIVE), ("trigger", triggers, acquisition_returns.act.LIVE),
              ("value", scored, value.ARMS)]
    if histories is not None:
        folder = root / "invariant"
        models = json.loads((folder / "policy.json").read_bytes())
        paired = invariant.runner.load(folder / key, invariant.cases(key), models, base)
        inputs.extend([("history", histories, acquisition_returns.ex.op.ARMS),
                       ("invariant", paired, invariant.ARMS)])
    windows = {}
    for series, data, live in inputs:
        rows = report.paired_controls(data, base, live)
        windows.update(live_windows(rows, live, series))
    return returns, windows


def common_windows(data):
    """Intersect repeat and sample constraints without pooling either population."""
    result = {}
    menus = {p: (p,) for p in value.PANELS}
    b.require(("second" in data["1"]) == ("second" in data["2"]), "Unpaired inspection menu")
    if "second" in data["1"]:
        menus["second"] = ("second",)
    for panel in menus:
        b.require(data["1"][panel]["windows"].keys() == data["2"][panel]["windows"].keys(),
                  "Changed decision menu")
    if "second" in menus:
        menus["four"] = (*value.PANELS, "second")
    menus.update(both=("screen", "first"), all=value.PANELS)
    for panel, panels in menus.items():
        entries = {f"{i}/{k}": data[i][k]["windows"] for i in ("1", "2") for k in panels}
        keys = sorted(set.intersection(*(set(w) for w in entries.values())))
        result[panel] = {a: {kind: intersection({k: v[a][kind] for k, v in entries.items()})
                             for kind in ("full", "robust")} for a in keys}
    return result


def offer_tables(root, panel, run, returns):
    """Readable offer and request ledgers for the actual fixed Buy and Pass.

    Work marked _hb is in configured heartbeats. Use the same central
    whole-block rotations as the aggregate attribution. The running balance
    charges setup once and excludes residual non-command overhead.
    """
    p = acquisition_returns.p
    labels = value.cases(panel)
    plans = {c["family"]: c["plan"] for c in labels}
    folder = root / {"screen": "test", "first": "prospective/test", "reserve": "value/test"}[panel]
    models = json.loads((root / "policy.json").read_bytes())
    fit = json.loads((root / "fit.json").read_bytes())["binary"]
    mathlib = json.loads((root / "lock.json").read_bytes())["mathlib"]
    rows = p.load(folder, labels, models)
    accounts = acquisition_returns.bills.bills(folder, rows, p.FIXED + p.LIVE)
    offers, requests = [], []

    def hb(x):
        return f"{float(x)/1000:.3f}"

    for row in rows:
        family = row["family"]
        offer, *targets = plans[family]["goals"]
        arms = row["arms"]
        a, c, d = (accounts[k][family] for k in ("buy", "pass", "direct"))
        info = returns["buy"]["blocks"][family]
        leaf = arms["binary"]["leaf"]
        cell = fit["cells"][str(leaf)]
        prediction = Fraction(cell["sums"][p.FIXED.index("buy")], len(cell["members"]))
        b.require(cell["action"] == arms["binary"]["action"] == (2 if prediction > 0 else 1),
                  "Binary forecast disagrees with deployed action")
        key = dict(run=run, panel=panel, group=row["group"], family=family,
                   offer_line=offer["line"], lemma=offer["target"])
        link = f"https://github.com/leanprover-community/mathlib4/blob/{mathlib}/Mathlib/{family}.lean#L"
        running, first_positive = -a["setup"], None
        saved_misses = 0
        versus_direct, first_direct = running, None
        prior_direct = None
        commands = zip(targets, a["commands"], c["commands"], d["commands"], strict=True)
        for j, (goal, x, y, z) in enumerate(commands, 1):
            ok, was = j in a["accepted"], j in c["accepted"]
            gain = (ok-was)*policy.PRICE*1000 + y-x
            gross_direct = (ok-(j in d["accepted"]))*policy.PRICE*1000 + z-x
            versus_direct += gross_direct
            if j == 1:
                prior_direct = versus_direct
            if versus_direct > 0 and first_direct is None:
                first_direct = j
            saved_misses += (y-x) if not (ok or was) else 0
            running += gain
            if running > 0 and first_positive is None:
                first_positive = j
            if j == 1:
                b.require(running == info["first_net"], "First marginal charge")
            requests.append(dict(key, request=j, line=goal["line"], target=goal["target"],
                                 statement=goal["header"].strip(), cited=int(j in a["used"]),
                                 direct_status=arms["direct"]["primary"][j-1],
                                 pass_status=arms["pass"]["primary"][j-1],
                                 buy_status=arms["buy"]["primary"][j-1],
                                 direct_command_hb=hb(z), pass_command_hb=hb(y), buy_command_hb=hb(x),
                                 gross_vs_direct_hb=hb(gross_direct),
                                 balance_vs_direct_hb=hb(versus_direct),
                                 gross_hb=hb(gain), balance_hb=hb(running),
                                 source=link+str(goal["line"])))
        net = policy.utility(a)-policy.utility(c)
        direct_net = policy.utility(a)-policy.utility(d)
        b.require(versus_direct - direct_net == a["other"]-d["other"] and prior_direct is not None,
                  "Unbalanced Direct comparison")
        b.require(running == info["active_net"] and running-saved_misses == info["active_equal_miss"]
                  and net == info["net"] and a["setup"] == info["setup"], "Unbalanced offer")
        offers.append(dict(key, statement=offer["header"].strip(), requests=len(targets),
                           binary_leaf=leaf, prediction_hb=hb(prediction),
                           binary=p.FIXED[arms["binary"]["action"]],
                           portfolio=p.FIXED[arms["portfolio"]["action"]],
                           buy_minus_pass_hb=hb(net),
                           buy_minus_direct_hb=hb(direct_net),
                           after_first_vs_direct_hb=hb(prior_direct),
                           later_vs_direct_hb=hb(versus_direct-prior_direct),
                           overhead_vs_direct_hb=hb(versus_direct-direct_net),
                           first_positive_vs_direct=first_direct,
                           direct_proofs=len(arms["direct"]["accepted"]), pass_proofs=len(c["accepted"]),
                           buy_proofs=len(a["accepted"]), references=len(a["used"]),
                           setup_hb=hb(a["setup"]), after_first_hb=hb(info["first_net"]),
                           later_hb=hb(running-info["first_net"]), overhead_hb=hb(running-net),
                           net_equal_misses_hb=hb(net-saved_misses), first_positive=first_positive,
                           source=link+str(offer["line"])))
    return offers, requests


def attach_forecasts(offers, entries):
    """Join both numerical predictions and charged decisions with their exact sources."""
    indexed = {(x["family"], x["reference"]): x for x in entries}
    b.require(len(indexed) == len(entries) == len(offers)*2, "Missing or repeated forecast")
    for row in offers:
        for ref, name in zip(value.v.REFERENCES, value.ARMS[:2], strict=True):
            entry = indexed.pop((row["family"], ref))
            b.require(entry["panel"] == row["panel"] and entry["group"] == row["group"]
                      and entry["requests"] == row["requests"] and
                      entry["target"] == 1000*Fraction(row[f"buy_minus_{ref}_hb"]),
                      "Forecast was for a different bill")
            if ref == "pass":
                b.require(f"{float(Fraction(entry['tree']))/1000:.3f}" == row["prediction_hb"],
                          "Binary forecast changed")
            row[f"{name}_prediction_hb"] = f"{float(Fraction(entry['selected']))/1000:.3f}"
            row[f"{name}_action"] = entry["action"]
            row[f"{name}_vs_{ref}_hb"] = f"{entry['live']/1000:.3f}"
    b.require(not indexed, "Unmatched forecast")


def csv_text(rows):
    fields = list(dict.fromkeys(k for row in rows for k in row))
    output = io.StringIO()
    writer = csv.DictWriter(output, fieldnames=fields, lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return output.getvalue()


def review(root):
    data, rows, documents = {}, [], {}
    offers, requests = [], []
    train = [x for phase in ("anchors", "dev") for x in value.ex.phase_cases(phase)
             if x["split"] == "train"]
    for run in (1, 2):
        replay = root / f"replay{run}"
        bounds = root / f"bound{run}"
        digests = {}

        def read(path):
            digests[str(path.relative_to(root))] = b.sha(path)
            return json.loads(path.read_bytes())

        fitted = read(replay / "value/results.json")
        history = read(replay / "option/results.json")
        studies = dict(screen=dict(block=read(replay / "results.json"), option=history,
                                   activation=read(replay / "activation/results.json"),
                                   charges=history["charges"]),
                       first=read(replay / "prospective/results.json"), reserve=fitted["controls"])
        generated = read(bounds / "results.json")
        fit = read(replay / "activation/fit.json")
        source = fit["candidates"][2]["table"]
        validation = ap.panel([ap.extract(replay, c) for c in value.ex.phase_cases("dev")
                               if c["split"] == "val"], 2)
        completions = support.complete(source, validation, fit["model"]["shared"])
        paired = read(replay / "invariant/results.json")
        result = dict(credit=credit_cuts(read(replay / "option/fit.json"),
                                         [x["family"] for x in train]))
        for key, study in studies.items():
            block, act = study["block"], study["activation"]
            charges = study.get("charges", {})
            table, info = summarize(block, act, study.get("option"), charges, key, run)
            rows.extend(table)
            info["returns"], info["windows"] = price_windows(replay, key, charges)
            info["prediction"] = fitted[key]["prediction"]
            costs = info["returns"]["forecasts"]
            for model, ref in zip(value.ARMS[:2], value.v.REFERENCES, strict=True):
                b.require(costs[f"{model}_vs_{ref}"]["net"] ==
                          info["prediction"][ref]["measured"]["net"],
                          "Forecast bill differs from deployment")
            b.require(costs["value_vs_matched"]["net"] == fitted[key]["vs_matched"]["net"],
                      "Matched-control bill differs from deployment")
            one_offer, one_request = offer_tables(replay, key, run, info["returns"])
            attach_forecasts(one_offer, fitted[key]["entries"])
            counts = input_support(train, value.cases(key))
            for row in one_offer:
                row.update(counts[row["family"]])
            offers.extend(one_offer)
            requests.extend(one_request)
            profile = resolution(value.cases(key), act, source)
            info["completions"] = support.extensions(act, completions)
            info["by_resolution"] = profile["ceiling"]
            info["audit"] = profile["comparison"]
            documents[f"ceilings-{run}-{key}.json"] = b.dump(profile)
            primary = block["splits"]["test"]
            for series, arm_names, board in (("invariant", invariant.ARMS, paired.get(key)),
                                             ("value", value.ARMS, fitted[key])):
                if board is None:
                    b.require(key == "reserve", "Missing paired deployment")
                    continue
                summary = board["summary"]
                b.require(all(summary["arms"][k] == primary["arms"][k] for k in primary["fixed"]),
                          "Different fixed controls")
                rows.extend(panel(summary, arm_names, series, key, run))
            result[key] = info
        second = read(replay / "inspection/results.json")
        result["second"] = dict(windows=second["windows"])
        inspection = second["summary"]
        for row in panel(inspection, sorted(inspection["arms"]), "inspection", "second", run):
            a = inspection["arms"][row["policy"]]
            rows.append(dict(row, inspections=a.get("calls", 0), inspection_work=a.get("inspection", 0)))
        for key, label in (("test", "generated"), ("fresh", "generated_fresh")):
            board = generated["splits"][key]
            rows.extend(panel(board, sorted(board["arms"]), "folds", label, run))
        generated_train, _, models = bp.lock(bounds)
        test = bp.load(bounds / "test", models)
        b.require(generated["measurements"] == {r["key"]: r["digest"] for r in test},
                  "Changed bound receipts")
        before = prescan(generated_train, test)
        board = generated["splits"]["test"]["grid"][str(policy.PRICE)]
        b.require(before["potential"] == board["oracle"] - board["values"]["direct"],
                  "Different prescan ceiling")
        data[str(run)] = dict(result, prescan=before, sources=digests, development=completions)

    data["prices"] = common_windows(data)
    return dict(documents, **{"review.json": b.dump(data), "review.csv": csv_text(rows),
                              "offers.csv": csv_text(offers), "requests.csv": csv_text(requests)})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("write", "verify"))
    parser.add_argument("root", type=Path)
    opts = parser.parse_args()
    for name, text in review(opts.root).items():
        path = opts.root / name
        if opts.action == "write":
            with path.open("x") as out:
                out.write(text)
        b.require(path.read_bytes() == text.encode(), f"Review mismatch in {name}")
        if name.startswith("ceilings-"):
            subprocess.run(["lake", "env", "lean", "-j1", "--run", "examples/ActivationCertificate.lean",
                            str(path.resolve())], cwd=b.ROOT, check=True)
        print("Checked", name, b.sha(path))


if __name__ == "__main__":
    main()
