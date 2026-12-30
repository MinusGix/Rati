"""Separate the first assisted attempt from later attempts with the same lemma.

Compare paid commands with Pass on the same requests. Include both commands
of a Rescue, even on a miss. For a trigger (history), the paired Matched
(Shadow) arm is active on exactly the same requests. One-time setup is
allocated to the first attempt. Selection, work on inactive commands,
rounding and all other charges are reconciled separately, block by block.
This is attribution of observed bills, not a new deployable policy.
"""
from collections import Counter
import json

if __package__:
    from . import option_experiment as ex, purchase_diagnostics as bills, value_experiment as value
else:
    import option_experiment as ex
    import purchase_diagnostics as bills
    import value_experiment as value

b, p, act = ex.b, ex.p, ex.act


def compare(a, c, active):
    """Use the same one or two central rotations that set each whole bill."""
    b.require(len(a["commands"]) == len(c["commands"]) and
              active == sorted(set(active)) and
              all(1 <= j <= len(a["commands"]) for j in active)
              and (a["setup"] > 0) == bool(active) and c["setup"] == 0
              and set(a["used"]) <= set(active), "Inconsistent assisted attempts")
    amounts = Counter(setup=a["setup"], paid=int(bool(active)), repeated=int(len(active) > 1),
                      decisions=a["fee"]-c["fee"], overhead=a["other"]-c["other"],
                      rounding=a["rounding"]-c["rounding"])
    for j, (x, y) in enumerate(zip(a["commands"], c["commands"], strict=True), 1):
        proved, before = j in a["accepted"], j in c["accepted"]
        if j not in active:
            b.require(proved == before, "Inactive attempts changed a proof")
            amounts["inactive"] += y-x
            continue
        part = "first" if j == active[0] else "later"
        amounts[part+"_attempts"] += 1
        amounts[part+"_used"] += j in a["used"]
        amounts[part+"_added"] += proved and not before
        amounts[part+"_lost"] += before and not proved
        amounts[part+"_gross"] += (proved-before)*1000*p.policy.PRICE + y-x
        if not (proved or before):
            amounts[part+"_miss_savings"] += y-x
    balance = amounts["first_gross"] - amounts["setup"]
    final = balance + amounts["later_gross"]
    amounts.update(first_net=balance, active_net=final, crosses_up=int(balance <= 0 < final),
                   crosses_down=int(final <= 0 < balance), positive=int(final > 0),
                   active_equal_miss=final-amounts["first_miss_savings"]-amounts["later_miss_savings"])
    total = final + amounts["inactive"] - sum(amounts[k] for k in ("decisions", "overhead", "rounding"))
    b.require(total == p.policy.utility(a)-p.policy.utility(c), "Wrong full acquisition contrast")
    amounts["net"] = total
    return amounts


def analyze(rows, accounts, name, control=None):
    """Compare Buy to Pass and Rescue to Pass. Leave unpaid searches in place."""
    totals = Counter()
    result = {}
    for row in rows:
        k = row["family"]
        a = row["arms"][name]
        if control:
            ref = control
            active = a["active"]
            b.require(active == row["arms"][ref]["active"], "Mismatched activation")
        else:
            plan = p.FIXED[a["action"]]
            ref = "direct" if plan == "direct" else "pass"
            active = list(range(1, len(row["lines"])+1)) if plan == "buy" else [
                j for j, _ in a["retry"]]
        b.require(a["purchase"] == (active[0] if active else None), "Setup date changed")
        contrast = compare(accounts[name][k], accounts[ref][k], active)
        totals.update(contrast)
        result[k] = dict(contrast, group=row["group"], reference=ref,
                         lines=[row["lines"][j-1] for j in active])
    return dict(totals=dict(totals), blocks=result)


def advances(history, accounts):
    """Compare Option with Myopic, charging only their *difference* in setup.

    With identical observed histories the two rules use the same test
    after purchase. All extra activations must therefore precede the
    Myopic purchase, if any. Hold their actual command costs separate
    from measured variation on decisions that agree.
    """
    totals, changed = Counter(), {}
    for row in history:
        k = row["family"]
        a, m = (accounts[name][k] for name in ("option", "myopic"))
        early, late = (row["arms"][name]["active"] for name in ("option", "myopic"))
        n = len(a["commands"])
        extra = [j for j in early if j not in late]
        b.require(early == extra + late and early == sorted(set(early))
                  and all(1 <= j <= n for j in early), "Non-nested purchase histories")
        paid = a["setup"]-m["setup"]
        b.require(bool(early) == (a["setup"] > 0) and bool(late) == (m["setup"] > 0),
                  "Wrong purchase fee")
        fees = sum(a[t]-m[t] for t in ("fee", "other", "rounding"))
        c = Counter(files=int(bool(extra)), extra=len(extra), setup=paid, charges=fees,
                    first=0, later=0, common=0)
        for j, (x, y) in enumerate(zip(a["commands"], m["commands"], strict=True), 1):
            ok, before = j in a["accepted"], j in m["accepted"]
            if j not in extra:
                b.require(ok == before and (j in a["used"]) == (j in m["used"]),
                          "Common actions changed the proof or its dependency")
                c["common"] += y-x
                continue
            part = "first" if j == extra[0] else "later"
            c[part] += 1000*p.policy.PRICE*(ok-before) + y-x
            c[part+"_added"] += ok and not before
            c[part+"_lost"] += before and not ok
        c["net"] = c["first"] + c["later"] - paid + c["common"] - fees
        b.require(c["net"] == p.policy.utility(a)-p.policy.utility(m), "Advance balance")
        if extra:
            changed[k] = dict(c, lines=[row["lines"][j-1] for j in extra])
        totals.update(c)
    return dict(totals=dict(totals), blocks=changed)


def study(root, reference, triggers, history):
    block = bills.bills(root / "test", reference, p.FIXED + p.LIVE)
    trigger = bills.bills(root / "activation/test", triggers, act.ARMS)
    data = {k: analyze(reference, block, k) for k in ("buy", "rescue", *p.LIVE)}
    data["shared"] = analyze(triggers, trigger, "shared", "matched")
    if history is not None:
        option = bills.bills(root / "option/test", history, ex.op.ARMS)
        data["option"] = analyze(history, option, "option", "shadow")
        data["advance"] = advances(history, option)
    return data


def measured(root, panel, charges):
    model = json.loads((root / "option/policy.json").read_text())
    trees = json.loads((root / "policy.json").read_text())
    cases = value.cases(panel)
    root = root / {"screen": ".", "first": "prospective", "reserve": "value"}[panel]
    reference = p.load(root / "test", cases, trees)
    triggers = act.runner.load(root / "activation/test", cases, model["pooled"], reference)
    history = None if panel == "reserve" else ex.runner.load(root / "option/test", cases, model, reference)
    results = study(root, reference, triggers, history)
    if panel == "reserve":
        b.require(not charges, "Unexpected history comparison on the reserve")
        return results, reference, triggers, history
    for plan, record in results.items():
        if plan == "portfolio":
            # The original report compares to Direct even on purchases.
            continue
        ref = {"shared": "matched", "option": "shadow", "advance": "myopic"}.get(plan, "pass")
        key = "option" if plan == "advance" else plan
        b.require(record["totals"]["net"] == charges[f"{key}_vs_{ref}"]["net"],
                  "Activation totals disagree with primary comparison")
    return results, reference, triggers, history
