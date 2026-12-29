"""Where does a margin come from? Reconcile it to the actual central rotations.

The data loaders already check every receipt and source identity. These
breakdowns use exactly the same whole-block medians. On an even number
of rotations the two central copies each contribute one half, including
which setup and retry work accompanies the search. The rounding difference
is kept separate. Work, gains and awards are in raw heartbeats.
"""
from collections import Counter
import json

if __package__:
    from . import activation_experiment as act, option_policy as op
else:
    import activation_experiment as act
    import option_policy as op

b, p = act.b, act.p


def central(copies):
    totals = [sum(r["work"] for r in rows) for rows in copies]
    order = sorted(range(len(copies)), key=totals.__getitem__)
    n = len(order)
    b.require(n and all(len(x) == len(copies[0]) for x in copies), "Missing rotations")
    # Always take two, repeating the middle index for odd sample sizes.
    selected = [copies[order[j]] for j in ((n-1)//2, n//2)]

    def average(f):
        return [sum(f(r) for r in same) / 2 for same in zip(*selected, strict=True)]

    setup = sum(average(lambda r: r["setup"]))
    fee = sum(average(lambda r: r["fee"]))
    commands = average(lambda r: r["primary"]["work"] + (r.get("retry") or {}).get("work", 0))
    cost = sum(average(lambda r: r["work"]))
    other = cost - sum(commands) - fee - setup
    b.require(other >= 0 and 0 <= cost < 2**51 and 2*cost == sum(sorted(totals)[j]
              for j in ((n-1)//2, n//2)), "Cost accounting overflow")
    return dict(setup=setup, fee=fee, commands=commands, other=other,
                rounding=round(cost)-cost, work=round(cost), trials=totals)


def bills(root, rows, names):
    result = {name: {} for name in names}
    for r in rows:
        family = r["family"]
        log = root / family.replace("/", ".") / "trials.jsonl"
        b.require(b.sha(log) == r["digest"], "Replaced trials")
        groups = [[[] for _ in names] for _ in names]
        for line in log.read_text().splitlines()[:-1]:
            step = json.loads(line)
            groups[step["arm"]][step["rep"]].append(step)
        for name, copies in zip(names, groups, strict=True):
            arm = r["arms"][name]
            x = central(copies)
            b.require(x["work"] == arm["work"] and x["trials"] == arm["trials"]
                      and len(x["commands"]) == len(r["lines"]), "Wrong central bill")
            result[name][family] = dict(x, accepted=arm["accepted"], used=arm["used"])
    return result


def contrast(buyer, baseline):
    """Positive search savings favor the buyer. Positive charges count against it."""
    b.require(buyer.keys() == baseline.keys(), "Different populations")
    pieces, charges = {}, Counter()
    for category in ("added", "lost", "retained", "missed"):
        pieces[category] = dict(count=0, used=0, saved=0)
    for k, a in buyer.items():
        c = baseline[k]
        for j, (x, y) in enumerate(zip(a["commands"], c["commands"], strict=True), 1):
            ok, before = j in a["accepted"], j in c["accepted"]
            label = ("retained" if before else "added") if ok else ("lost" if before else "missed")
            pieces[label]["count"] += 1
            pieces[label]["used"] += j in a["used"]
            pieces[label]["saved"] += y-x
        for item in ("fee", "setup", "other", "rounding"):
            charges[item] += a[item]-c[item]
    award = 1000*p.policy.PRICE*(pieces["added"]["count"]-pieces["lost"]["count"])
    saved = sum(r["saved"] for r in pieces.values()) - sum(charges.values())
    net = award+saved
    actual = sum(p.policy.utility(buyer[k])-p.policy.utility(baseline[k]) for k in buyer)
    b.require(actual == net, "Raw decomposition does not recover the margin")
    return dict(attempts=pieces, extra_charges=dict(charges), award=award, saved=saved, net=actual,
                equal_miss_work=actual-pieces["missed"]["saved"])


def study(root, reference, triggers, options):
    block = bills(root / "test", reference, p.FIXED + p.LIVE)
    trigger = bills(root / "activation/test", triggers, act.ARMS)
    history = bills(root / "option/test", options, op.ARMS)
    pairs = {}
    for name, base in (("buy", "pass"), ("buy", "direct"), ("rescue", "pass"),
                       ("pass", "direct"), ("portfolio", "direct"), ("binary", "pass"),
                       ("gate", "pass")):
        pairs[f"{name}_vs_{base}"] = contrast(block[name], block[base])
    for base in ("matched", "direct", "repeated", "sunk"):
        pairs[f"shared_vs_{base}"] = contrast(trigger["shared"], trigger[base])
    pairs["shared_vs_block_direct"] = contrast(trigger["shared"], block["direct"])
    for base in op.ARMS[1:]:
        pairs[f"option_vs_{base}"] = contrast(history["option"], history[base])
    pairs["option_vs_direct"] = contrast(history["option"], block["direct"])
    pairs["option_vs_shared"] = contrast(history["option"], trigger["shared"])
    return pairs
