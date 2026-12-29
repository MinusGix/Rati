"""When can any distribution of files make a particular distinction valuable?

Commit at the first request to Buy for the whole file or to Direct. A paid
observation can be decoded in either direction. All arithmetic is exact.
"""
from fractions import Fraction as Q
from itertools import product
import subprocess

if __package__:
    from . import inspection_policy as ip
else:
    import inspection_policy as ip

b = ip.b
PLANS = ("decline", "buy", "yes", "no")


def offers(cases, controls, samples, reference="direct"):
    result = []
    for c, raw, obs in zip(cases, controls, samples, strict=True):
        b.require(c["family"] == raw["family"] == obs["family"], "Offer sampling changed")
        first, goal = c["plan"]["goals"][:2]
        j = ip.ap.signal(2, first["header"], goal["header"], 1)
        answer, fee = obs["arms"][0]
        buy, base = raw["arms"]["buy"], raw["arms"][reference]
        a, d = set(buy["accepted"]), set(base["accepted"])
        gain = ip.p.policy.utility(buy)-ip.p.policy.utility(base)
        result.append(dict(family=c["family"], signal=j, inspection=fee, yes=ip.checked(answer),
                           gain=gain, added=len(a-d), lost=len(d-a)))
    return result


def ratio(x):
    return dict(num=x.numerator, den=x.denominator)


def score(rows, plans):
    total = charged = purchases = queries = added = lost = 0
    for row in rows:
        plan = plans[row["signal"]]
        b.require(plan in PLANS, "Unknown decoding plan")
        if plan in ("yes", "no"):
            queries += 1
            charged += row["inspection"]
        if plan == "buy" or plan == ("yes" if row["yes"] else "no"):
            purchases += 1
            total += row["gain"]
            added += row["added"]
            lost += row["lost"]
    return dict(net=total-charged, inspections=queries, fee=charged, paid=purchases,
                added=added, lost=lost)


def choose(rows):
    """Equal weight per training file. On ties prefer the first plan."""
    result = dict(cheap=[], optional=[])
    for j in range(ip.WIDTH):
        group = [x for x in rows if x["signal"] == j]
        values = {k: score(group, [k]*ip.WIDTH)["net"] for k in PLANS}
        result["cheap"].append(max(PLANS[:2], key=values.get))
        result["optional"].append(max(PLANS, key=values.get))
    return result


def coin(rows, orientation, delta):
    """Simulate the paid decoder up to a single additive allowance in each state."""
    lo, hi = Q(0), Q(1)
    for x in rows:
        answer = int(x["yes"] == orientation)
        g = x["gain"]
        if g > 0:
            lo = max(lo, answer - (x["inspection"]+delta)/g)
        elif g < 0:
            hi = min(hi, answer - (x["inspection"]+delta)/g)
    b.require(lo <= hi, "No dominating coin at claimed bound")
    return ratio(lo)


def cell(j, rows):
    """One opposing pair witnesses the lower bound. Two coins cover the
    two deterministic nonconstant decoders simultaneously on every state.
    """
    b.require(rows and all(x["signal"] == j and b.nat(x["inspection"]) for x in rows),
              "Invalid cell")
    positive = [i for i, x in enumerate(rows) if x["gain"] > 0]
    negative = [i for i, x in enumerate(rows) if x["gain"] < 0]
    opposed = len(positive)*len(negative)
    separated = affordable = 0
    best, witness = Q(0), None
    for i, k in product(positive, negative):
        x, y = rows[i], rows[k]
        if x["yes"] == y["yes"]:
            continue
        separated += 1
        v, u = x["gain"], -y["gain"]
        charge = Q(x["inspection"], v) + Q(y["inspection"], u)
        if charge >= 1:
            continue
        affordable += 1
        net = (1-charge)*Q(u*v, u+v)
        if net > best:
            best = net
            witness = dict(pos=i, neg=k, buy_on=x["yes"], positive_mass=ratio(Q(u, u+v)),
                           noise_below=ratio((1-charge)/2))
    return dict(signal=j, offers=rows, opposed=opposed, separated=separated, affordable=affordable,
                best=ratio(best), witness=witness, coins=[coin(rows, b, best) for b in (False, True)])


def study(rows, model):
    b.require(rows and len({x["family"] for x in rows}) == len(rows)
              and all(b.nat(x["signal"]) and x["signal"] < ip.WIDTH for x in rows),
              "Missing or duplicate offers")
    cells = [cell(j, [x for x in rows if x["signal"] == j]) for j in sorted({x["signal"] for x in rows})]
    empirical = choose(rows)
    cheap, optional = (score(rows, empirical[k]) for k in ("cheap", "optional"))
    gain = optional["net"]-cheap["net"]
    b.require(0 <= gain <= sum(len(c["offers"])*Q(c["best"]["num"], c["best"]["den"])
                               for c in cells), "Empirical value exceeds best prior")
    return dict(cells=cells, empirical=dict(cheap=cheap, optional=optional, gain=gain,
                                          model=empirical),
                learned={k: score(rows, model[k]) for k in ("cheap", "optional")},
                opposed=sum(c["opposed"] for c in cells), separated=sum(c["separated"] for c in cells),
                affordable=sum(c["affordable"] for c in cells),
                bins=sum(c["witness"] is not None for c in cells))


def motivating(cases, controls, samples):
    """The first pair prompting the analysis, also with Pass as fallback."""
    pair = {"Computability/Primrec/Basic", "Topology/Compactness/CountablyCompact"}
    result = {}
    for key in ("direct", "pass"):
        items = [r for r in offers(cases, controls, samples, key) if r["family"] in pair]
        b.require(len(items) == 2, "Missing original pair")
        result[key] = cell(7, items)
    return result


def certify(out, panels, example, create):
    cells = [c for study in panels.values() for c in study["cells"]] + list(example.values())
    path = out / "opposed.json"
    ip.ex.persist(path, cells, create)
    subprocess.run(["lake", "env", "lean", "-j1", "--run", "examples/InspectionPair.lean",
                    str(path.resolve())], cwd=b.ROOT, check=True)
