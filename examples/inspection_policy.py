"""Fit the decision to purchase a structural check, then a lemma.

Each term is in raw heartbeats. The reward per additional proof is given
in configured heartbeats (1,000 raw). Work and proof counts remain separate.
"""
from dataclasses import dataclass
from fractions import Fraction
import json
from statistics import median

if __package__:
    from . import activation_policy as ap, request_benchmark as req
else:
    import activation_policy as ap
    import request_benchmark as req

ex, b = ap.ex, ap.b
p = ex.p
WIDTH = 16
PRIZE = p.policy.PRICE
ARMS = ("shared", "repeated", "inspect", "free", "eager", "matched", "rule")


def checked(answer):
    b.require(isinstance(answer, dict) and set(answer) == {"hit", "recursive"}
              and all(type(x) is bool for x in answer.values()), "Invalid structural observation")
    return answer["hit"] and not answer["recursive"]


def split(active, j):
    return (2*j in active) != (2*j+1 in active)


def validate(model):
    """The two old triggers use only the cheap signal, the others use pairs."""
    if model is None:
        return
    b.require(set(model) == {"shared", "repeated", "inspect", "free"}, "Wrong models")
    for key, ids in model.items():
        width = WIDTH if key in ("shared", "repeated") else 2*WIDTH
        b.require(ids == sorted(set(ids)) and all(b.nat(i) and i < width for i in ids),
                  "Invalid inspection trigger")
    b.require(set(model["repeated"]) <= set(model["shared"]), "Reversed cheap triggers")


def observations(case, rows):
    n = len(case["plan"]["goals"])
    b.require(len(rows) == 3*(n-1)+1 and rows[-1] == {"verified": n}, "Missing type check")
    samples = []
    for i in range(1, n):
        copies = rows[3*i-3:3*i]
        for k, row in enumerate(copies):
            checked(row["answer"])
            b.require(row["index"] == i and row["sample"] == k
                      and row["answer"] == copies[0]["answer"] and b.nat(row["inspection"])
                      and row["inspection"] > 0, "Missing or unstable inspection")
        samples.append((copies[0]["answer"], median(c["inspection"] for c in copies)))
    b.require(len({a["recursive"] for a, _ in samples}) == 1, "Inconsistent rule classification")
    return samples


def instruction(model, name, j, yes):
    """Return whether to inspect, and the action after obtaining any required reply."""
    if name in ("shared", "repeated"):
        return False, 2 if j in model[name] else 0
    if name == "rule":
        return True, 2 if yes else 0
    ids = model["free" if name == "free" else "inspect"]
    call = name == "eager" or split(ids, j)
    action = 1 if name == "matched" else 2
    return call, action if 2*j+yes in ids else 0


def decode(case, model, rows):
    if model is None:
        return observations(case, rows)
    # The rule control always observes both parts. Verify every other
    # account independently, including unobserved answers on skipped calls.
    reference = {r["index"]: r["answer"] for r in rows[:-1] if r["arm"] == ARMS.index("rule")}
    answers = [reference[i] for i in range(1, len(case["plan"]["goals"]))]
    for a in answers:
        checked(a)
    b.require(len({a["recursive"] for a in answers}) == 1, "Rule classification drift")

    def reconstruct(m, name, goals, copies):
        decisions, called = [], []
        for i, (g, row, answer) in enumerate(zip(goals[1:], copies, answers, strict=True), 1):
            yes = checked(answer)
            j = ap.signal(2, goals[0]["header"], g["header"], i)
            call, action = instruction(m, name, j, yes)
            if call:
                checked(row["answer"])
                called.append(i)
            fee = row["inspection"]
            b.require(b.nat(fee) and (fee > 0) == call and fee <= row["fee"]
                      and row["answer"] == (answer if call else None),
                      "Unpaid, incorrect or unnecessary inspection")
            decisions.append((action, int(yes) if name == "rule" else j))
        status, bills = req.account(copies, decisions)
        status["calls"] = called
        bills["inspection"] = sum(r["inspection"] for r in copies)
        return status, bills

    arms = req.decode(case, model, rows, ARMS, reconstruct)
    arms["rule"]["answers"] = answers
    b.require(arms["inspect"]["active"] == arms["matched"]["active"] == arms["eager"]["active"]
              and arms["inspect"]["calls"] == arms["matched"]["calls"],
              "Mismatch in paired controls")
    return arms


runner = req.Runner("examples/InspectionBenchmark.lean", validate, decode)


@dataclass(frozen=True)
class Query:
    line: int
    label: int
    hit: bool
    recursive: bool
    inspection: int
    proofs: int
    work: int
    used: bool

    @property
    def yes(self):
        return self.hit and not self.recursive

    @property
    def signal(self):
        return 2*self.label + self.yes


@dataclass(frozen=True)
class File:
    family: str
    split: str
    setup: int
    queries: tuple


def ledger(case, path, fixed, samples):
    """Counterfactual command costs on the two original plans. Bill setup once."""
    goals = case["plan"]["goals"]
    rows = [json.loads(s) for s in (path / "trials.jsonl").read_text().splitlines()][:-1]
    direct, buy = (fixed[name] for name in ("direct", "buy"))
    queries = []
    for i, (g, (answer, fee)) in enumerate(zip(goals[1:], samples, strict=True), 1):
        j = ap.signal(2, goals[0]["header"], g["header"], i)
        proofs = int(i in buy["accepted"]) - int(i in direct["accepted"])

        def command(arm):
            return round(median(r["primary"]["work"] for r in rows
                                if r["arm"] == arm and r["index"] == i))

        queries.append(Query(g["line"], j, answer["hit"], answer["recursive"], fee, proofs,
                             command(2) - command(0), i in buy["used"]))
    return File(case["family"], case["split"], buy["setup"], tuple(queries))


def panel(files):
    """Aggregate both outcomes and the cost of consulting the extra bit."""
    counts, work, inspection = [0]*(2*WIDTH), [0]*(2*WIDTH), [0]*WIDTH
    costs, seen = [], []
    b.require(files and len({f.family for f in files}) == len(files), "Missing or duplicate file")
    for f in files:
        b.require(f.queries and b.nat(f.setup), "Invalid setup")
        costs.append(f.setup)
        seen.append(sorted({q.signal for q in f.queries}))
        for q in f.queries:
            b.require(b.nat(q.label) and q.label < WIDTH and b.nat(q.inspection), "Invalid query")
            counts[q.signal] += q.proofs
            work[q.signal] += q.work
            inspection[q.label] += q.inspection
    return dict(counts=counts, work=work, inspection=inspection, cost=costs, seen=seen)


def line(table, active, *, free=False):
    """An affine total return with separate proof count and work components."""
    selected = set(active)
    return dict(extra=sum(table["counts"][s] for s in active),
                work=sum(table["work"][s] for s in active),
                setup=sum(c for c, ids in zip(table["cost"], table["seen"], strict=True)
                          if not selected.isdisjoint(ids)),
                inspection=0 if free else sum(fee for j, fee in enumerate(table["inspection"])
                                              if split(active, j)))


def expense(row):
    return row["work"] + row["setup"] + row["inspection"]


def evaluate(row, price=PRIZE):
    return 1000*price*row["extra"] - expense(row)


def reduction(table, price=PRIZE, free=False):
    """A charge d for an exclusive choice equals twice d for a nonempty
    choice less d per selected alternative. Clear the price denominator."""
    num, den = price.numerator, price.denominator
    gross = [1000*num*n-den*w for n, w in zip(table["counts"], table["work"], strict=True)]
    costs = [den*c for c in table["cost"]]
    fees = [0 if free else den*c for c in table["inspection"]]
    seen = table["seen"] + [[2*j, 2*j+1] for j in range(WIDTH)]
    return dict(gross=[g + fees[i//2] for i, g in enumerate(gross)],
                cost=costs + [2*d for d in fees], seen=seen)


def solve(table, price=PRIZE, *, free=False):
    """Certify both maximal return and the tie break to a least trigger.

    For the second certificate multiply integer utility by width+1, then
    subtract one per selected signal. This preserves every strict comparison.
    """
    network = reduction(table, price, free)
    cert = ap.optimal(network)
    active = cert["active"]
    scale = 2*WIDTH+1
    small = dict(seen=network["seen"], cost=[scale*c for c in network["cost"]],
                 gross=[scale*g-1 for g in network["gross"]])
    tie = ap.optimal(small)
    bill = line(table, active, free=free)
    reward = evaluate(bill, price)*price.denominator
    b.require(tie["active"] == active and reward == cert["reward"]
              and tie["reward"] == scale*reward-len(active), "Bad reduction or tie break")
    return dict(num=price.numerator, den=price.denominator, free=free, bill=bill,
                active=active, allocation=cert["allocation"], tie=tie["allocation"])


def path(table, ceiling=5000):
    """Exact upper envelope. At the intersection of two endpoint winners,
    a strictly better action splits the interval. Otherwise their endpoint
    certificates also certify both winners at the intersection.
    """
    b.require(all(x >= 0 for x in table["counts"]) and b.nat(ceiling) and ceiling > 0,
              "Comparative statics need nonnegative extra proof counts and a positive range")
    samples = {}

    def fit(price):
        if price not in samples:
            samples[price] = solve(table, price)
        return samples[price]

    def segments(left, right):
        a, z = fit(left), fit(right)
        u, v = a["bill"], z["bill"]
        if a["active"] == z["active"]:
            return [(left, right, a)]
        b.require(set(a["active"]) < set(z["active"]) and u["extra"] < v["extra"],
                  "Non-nested price response")
        meet = Fraction(expense(v)-expense(u), 1000*(v["extra"]-u["extra"]))
        b.require(left <= meet < right, "Endpoints do not bracket a transition")
        mid = fit(meet)
        if evaluate(mid["bill"], meet) == evaluate(u, meet):
            b.require(mid["active"] == a["active"], "Incorrect lower-price tie break")
            return [(left, meet, a), (meet, right, z)]
        b.require(left < meet and evaluate(mid["bill"], meet) > evaluate(u, meet),
                  "No interval refinement")
        return segments(left, meet) + segments(meet, right)

    pieces = []
    for lo, hi, a in segments(Fraction(0), Fraction(ceiling)):
        if pieces and pieces[-1]["active"] == a["active"]:
            pieces[-1]["end"] = str(hi)
        else:
            pieces.append(dict(start=str(lo), end=str(hi), active=a["active"], bill=a["bill"]))
    endpoints = {Fraction(c[k]) for c in pieces for k in ("start", "end")}
    for item in pieces:
        for k in ("start", "end"):
            x = Fraction(item[k])
            b.require(evaluate(item["bill"], x) == evaluate(fit(x)["bill"], x),
                      "Nonoptimal at endpoint")
    return dict(segments=pieces, witnesses=[fit(q) for q in sorted(endpoints)])


def fit(files, previous):
    train = [f for f in files if f.split == "train"]
    val = [f for f in files if f.split == "val"]
    b.require(len(train) == 103 and len(val) == 17 and len(files) == 120
              and previous["scope"] == 2, "Unexpected development sample or vocabulary")
    b.require(all(q.proofs >= 0 for f in train for q in f.queries), "A training proof was lost")
    table = panel(train)
    paid, free = solve(table), solve(table, free=True)
    model = dict(shared=previous["shared"], repeated=previous["repeated"],
                 inspect=paid["active"], free=free["active"])
    validate(model)
    cheap = [2*j+k for j in model["shared"] for k in range(2)]
    b.require(evaluate(paid["bill"]) >= evaluate(line(table, cheap)),
              "Optional inspection reduced training value")
    return dict(table=table, model=model, paid=paid, free=free,
                path=path(table), training=simulate(train, model), validation=simulate(val, model))


def simulate(files, model):
    """Reprice the chosen actions in paired command medians. All diagnostics
    here omit cheap signal work and routing. The live trial includes both."""
    table = panel(files)
    rows = {}
    for name in ("shared", "repeated", "inspect", "free", "eager", "rule"):
        active = [s for s in range(2*WIDTH)
                  if instruction(model, name, s//2, bool(s % 2))[1] == 2]
        calls = [j for j in range(WIDTH) if instruction(model, name, j, False)[0]]
        bill = line(table, active)
        bill["inspection"] = sum(table["inspection"][j] for j in calls)
        selected = [q for f in files for q in f.queries if q.signal in active]
        rows[name] = dict(active=active, bins=calls, bill=bill, net=evaluate(bill),
                          checks=sum(q.label in calls for f in files for q in f.queries),
                          uses=len(selected), cited=sum(q.used for q in selected),
                          added=sum(q.proofs > 0 for q in selected),
                          lost=sum(q.proofs < 0 for q in selected),
                          paid=sum(any(q.signal in active for q in f.queries) for f in files))
    return rows
