"""How much could a perfect inspection be worth on each panel?

    python3 -B examples/inspection_oracle.py demo
    python3 -B examples/inspection_oracle.py write STUDY
    python3 -B examples/inspection_oracle.py verify STUDY

Offline upper bounds. A free signal is the only information available
before the decision to inspect. Every split signal incurs inspection on
all its occurrences. After inspection even an arbitrary action per request
is allowed. The setup fee is still shared across a proof file.

Report both the improvement at measured fees and the highest price at
which even a perfect answer could improve on the best cheap trigger.
"""
import argparse
from collections import deque
import csv
from fractions import Fraction
from itertools import groupby
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import inspection_demo as demo, inspection_experiment as study
else:
    import inspection_demo as demo
    import inspection_experiment as study

ip, b = study.ip, study.b
WIDTH = ip.WIDTH


def problem(files):
    queries = [dict(block=i, label=q.label, gross=ip.PRIZE*1000*q.proofs-q.work,
                    fee=q.inspection, bit=bool(q.yes)) for i, f in enumerate(files) for q in f.queries]
    b.require(all(t["fee"] > 0 for t in queries), "Zero inspection charge")
    return dict(queries=queries, cost=[f.setup for f in files])


def fees(data, uniform):
    out = [0]*WIDTH
    for q in data["queries"]:
        out[q["label"]] += 1 if uniform else q["fee"]
    return out


def account(data, active):
    """Base return before paying for distinctions, and the bins they require."""
    items, cost = data["queries"], data["cost"]
    ids = set(active)
    b.require(len(active) == len(ids) and ids <= set(range(len(items))), "Invalid activation")
    yes = {items[i]["label"] for i in ids}
    no = {q["label"] for i, q in enumerate(items) if i not in ids}
    split = sorted(yes & no)
    blocks = {items[i]["block"] for i in ids}
    gross = sum(items[i]["gross"] for i in ids)
    setup = sum(cost[k] for k in blocks)
    charge = sum(q["fee"] for q in items if q["label"] in split)
    checks = sum(q["label"] in split for q in items)
    return dict(base=gross-setup, setup=setup, inspection=charge, split=split, checks=checks,
                paid=len(blocks), activated=len(active))


def solve(data, price, uniform=False):
    """One integral flow, with two extra vertices per signal.

    A selected request forces its setup and its label's entrance vertex.
    A selected exit forces every request at that label. The only finite
    entrance-to-exit arc costs the whole inspection bill. A split cuts it.
    """
    num, den = price.numerator, price.denominator
    items, cost = data["queries"], data["cost"]
    blocks = len(items)
    enter = blocks + len(cost)
    leave = enter + WIDTH
    source, sink = leave + WIDTH, leave + WIDTH + 1
    arcs = [{} for _ in range(sink+1)]

    def edge(i, j, weight):
        arcs[i][j] = weight
        arcs[j][i] = 0

    cap = 1 + den*sum(max(0, q["gross"]) for q in items)
    for i, q in enumerate(items):
        weight = den*q["gross"]
        if weight > 0:
            edge(source, i, weight)
        elif weight < 0:
            edge(i, sink, -weight)
        edge(i, blocks+q["block"], cap)
        edge(i, enter+q["label"], cap)
        edge(leave+q["label"], i, cap)
    for k, c in enumerate(cost):
        edge(blocks+k, sink, den*c)
    for j, fee in enumerate(fees(data, uniform)):
        edge(enter+j, leave+j, num*fee)

    while True:
        queue = deque([source])
        parent = {source: source}
        while queue and sink not in parent:
            i = queue.popleft()
            for j, capacity in arcs[i].items():
                if capacity > 0 and j not in parent:
                    parent[j] = i
                    queue.append(j)
        if sink not in parent:
            break
        path = []
        j = sink
        while j != source:
            path.append((parent[j], j))
            j = parent[j]
        amount = min(arcs[x][y] for x, y in path)
        for x, y in path:
            arcs[x][y] -= amount
            arcs[y][x] += amount

    chosen, setup, tax = [], [], []
    for i, q in enumerate(items):
        if i in parent:
            chosen.append(i)
        setup.append(arcs[blocks+q["block"]][i])
        tax.append(arcs[enter+q["label"]][i] - arcs[i][leave+q["label"]])
    return dict(num=num, den=den, uniform=uniform, active=chosen, setup=setup, tax=tax)


def check(data, cert):
    """The dual has just two entries per request. No flow graph is needed."""
    den, num = cert["den"], cert["num"]
    price = fees(data, cert["uniform"])
    remaining = [den*c for c in data["cost"]]
    positive, total = [0]*WIDTH, [0]*WIDTH
    upper = 0
    b.require(b.nat(num) and b.nat(den) and den > 0, "Invalid price")
    for q, a, t in zip(data["queries"], cert["setup"], cert["tax"], strict=True):
        b.require(b.nat(a) and type(t) is int, "Invalid cost allocation")
        remaining[q["block"]] -= a
        positive[q["label"]] += max(0, t)
        total[q["label"]] += t
        upper += max(0, den*q["gross"] - a - t)
    b.require(all(c >= 0 for c in remaining) and not any(total)
              and all(x <= num*y for x, y in zip(positive, price, strict=True)), "Excess costs")
    result = account(data, cert["active"])
    b.require(upper == den*result["base"] - num*sum(price[j] for j in result["split"]),
              "Upper bound not attained")
    return result


def cheapest(data):
    """Maximize the return with the original cheap signal alone."""
    items = data["queries"]
    gross, seen = [0]*WIDTH, [set() for _ in data["cost"]]
    for q in items:
        gross[q["label"]] += q["gross"]
        seen[q["block"]].add(q["label"])
    fit = ip.ap.optimal(dict(gross=gross, seen=list(map(sorted, seen)), cost=data["cost"]))
    chosen = [i for i, q in enumerate(items) if q["label"] in fit["active"]]
    base = account(data, chosen)
    b.require(not base["split"] and fit["reward"] == base["base"], "Nonconstant trigger")
    return chosen


def boundary(data, free, cheap, uniform):
    """Maximize (base - best unsplit value) / fee exactly.

    A strict improvement raises the current lower bound to the ratio just
    witnessed. Only finitely many assignments exist. At equality the last
    improving assignment and the cheap baseline tie a common dual bound.
    """
    baseline = account(data, cheap)["base"]
    active, price, prior = free["active"], Fraction(0), None
    key = "checks" if uniform else "inspection"
    cert = dict(free, uniform=uniform)
    while True:
        score = check(data, cert)
        if score["base"]-price*score[key] == baseline:
            cert.update(active=cheap, witness=prior)
            check(data, cert)
            if prior is not None:
                tied = check(data, dict(cert, active=prior))
                b.require(tied[key] > 0, "Missing paid witness")
            else:
                b.require(price == 0, "Missing positive threshold")
            return cert
        b.require(score[key] > 0, "A constant plan improved the baseline")
        new = Fraction(score["base"]-baseline, score[key])
        b.require(new > price, "Stalled price search")
        price, prior = new, active
        cert = solve(data, price, uniform)
        active = cert["active"]


def structural_prices(table, data, cheap):
    """How cheap would this specific bit have to be?

    Each optimum is over all assignments to 32 refined signals. A common
    allocation proves the cheap plan and the final paid witness tie at
    the break-even price. This can be zero even for a perfect free fit.
    """
    chosen = {data["queries"][i]["label"] for i in cheap}
    constant = sorted(2*j+k for j in chosen for k in (0, 1))
    base = account(data, cheap)["base"]
    b.require(ip.evaluate(ip.line(table, constant)) == base, "Different cheap value")

    def solve_at(price, uniform, boundary):
        num, den = price.numerator, price.denominator
        weights = fees(data, uniform)
        scaled = dict(counts=[den*n for n in table["counts"]],
                      work=[den*x for x in table["work"]],
                      cost=[den*x for x in table["cost"]], seen=table["seen"],
                      inspection=[num*x for x in weights])
        problem = ip.reduction(scaled)
        cert = ip.ap.optimal(problem)
        ids = cert["active"]
        bill = ip.line(table, ids, free=True)
        total = ip.evaluate(bill)
        expense = sum(v for i, v in enumerate(weights) if ip.split(ids, i))
        b.require(cert["reward"] == den*total-num*expense >= den*base,
                  "Invalid charge for the structural bit")
        return (dict(num=num, den=den, uniform=uniform, boundary=boundary,
                     active=ids, allocation=cert["allocation"], witness=None),
                total, expense)

    def threshold(uniform):
        price = Fraction(0)
        witness = None
        while True:
            cert, total, expense = solve_at(price, uniform, True)
            if total-expense*price == base:
                cert.update(active=constant, witness=witness)
                return cert
            b.require(expense > 0, "Unpriced improved structural choice")
            update = Fraction(total-base, expense)
            b.require(update > price, "Stalled inspection price search")
            price, witness = update, cert["active"]

    free, first, _ = solve_at(Fraction(0), False, False)
    paid, gross, expense = solve_at(Fraction(1), False, False)
    factor, flat = (threshold(uniform) for uniform in (False, True))
    stats = dict(free=first, paid=gross-expense, multiplier=str(Fraction(factor["num"], factor["den"])),
                 per_call=str(Fraction(flat["num"], flat["den"])))
    return stats, [free, paid, factor, flat]

def panel(files):
    table = ip.panel(files)
    data = problem(files)
    cheap = cheapest(data)
    free, paid = (solve(data, Fraction(p)) for p in (0, 1))
    factor, flat = (boundary(data, free, cheap, u) for u in (False, True))
    raw, upper = check(data, free), check(data, paid)
    best = account(data, cheap)
    unrestricted = sum(max(0, sum(max(0, ip.PRIZE*1000*q.proofs-q.work)
                                  for q in f.queries)-f.setup) for f in files)
    structural = ip.solve(table)
    net = ip.evaluate(structural["bill"])
    after = upper["base"] - upper["inspection"]
    b.require(best["base"] <= net <= after <= raw["base"] == unrestricted
              and (after > best["base"]) == (factor["num"] > factor["den"]),
              "Inconsistent value bounds")

    def limit(cert):
        witness = cert["witness"]
        return dict(at=str(Fraction(cert["num"], cert["den"])),
                    witness=account(data, witness) if witness is not None else None)

    bit, certs = structural_prices(table, data, cheap)
    b.require(bit["paid"] == net and net <= bit["free"] <= raw["base"]
              and Fraction(bit["multiplier"]) <= Fraction(limit(factor)["at"])
              and Fraction(bit["per_call"]) <= Fraction(limit(flat)["at"]),
              "Structural bit exceeds perfect refinement")
    record = dict(bit=bit, files=len(files), requests=len(data["queries"]), cheap=best["base"],
                  structural=net, structural_active=structural["active"], free=raw["base"],
                  perfect=after, gain=after-best["base"], bill=upper,
                  multiplier=limit(factor), per_call=limit(flat))
    return record, dict(data, free=free, paid=paid, factor=factor, flat=flat, structural=certs)


def warning(files, trigger):
    """A single query at the first intended purchase, caching only the warning.

    This uses an observation unavailable to the original one-bit policy.
    Pay the recorded full query fee at that position, including on clear
    files. Give both alternatives free routing and storage in this replay.
    """
    rows = {}
    for f in files:
        calls = [q for q in f.queries if q.label in trigger]
        if not calls:
            continue
        first = calls[0]
        b.require(all(q.recursive == first.recursive for q in f.queries),
                  "A cached answer would change")
        gross = sum(ip.PRIZE*1000*q.proofs-q.work for q in calls)
        previous = gross-f.setup
        saved = -previous if first.recursive else 0
        guarded = 0 if first.recursive else previous
        change = guarded-first.inspection-previous
        b.require(first.inspection > 0 and change == saved-first.inspection, "Warning fee")
        rows[f.family] = dict(line=first.line, calls=len(calls), warned=bool(first.recursive),
                              before=previous, after=guarded-first.inspection, saved=saved,
                              fee=first.inspection, change=change,
                              added=[q.line for q in calls if first.recursive and q.proofs < 0],
                              lost=[q.line for q in calls if first.recursive and q.proofs > 0])
    saved = sum(r["saved"] for r in rows.values())
    charge = sum(r["fee"] for r in rows.values())
    previous = sum(r["before"] for r in rows.values())
    guarded = sum(r["after"] for r in rows.values())
    b.require(guarded-previous == saved-charge, "Unbalanced warning replay")
    return dict(queries=len(rows), warnings=sum(r["warned"] for r in rows.values()),
                added=sum(len(r["added"]) for r in rows.values()),
                lost=sum(len(r["lost"]) for r in rows.values()), before=previous, after=guarded,
                fee=charge, saved=saved, change=guarded-previous, files=rows,
                break_even=str(Fraction(saved, charge)) if charge and saved >= 0 else None)


def panels(root):
    """Combine the verified decision ledger with the development observations."""
    cases = study.development()
    answers = study.read_samples(root / "inspection/observe", cases)
    files = study.combine(lambda c: root / ("anchors" if c["prior"] else "dev"),
                          cases, study.ex.development(root), answers)
    for key in ("train", "val"):
        yield key, [f for f in files if f.split == key]
    fields = ("line", "signal", "hit", "recursive", "fee_if_checked", "extra_if_used",
              "work_if_used", "cites_if_used")
    with (root / "inspection/decisions.csv").open() as source:
        for key, rows in groupby(csv.DictReader(source), lambda x: x["panel"]):
            subset = []
            for family, group in groupby(rows, lambda x: x["family"]):
                records = list(group)
                cost, = {int(x["setup_if_paid"]) for x in records}
                requests = tuple(ip.Query(*(int(x[k]) for k in fields)) for x in records)
                subset.append(ip.File(family, "test", cost, requests))
            yield key, subset


def certify(path):
    subprocess.run(["lake", "env", "lean", "-j1", "--run", "examples/OracleCertificate.lean",
                    str(path.resolve())], cwd=b.ROOT, check=True)


def development():
    files, _ = demo.records(demo.LEDGER.read_text())
    demo.acquisition_study.run("lake", "build", "examples.OracleCertificate")
    cases = []
    for key in ("train", "val"):
        rec, cert = panel([f for f in files if f.split == key])
        cases.append(cert)
        print(key, "configured heartbeats over Direct", flush=True)
        for field in ("cheap", "structural", "perfect", "free"):
            print(f"Best {field:11} {rec[field]/1000:+12.3f}")
        factor, flat = (Fraction(rec[k]["at"]) for k in ("multiplier", "per_call"))
        bit = rec["bit"]
        print(f"Structural bit breaks even at {float(Fraction(bit['multiplier'])):.4f} times fees"
              f" or {float(Fraction(bit['per_call']))/1000:.3f} per call", flush=True)
        print(f"Perfect answer breaks even at {float(factor):.4f} times measured fees"
              f" or a uniform {float(flat)/1000:.3f} per query", flush=True)
    with TemporaryDirectory() as d:
        path = Path(d) / "oracle-cases.json"
        study.ex.persist(path, cases, True)
        certify(path)


def process(root, create):
    records, cases = {}, []
    model = json.loads((root / "inspection/policy.json").read_bytes())
    for key, files in panels(root):
        b.require(key not in records, "Noncontiguous panel")
        record, problem = panel(files)
        original = ip.simulate(files, model)
        record["warning"] = {}
        for name in ("shared", "repeated"):
            w = warning(files, model[name])
            b.require((w["before"], w["queries"]) == (original[name]["net"], original[name]["paid"]),
                      "Warning plan changed original purchases")
            record["warning"][name] = w
        records[key] = record
        cases.append(dict(problem, panel=key))
        print(key, record["requests"], "gross opportunity", record["free"]-record["cheap"],
              "after inspection", record["gain"], "raw heartbeats", flush=True)
    b.require(set(records) == {"train", "val", "second", *study.value.PANELS}, "Missing panel")
    out = root / "inspection"
    path = out / "oracle-cases.json"
    study.ex.persist(out / "oracle.json", records, create)
    study.ex.persist(path, cases, create)
    certify(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("demo", "write", "verify"))
    parser.add_argument("root", type=Path, nargs="?")
    args = parser.parse_args()
    if (args.action == "demo") == bool(args.root):
        parser.error("Only write and verify require a study directory")
    if args.action == "demo":
        development()
        return
    for i in (1, 2):
        process(args.root / f"replay{i}", args.action == "write")


if __name__ == "__main__":
    main()
