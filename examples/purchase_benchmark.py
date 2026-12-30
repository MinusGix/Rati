"""Replay a supplied offer, then verify every test, decision, charge and proof."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
from statistics import median
import subprocess

if __package__:
    from . import residual_benchmark as b, purchase_policy as policy
else:
    import residual_benchmark as b
    import purchase_policy as policy

FIXED = ("direct", "pass", "buy", "rescue")
LIVE = ("portfolio", "binary", "gate")
MENUS = ((0, 1, 2, 3), (1, 2), (1, 3))
MARKER = "theorem ratiMarker : True := by trivial\n"


def files(plan, models):
    src = b.sources.MATHLIB / (plan["source"].removeprefix("Mathlib.").replace(".", "/") + ".lean")
    b.require(b.sha(src) == plan["sha256"] and plan["cap"] == 200000, "Source or cap changed")
    goals = plan["goals"]
    b.require(len(goals) >= 2 and [g["offset"] for g in goals] == list(range(len(goals)))
              and all(g["line"] < h["start"] for g, h in zip(goals, goals[1:])), "Goal order")
    if models:
        b.require(len(models) == len(MENUS), "Missing models")
        for m, menu in zip(models, MENUS, strict=True):
            policy.validate(m, menu)
    requests = [b.dump(dict(header=g["header"], predicate=p)) for g, p in
                zip(goals, plan["predicates"], strict=True)]
    start = goals[0]["start"]
    prefix = "".join(src.read_text().splitlines(keepends=True)[:start-1])
    inputs = {"prefix.lean": prefix + MARKER, "offer.json": requests[0],
              "proof.txt": plan["suppliedProof"], "requests.jsonl": "".join(requests[1:]),
              "goals.json": b.dump(goals), "models.json": b.dump(models)}
    return inputs, [plan["source"], str(src), str(start)]


def collect(out, plan, models=()):
    inputs, args = files(plan, models)
    if (out / "trials.jsonl").is_file():
        read_block(out, plan, models)
        print("Verified", out.name, flush=True)
        return
    out.mkdir(parents=True, exist_ok=False)
    for name, content in inputs.items():
        (out / name).write_text(content)
    cmd = ["lake", "env", "lean", "-j1", "--run", "examples/PurchaseBenchmark.lean",
           str(out.resolve()), *args]
    p = subprocess.run(cmd, cwd=b.ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode:
        (out / "error.log").write_text(p.stdout)
        raise RuntimeError(f"{out.name}: {p.stdout[-1200:]}")
    rows = [json.loads(s[3:]) for s in p.stdout.splitlines() if s.startswith("C1 ")]
    (out / "trials.jsonl").write_text("".join(map(b.dump, rows)))
    decode(plan, rows, models)
    print("Checked", out.name, flush=True)


def measure(root, cases, models, jobs):
    root.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(lambda x: collect(root / x["family"].replace("/", "."), x["plan"], models),
                      cases))


def check_receipt(t, paid):
    b.require(type(t["used"]) is bool and (not t["used"] or paid and t["status"] == "accepted")
              and t["status"] in ("accepted", "failure", "depth", "capped")
              and b.nat(t["work"]) and t["work"] > 0 and isinstance(t["message"], str)
              and bool(t["message"]) == (t["status"] != "accepted"), "Invalid proof receipt")


def account(rows, arm, goals, models):
    """Reconstruct one causal history. Only its own first miss may open the gate."""
    action = arm if arm < 4 else 1
    choice = decision = purchase = None
    accepted, used, primary, retry, constrained = [], [], [], [], []
    for j, (r, goal) in enumerate(zip(rows, goals[1:], strict=True), 1):
        a, c = r["primary"], r["retry"]
        missed = a["status"] != "accepted"
        visible = (arm in (4, 5) and j == 1) or (arm == 6 and missed and decision is None)
        if visible:
            decision = j
            x = policy.observe(goals[0]["header"], goal["header"], index=j)
            action, choice = policy.choose(models[arm-4], x)
            b.require(r["leaf"] == choice and r["observation"] == x and r["fee"] > 0,
                      "Policy or observation changed")
        else:
            b.require(r["leaf"] is None and r["observation"] is None and r["fee"] == 0,
                      "Unexpected decision")
        need = action == 3 and missed
        new = purchase is None and (need or action == 2)
        if new:
            purchase = j
        b.require((r["setup"] > 0) == new and r["paid"] is (purchase is not None)
                  and r["action"] == action and (c is not None) == need, "Bad purchase or retry")
        check_receipt(a, action == 2)
        primary.append(a["status"])
        if a["status"] in ("depth", "capped"):
            constrained.append([j, "primary", a["status"]])
        if c is not None:
            check_receipt(c, True)
            retry.append([j, c["status"]])
            if c["status"] in ("depth", "capped"):
                constrained.append([j, "retry", c["status"]])
        ok = not missed or c is not None and c["status"] == "accepted"
        if ok:
            accepted.append(j)
        if a["used"] or c is not None and c["used"]:
            used.append(j)
        b.require(all(b.nat(r[k]) for k in ("work", "fee", "setup")) and
                  r["work"] >= r["setup"] + r["fee"] + a["work"] + (c["work"] if c else 0),
                  "Unpaid work")
    status = dict(accepted=accepted, used=used, primary=primary, retry=retry,
                  purchase=purchase, action=action, leaf=choice, decision=decision,
                  constrained=constrained)
    return status, {k: sum(r[k] for r in rows) for k in ("work", "fee", "setup")}


def decode(plan, rows, models=()):
    goals = plan["goals"]
    arms = FIXED + (LIVE if models else ())
    n = len(arms)
    b.require(len(rows) == (len(goals)-1)*n*n+1 and rows[-1] == {"verified": len(goals)},
              "Missing trial or final source check")
    grouped = [[[] for _ in arms] for _ in arms]
    records = iter(rows)
    for index in range(1, len(goals)):
        for rep in range(n):
            for pos in range(n):
                arm = (rep + pos + index) % n
                r = next(records)
                b.require((r["index"], r["arm"], r["rep"], r["position"]) == (index, arm, rep, pos),
                          "Incorrect trial rotation")
                grouped[arm][rep].append(r)
    results = {}
    for i, k in enumerate(arms):
        outcomes = [account(rs, i, goals, models) for rs in grouped[i]]
        flags = outcomes[0][0]
        b.require(all(f == flags for f, _ in outcomes), f"Unstable {k} result")
        charges = {key: round(median(c[key] for _, c in outcomes)) for key in outcomes[0][1]}
        results[k] = dict(flags, **charges, trials=[c["work"] for _, c in outcomes])
    b.require(results["rescue"]["primary"] == results["pass"]["primary"],
              "Rescue changed unassisted result")
    for k in LIVE if models else ():
        chosen = results[k]
        ref = results[FIXED[chosen["action"]]]
        for attr in ("accepted", "used", "purchase", "primary", "retry"):
            b.require(chosen[attr] == ref[attr], f"Live decision disagrees with control on {attr}")
    return results

def read_block(block, plan, models):
    inputs, _ = files(plan, models)
    log = block / "trials.jsonl"
    b.require(set(block.iterdir()) == {log, *(block / name for name in inputs)}
              and all((block / k).read_text() == v for k, v in inputs.items()),
              f"Input mismatch in {block.name}")
    rows = [json.loads(line) for line in log.read_text().splitlines()]
    return decode(plan, rows, models), b.sha(log)


def load(root, cases, models=()):
    records = []
    b.require(set(root.iterdir()) == {root / x["family"].replace("/", ".") for x in cases},
              "Missing or unexpected block")
    for x in cases:
        family, plan = x["family"], x["plan"]
        block = root / family.replace("/", ".")
        results, digest = read_block(block, plan, models)
        first_miss = next((j for j, t in enumerate(results["pass"]["primary"], 1)
                           if t != "accepted"), None)
        goals = plan["goals"]
        offer = goals[0]["header"]

        def features(j):
            return policy.observe(offer, goals[j]["header"], index=j) if j else None

        records.append(dict(family=family, group=x["group"], split=x["split"], prior=x["prior"],
                            lines=[g["line"] for g in goals[1:]], first=features(1),
                            gate=features(first_miss), arms=results, digest=digest))
    return records
