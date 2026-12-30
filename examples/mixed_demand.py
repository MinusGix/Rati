"""Matched online streams. Build examples.MixedDemand and run from the repository root.

    python3 -B examples/mixed_demand.py run NEW_DIRECTORY --jobs 2
    python3 -B examples/mixed_demand.py verify DIRECTORY

The two orders of each mixed block swap two requests. They have identical
demand by construction. Check dual statements against Mathlib's generated
declarations, including the order of every implicit parameter.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import json
import re
import os
from pathlib import Path
from statistics import median
import subprocess

if __package__:
    from . import bundle_search as bundle, residual_benchmark as b
else:
    import bundle_search as bundle
    import residual_benchmark as b

ARMS = ("pass", "all", "join", "meet", "pair", "first", "each", "after")
N = len(ARMS)
J, M = "Max.max", "Min.min"
FIN = (275, 277, 279, 282, 285, 288, 291, 294)
MARKER = "theorem ratiMarker : True := by trivial\n"


def dual(line, header):
    t = header.replace("⊔", "⊓")
    if line <= 134:
        left, right = t.split(" ↔ ")
        return left + " ↔ " + " ≤ ".join(reversed(right.split(" ≤ ")))
    # to_dual also moves the explicit binder before h₁ on these two lines.
    return {146: " (h₁ : b ≤ a) (h₂ : d ≤ c) : b ⊓ d ≤ a ⊓ c",
            153: " (c) (h₁ : b ≤ a) : c ⊓ b ≤ c ⊓ a",
            157: " (c) (h₁ : b ≤ a) : b ⊓ c ≤ a ⊓ c"}.get(line, t)


def streams():
    joins, meets = [], []
    for g in next(bundle.configs(True))["plan"]["goals"][1:]:
        n, h, k = g["line"], g["header"], g["target"]
        binders = " {a b c d : α}" if n == 146 else (" {a b : α}" if n < 161 else "")
        joins.append((k, " [SemilatticeSup α]" + binders + h))
        meets.append((k.replace("sup", "inf"), " [SemilatticeInf α]" + binders + dual(n, h)))
    yield "join20", joins
    yield "meet20", meets
    for size in (19, 10, 1):
        j, m = joins[:size], meets[:20-size]
        tail = [a[i] for i in range(1, max(len(j), len(m))) for a in (j, m) if i < len(a)]
        yield f"join{size}-join", [j[0], m[0], *tail]
        yield f"join{size}-meet", [m[0], j[0], *tail]
    _, lines, _ = source(True)
    finset = []
    for i in FIN:
        _, name, tail = lines[i-1].split(" :=", 1)[0].split(" ", 2)
        finset.append(("Finset." + name, " " + tail))
    yield "finset-meet", finset
    swapped = finset.copy()
    swapped[0], swapped[6] = swapped[6], swapped[0]
    yield "finset-join", swapped


def source(finset):
    family, digest, _ = bundle.SOURCES[2 if finset else 0]
    path = b.sources.MATHLIB / (family + ".lean")
    b.require(b.sha(path) == digest, "Mathlib source changed")
    lines = path.read_text().splitlines()
    prefix = lines[:268] if finset else lines[:115] + ["end SemilatticeSup"]
    return "Mathlib." + family.replace("/", "."), lines, prefix


def files(key, items):
    mod, lines, prefix = source(key.startswith("finset"))
    commands = [dict(header=h, predicate=bundle.source_reuse.signature(h, infer=True))
                for _, h in items]
    data = {"prefix.lean": "\n".join(prefix) + "\n" + MARKER,
            "check.lean": "\n".join(lines) + "\n" + MARKER,
            "requests.jsonl": "".join(map(b.dump, commands)),
            "names.json": b.dump([name for name, _ in items])}
    return data, [mod, len(prefix)+1, len(lines)+1]


def collect(out, key, items, rounds=N):
    dest = out / key
    dest.mkdir(parents=True, exist_ok=False)
    data, (mod, start, end) = files(key, items)
    for name, text in data.items():
        (dest / name).write_text(text)
    dest = dest.resolve()
    cmd = ["lake", "env", "lean", "-j1", "--run", "examples/MixedDemand.lean",
           dest / "prefix.lean", mod, dest / "requests.jsonl", dest / "check.lean",
           dest / "names.json", str(start), str(end), str(rounds)]
    p = subprocess.run(cmd, cwd=b.ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"{key}: {p.stdout[-1600:]}")
    log = "".join(b.dump(json.loads(s[3:])) for s in p.stdout.splitlines() if s.startswith("C1 "))
    (dest / "trials.jsonl").write_text(log)
    print(key, "measured", flush=True)


def purchase(arm, ops):
    allowed = {"all": ops, "join": [J], "meet": [M], "pair": [J, M]}
    return [i for i, op in enumerate(ops) if op in allowed.get(arm, [])]


def charge(hb):
    return b.nat(hb) and hb > 0


def decode(items, rows):
    """Reconstruct every account independently from the request stream."""
    b.require(len(rows) == N*N*(1+2*len(items))+1, "Incomplete stream")
    it = iter(rows)
    ops, rules = rows[0]["ops"], rows[0]["rules"]
    expected = [M, J] if items[0][0].startswith("Finset.") else [
        M, J, "SemilatticeSup.sup", "SemilatticeInf.inf"]
    b.require(sorted(ops) == sorted(expected) and len(ops) == len(rules)
              and all(len(set(r)) == 3 for r in rules), "Changed generator output")
    inventory = [f"ratiMined{i}" for i in range(len(rules))]
    openings = {arm: [] for arm in ARMS}
    state = {a: purchase(a, ops) for a in ARMS}

    def check(r, phase, a, rep, pos, tried):
        b.require((r["phase"], r["arm"], r["repeat"], r["position"]) == (phase, a, rep, pos)
                  and r["tried"] == tried and r["helpers"] == [inventory[i] for i in tried],
                  f"Unexpected purchase or schedule for {a}")

    for rep in range(N):
        for pos in range(N):
            row = next(it)
            a = ARMS[(rep+pos) % N]
            check(row, "open", a, rep, pos, state[a])
            b.require(row["ops"] == ops and row["rules"] == rules and charge(row["heartbeats"]),
                      "Unstable discovery or missing charge")
            openings[a].append(row["heartbeats"])
    runs = {a: costs.copy() for a, costs in openings.items()}
    arms = {a: dict(setup=round(median(v)), accepted=[], used={}, inspect=[], work=[], before=[],
                    after=[]) for a, v in openings.items()}
    sequence = []
    for index, (target, header) in enumerate(items):
        visible = [symbol for symbol, sign in ((J, "⊔"), (M, "⊓"), (J, "∪"), (M, "∩"))
                   if sign in header]
        b.require(len(visible) == 1, "Need one operation")
        sequence.append(visible[0])
        selected = [ops.index(visible[0])]
        after = {}
        parts = {a: [] for a in ARMS}
        for rep in range(N):
            for pos in range(N):
                a = ARMS[(rep+pos+index) % N]
                later, step = next(it), next(it)
                inspect = (a == "first" and index == 0) or (a == "each" and len(state[a]) < len(ops))
                before = list(dict.fromkeys(state[a] + (selected if inspect else [])))
                after[a] = list(dict.fromkeys(before + (selected if a == "after" else [])))
                check(step, "step", a, rep, pos, after[a])
                b.require(step["line"] == index+1 and step["inspect"] is inspect
                          and charge(step["pre"]) and charge(step["post"]), "Wrong controller")
                b.require((later["phase"], later["repeat"], later["position"], later["line"]) ==
                          ("later", rep, pos, index+1) and later["filter"] is True
                          and later["buy"] is bool(before) and later["selected"] == selected
                          and later["status"] in ("accepted", "failure")
                          and charge(later["heartbeats"]) and charge(later["wall_ns"]),
                          "Wrong operation filter or invalid trial")
                ok = later["status"] == "accepted"
                used = later["used"]
                b.require(used == [] or (ok and selected[0] in before
                                       and used == [inventory[selected[0]]]), "Impossible dependency")
                work = step["pre"] + later["heartbeats"] + step["post"]
                parts[a].append((ok, used, inspect, work, step["pre"], step["post"]))
                runs[a][rep] += work
        for a, measured in parts.items():
            arm = arms[a]
            ok, used, inspect = measured[0][:3]
            b.require(all(row[:3] == measured[0][:3] for row in measured), "Unstable purchase")
            if ok:
                arm["accepted"].append(target)
            if inspect:
                arm["inspect"].append(target)
            arm["used"][target] = used
            for j, k in enumerate(("work", "before", "after"), 3):
                arm[k].append(round(median(row[j] for row in measured)))
        state = after
    keys = [t for t, _ in items]
    b.require(next(it) == dict(phase="checked", names=keys), "Missing statement audit")
    for a, arm in arms.items():
        arm.update(hb=arm["setup"]+sum(arm["work"]), trials=runs[a],
                   purchases=[inventory[i] for i in state[a]],
                   added=sorted(set(arm["accepted"]) - set(arms["pass"]["accepted"])),
                   lost=sorted(set(arms["pass"]["accepted"]) - set(arm["accepted"])))
        arm["saved"] = arms["pass"]["hb"] - arm["hb"]
    return dict(ops=ops, rules=rules, sequence=sequence, targets=keys, arms=arms)


SKEW = ("join19-join", "join19-meet", "join1-join", "join1-meet")


def skew_costs(receipts, rep=None):
    costs = {}
    for key in SKEW:
        rows = receipts[key]["arms"]
        b.require(all(v["accepted"] == receipts[key]["targets"] for v in rows.values()),
                  "Price comparison requires equal coverage")
        costs[key] = {a: (v["hb"] if rep is None else v["trials"][rep]) for a, v in rows.items()}
    return costs


def thresholds(costs):
    """Equal prior on majorities, common reliability q in [1/2, 1].

    Every expected difference is affine in q. Check both endpoints before
    solving the tie equations. The free comparison optimizes each signal
    separately over the five fixed plans. The paid one uses the actual bills.
    """
    jj, jm, mj, mm = (costs[k] for k in SKEW)

    def gain(row, a):
        return row["pair"] - row[a]

    def crossing(right, wrong):
        b.require(right > 0 and right + wrong < 0, "No interior break-even")
        return Fraction(-wrong, right - wrong)

    free = {}
    for a in ARMS[:5]:
        hi, lo = gain(jj, a) + gain(mm, a), gain(jm, a) + gain(mj, a)
        b.require(hi <= 0 and hi + lo <= 0, "A different fixed plan wins")
        for label, right, wrong in (("join", jj, mj), ("meet", mm, jm)):
            g, loss = gain(right, a), gain(wrong, a)
            b.require(g + loss <= 0, "First operation has value even at chance")
            if g > 0:
                free[label, a] = crossing(g, loss)
    b.require(set(free) == {("join", "join"), ("meet", "meet")}, "Changed optimal plans")
    live = crossing(gain(jj, "first") + gain(mm, "first"), gain(jm, "first") + gain(mj, "first"))
    return dict(free=str(min(free.values())), free_join=str(free["join", "join"]),
                free_meet=str(free["meet", "meet"]), live=str(live))


def reliability(receipts):
    result = thresholds(skew_costs(receipts))
    trials = [thresholds(skew_costs(receipts, i)) for i in range(N)]
    return dict(result, live_by_repeat=[row["live"] for row in trials])


def check_example(receipts):
    """Bind the exact run 1 numbers in the Lean example to their source rows."""
    text = (b.ROOT / "examples" / "DemandReceipts.lean").read_text()
    blocks = re.findall(r"\| \((true|false), (true|false)\) => !(\[[0-9, ]+\])", text)
    expected = skew_costs(receipts)
    matches = {("join19-" if major == "true" else "join1-") +
               ("join" if first == "true" else "meet"): json.loads(values)
               for major, first, values in blocks}
    b.require(len(blocks) == 4 and matches == {k: [v[a] for a in ARMS[:6]]
                                              for k, v in expected.items()}, "Lean bills changed")


def verify(out, create=False):
    expected = {out / "summary.json"}
    receipts, hashes = {}, {}
    for key, items in streams():
        dest = out / key
        expected.add(dest)
        data, _ = files(key, items)
        for name, text in data.items():
            b.require((dest / name).read_text() == text, f"Input changed at {key}/{name}")
        log = dest / "trials.jsonl"
        b.require(set(dest.iterdir()) == {dest / x for x in data} | {log}, "Unexpected stream files")
        hashes[key] = b.sha(log)
        receipts[key] = decode(items, [json.loads(s) for s in log.read_text().splitlines()])
    path = out / "summary.json"
    result = dict(sha256=hashes, streams=receipts)
    if create:
        with path.open("x") as f:
            f.write(b.dump(result))
    b.require(set(out.iterdir()) == expected and path.read_text() == b.dump(result),
              "Mixed demand receipt mismatch")
    return receipts


def report(receipts):
    print("stream, target count, total work in raw heartbeats", *ARMS)
    for k, d in receipts.items():
        print(k, len(d["targets"]), *(d["arms"][a]["hb"] for a in ARMS))
        for a in ARMS:
            v = d["arms"][a]
            if v["added"] or v["lost"]:
                print("  ", a, "added", v["added"], "lost", v["lost"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run", "verify"))
    parser.add_argument("out", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--check-example", action="store_true",
                        help="Check the exact archived run 1 costs used in the Lean example")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Need a positive number of jobs")
    if args.action == "run":
        args.out.mkdir(parents=True, exist_ok=False)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(lambda stream: collect(args.out, *stream), streams()))
    result = verify(args.out, create=args.action == "run")
    report(result)
    if args.check_example:
        check_example(result)
    print("Modeled thresholds", b.dump(reliability(result)), end="")
