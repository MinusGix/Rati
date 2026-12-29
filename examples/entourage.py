"""Post-hoc comparison of a reusable lemma with the definition in its proof.

    LEAN_NUM_THREADS=1 lake build examples.EntourageBenchmark Mathlib.Topology.UniformSpace.Basic Mathlib.Order.Lattice.Nat
    python3 -B examples/entourage.py run NEW_DIRECTORY [--study STUDY_ROOT]
    python3 -B examples/entourage.py verify DIRECTORY [--study STUDY_ROOT]

The source and its line 60 proof were already known. No optimization is run.
Each extra hint is supplied for free. Commands, setup and live decisions are
metered. The terminal displays configured heartbeats. JSON stores raw units.
"""
import argparse
from itertools import accumulate, product
import json
import os
from pathlib import Path
from statistics import median
import subprocess

if __package__:
    from . import acquisition_horizon as horizon, prospective_blocks as blocks
else:
    import acquisition_horizon as horizon
    import prospective_blocks as blocks

act, b, ex, p = horizon.act, horizon.b, horizon.ex, horizon.p
FAMILY = "Dynamics/TopologicalEntropy/DynamicalEntourage"
LINES = (59, 62, 66, 79)
SUNK = [0, 3, 6, 7, 15]
ACTIONS = ("direct", "pass", "buy", "unfold", "plain", "ball")
ROUTES = ("direct", "pass", "buy", "blind", "unfold", "plain", "ball", "sunk", "matched")
BASES = ("direct", "pass", "unfold", "plain", "ball")
KEYS = ["ratiSourceHelper", "Dynamics.dynEntourage", "SetRel.mem_ball"]
ORDERS = ("forward", "reverse")
PRIZE = 1000 * p.policy.PRICE


def case():
    family, ns, digest, issue = next(r for r in blocks.SCREEN if r[0] == FAMILY)
    b.require(issue is None and ns == (55, *LINES), "Wrong original sample")
    plan = blocks.blocks.plan(family, ns, digest)
    offer, *targets = plan["goals"]
    labels = [act.ap.signal(2, offer["header"], q["header"], i)
              for i, q in enumerate(targets, 1)]
    b.require(offer["target"] == "dynEntourage_eq_inter_Ico" and offer["start"] == 55 and
              labels == [3, 3, 11, 11], "Wrong offer or signals")
    return dict(family=family, group="Dynamics", plan=plan), labels


def decode(records, order, labels):
    """Reconstruct rotations, actions, live payments and observed dependencies."""
    n = len(ROUTES)
    b.require(order in ORDERS and len(labels) == len(LINES) and
              len(records) == n*n*len(labels)+1 and records[-1] == {"verified": len(labels)+1},
              "Missing measurement or source check")
    groups = {name: [[] for _ in ROUTES] for name in ROUTES}
    it = iter(records)
    for index, label in enumerate(labels, 1):
        for rep in range(n):
            for pos in range(n):
                slot = (rep+pos+index) % n
                name = ROUTES[slot if order == "forward" else n-1-slot]
                r = next(it)
                rs = groups[name][rep]
                online = name in ("sunk", "matched")
                expected = "pass" if name == "blind" else name
                if online:
                    expected = ("buy" if name == "sunk" else "unfold") if label in SUNK else "direct"
                uses_paid = expected == "buy" or name == "blind"
                owned = bool(rs and rs[-1]["paid"])
                b.require((r["index"], r["rep"], r["position"], r["route"]) ==
                          (index, rep, pos, name) and r["action"] == ACTIONS.index(expected) and
                          r["label"] == (label if online else None), "Incorrect schedule or action")
                t, refs = r["primary"], r["references"]
                p.check_receipt(t, uses_paid)
                b.require(all(b.nat(r[k]) for k in ("index", "rep", "position", "action",
                                                     "setup", "fee", "work")) and
                          r["usePaid"] is uses_paid and r["paid"] is (owned or uses_paid) and
                          (r["setup"] > 0) == (uses_paid and not owned) and
                          (r["fee"] > 0) == online and
                          r["work"] >= r["setup"] + r["fee"] + t["work"], "Unpaid measurement")
                b.require(refs == [k for k in KEYS if k in refs] and
                          t["used"] == (KEYS[0] in refs) and
                          (not refs or t["status"] == "accepted"), "Dependency mismatch")
                rs.append(r)
    for name, trials in groups.items():
        b.require(all(signature(rs) == signature(trials[0]) for rs in trials), "Unstable " + name)
    for name in ("sunk", "matched"):
        for i, r in enumerate(groups[name][0]):
            ref = groups[ACTIONS[r["action"]]][0][i]
            b.require(signature([r]) == signature([ref]), "Activation changed a fixed result")
    return groups


def signature(rows):
    return [(r["primary"]["status"], r["references"]) for r in rows]


def solved(r):
    return r["primary"]["status"] == "accepted"


def describe(trials):
    rs = trials[0]
    return dict(status=[r["primary"]["status"] for r in rs],
                accepted=[k for k, r in zip(LINES, rs, strict=True) if solved(r)],
                used=[k for k, r in zip(LINES, rs, strict=True) if r["primary"]["used"]],
                references=[r["references"] for r in rs],
                command=[median(r["primary"]["work"] for r in rows) for rows in zip(*trials)],
                setup=median(sum(r["setup"] for r in t) for t in trials),
                decision=median(sum(r["fee"] for r in t) for t in trials),
                work=median(sum(r["work"] for r in t) for t in trials))


def compare(a, ref, equal):
    """Median each actual bill (per request and whole prefix separately).
    When equalizing, skip the two command charges on common outcomes only.
    """
    skip = [equal and solved(r) == solved(t) for r, t in zip(a[0], ref[0], strict=True)]

    def utilities(trials):
        charged = [[PRIZE*solved(r) - r["work"] + (r["primary"]["work"] if omit else 0)
                    for r, omit in zip(trial, skip, strict=True)] for trial in trials]
        return (list(map(median, zip(*charged))),
                list(map(median, zip(*(accumulate(xs) for xs in charged)))))

    def difference(xs, ys):
        return [x-y for x, y in zip(xs, ys, strict=True)]

    (goals, totals), (other, base) = utilities(a), utilities(ref)
    return dict(request=difference(goals, other), prefix=difference(totals, base))


def demand(buy, ref, equal):
    """Reproduce the first-action diagnostic using the given free alternative.
    This excludes loop overhead and decisions, as in acquisition_horizon.
    """
    def trace(a, c, setup, assisted, other):
        gross = [0 if equal and solved(r) == solved(s) else PRIZE*(solved(r)-solved(s)) + y-x
                 for r, s, x, y in zip(a, c, assisted, other, strict=True)]
        return horizon.advantages(setup, gross)

    def commands(rows):
        return [r["primary"]["work"] for r in rows]

    x, y = describe(buy), describe(ref)
    main = trace(buy[0], ref[0], x["setup"], x["command"], y["command"])
    pairs = [trace(a, c, sum(r["setup"] for r in a), commands(a), commands(c))
             for a, c in product(buy, ref)]
    return {key: dict(horizon.summarize(main[i], [z[i] for z in pairs]), prefix=main[i])
            for i, key in enumerate(("fixed", "flexible"))}


def analyze(groups):
    arms = {key: describe(trials) for key, trials in groups.items()}
    contrasts, horizons = {}, {}
    for name in ROUTES:
        bases = (*BASES, "matched") if name == "sunk" else BASES
        for base in bases:
            if name == base:
                continue
            key = name + "_vs_" + base
            contrasts[key] = {mode: compare(groups[name], groups[base], equal)
                              for mode, equal in (("actual", False), ("equal_outcomes", True))}
            earned = PRIZE * (len(arms[name]["accepted"]) - len(arms[base]["accepted"]))
            b.require(contrasts[key]["actual"]["prefix"][-1] ==
                      earned + arms[base]["work"] - arms[name]["work"], "Net bill mismatch")
    for base in BASES:
        horizons[base] = {mode: demand(groups["buy"], groups[base], equal)
                          for mode, equal in (("actual", False), ("equal_outcomes", True))}
    return dict(arms=arms, contrasts=contrasts, buy_horizon=horizons)


def verify_study(root, sample, arms):
    """Match fixed and Sunk outcomes to both earlier first-offer measurements."""
    for run in ("replay1", "replay2"):
        path = root / run
        models = json.loads((path / "policy.json").read_bytes())
        fit = json.loads((path / "activation/policy.json").read_bytes())
        b.require(fit["scope"] == 2 and fit["sunk"] == SUNK, "Different original trigger")
        folder = path / "prospective"
        slug = FAMILY.replace("/", ".")
        block, _ = p.read_block(folder / "test" / slug, sample["plan"], models)
        trigger = act.runner.read_block(folder / "activation/test" / slug, sample, fit)["arms"]
        for name, prior in (("direct", block), ("pass", block), ("buy", block), ("sunk", trigger)):
            used = [LINES[j-1] for j in prior[name]["used"]]
            b.require(prior[name]["primary"] == arms[name]["status"] and
                      used == arms[name]["used"], "Changed earlier proof outcome")


def measure(path, order, inputs, args):
    path.mkdir()
    for key, data in inputs.items():
        (path / key).write_text(data)
    cmd = ["lake", "env", "lean", "-j1", "--run", "examples/EntourageBenchmark.lean",
           str(path.resolve()), *args, order]
    proc = subprocess.run(cmd, cwd=b.ROOT, text=True, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode or "PANIC" in proc.stdout:
        (path / "error.log").write_text(proc.stdout)
        raise RuntimeError(proc.stdout[-1600:])
    rows = [json.loads(line[3:]) for line in proc.stdout.splitlines() if line.startswith("C1 ")]
    (path / "trials.jsonl").write_text("".join(map(b.dump, rows)))


def report(root, create=False, study=None):
    sample, labels = case()
    inputs, args = p.files(sample["plan"], ())
    runs, previous = {}, None
    if create:
        root.mkdir(parents=True, exist_ok=False)
    for order in ORDERS:
        path = root / order
        if create:
            measure(path, order, inputs, args)
        log = path / "trials.jsonl"
        b.require(set(path.iterdir()) == {log, *(path / k for k in inputs)} and
                  all((path / k).read_text() == v for k, v in inputs.items()), "Input mismatch")
        groups = decode([json.loads(line) for line in log.read_text().splitlines()], order, labels)
        ids = {k: signature(trials[0]) for k, trials in groups.items()}
        b.require(previous is None or previous == ids, "Reversed rotation changed a proof")
        previous = ids
        result = runs[order] = dict(analyze(groups), digest=b.sha(log))
        print(order, "proofs / helper uses / work / each prefix vs Direct (configured heartbeats)")
        for name, arm in result["arms"].items():
            delta = [] if name == "direct" else result["contrasts"][name+"_vs_direct"]["actual"]["prefix"]
            print(name, arm["accepted"], arm["used"], arm["work"]/1000, [v/1000 for v in delta])
        for name, values in result["buy_horizon"].items():
            print("Flexible advantage of Buy vs", name,
                  {k: [x/1000 for x in m["flexible"]["prefix"]] for k, m in values.items()})
    if study:
        verify_study(study, sample, runs["forward"]["arms"])
    code = ("EntourageBenchmark.lean", "AcquisitionSignal.lean", "PurchaseCore.lean",
            "ProofBenchCore.lean", "SourceReuseCore.lean", "purchase_benchmark.py", "entourage.py",
            "acquisition_horizon.py", "activation_policy.py", "prospective_blocks.py")
    result = dict(ex.environment(code), family=FAMILY, plan=ex.digest(sample["plan"]),
                  price=PRIZE, lines=LINES, labels=labels, sunk=SUNK, runs=runs)
    ex.persist(root / "results.json", result, create)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run", "verify"))
    parser.add_argument("root", type=Path)
    parser.add_argument("--study", type=Path)
    args = parser.parse_args()
    report(args.root, args.action == "run", args.study)
