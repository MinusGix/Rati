"""Inspect why a purchased rewrite can help without a proof term dependency.

    python3 -B examples/acquisition_guide.py run NEW_DIRECTORY
    python3 -B examples/acquisition_guide.py verify DIRECTORY [--study STUDY_ROOT]

Run from the repository root after building examples.PurchaseCore and
Mathlib.Probability.ProbabilityMassFunction.Basic. This is a diagnostic
selected on one observation, not another set of unfamiliar tasks.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess

if __package__:
    from . import purchase_experiment as ex
else:
    import purchase_experiment as ex

p, b = ex.p, ex.b
FAMILY = "Probability/ProbabilityMassFunction/Monad"
ROUTES = ("direct", "pass", "buy", "blind", "early", "late", "fresh", "separate", "scoped")
ORDERS = ("forward", "reverse")


def case():
    sample, = (c for c in ex.phase_cases("test") if c["family"] == FAMILY)
    offer, _, target, *_ = sample["plan"]["goals"]
    b.require((offer["line"], offer["target"], target["line"], target["target"])
              == (112, "bind_apply", 118, "mem_support_bind_iff"), "Wrong diagnostic")
    return sample


def decode(rows, order, plan):
    width, n = len(ROUTES), len(plan["goals"])-1
    b.require(order in ORDERS and len(rows) == width**2*n + 2 and rows[-1] == {"verified": n+1},
              "Missing proof attempts or type checks")
    checked, it = None, iter(rows)
    groups = {route: [[] for _ in ROUTES] for route in ROUTES}
    for index in range(1, n+1):
        for rep in range(width):
            for pos in range(width):
                slot = (rep+pos+index) % width
                route = ROUTES[slot if order == "forward" else width-1-slot]
                if route == "buy" and rep == 0 and index == 2:
                    checked = next(it)
                    b.require(checked["rechecked"] is True and checked["proof"]
                              and "ratiSourceHelper" not in checked["proof"]
                              and any("ratiSourceHelper" in msg for msg in checked["suggestion"]),
                              "Missing evidence of search without dependency")
                r = next(it)
                b.require((r["route"], r["index"], r["rep"], r["position"])
                          == (route, index, rep, pos), "Rotation mismatch")
                paid = route in ("buy", "blind")
                p.check_receipt(r["primary"], paid)
                b.require(r["paid"] is paid and b.nat(r["setup"]) and b.nat(r["work"])
                          and (r["setup"] > 0) == (paid and index == 1)
                          and r["work"] >= r["setup"] + r["primary"]["work"],
                          "Incorrect setup or total")
                groups[route][rep].append(r)
    results = {}
    for route, copies in groups.items():
        def signature(rs):
            return [(x["primary"]["status"], x["primary"]["used"]) for x in rs]

        b.require(all(signature(c) == signature(copies[0]) for c in copies), "Unstable route")
        totals = [sum(r["work"] for r in c) for c in copies]
        middle = sorted(range(width), key=totals.__getitem__)[width//2]
        run = copies[middle]
        outcomes = dict(zip((g["line"] for g in plan["goals"][1:]), signature(run), strict=True))
        proved = [line for line, (status, _) in outcomes.items() if status == "accepted"]
        results[route] = dict(accepted=proved, status=[s for s, _ in signature(run)],
                              used=[line for line, (_, cited) in outcomes.items() if cited],
                              trials=totals, work=totals[middle], setup=run[0]["setup"],
                              at_118=run[1]["primary"]["work"],
                              net=ex.policy.PRICE*1000*len(proved)-totals[middle])
    b.require(118 in results["buy"]["accepted"] and 118 not in results["buy"]["used"]
              and 118 not in results["pass"]["accepted"], "Original discrepancy missing")
    return results, checked


def measure(path, order, plan):
    path.mkdir(parents=True, exist_ok=False)
    inputs, args = p.files(plan, ())
    for name, content in inputs.items():
        (path / name).write_text(content)
    cmd = ["lake", "env", "lean", "-j1", "--run", "examples/AcquisitionGuide.lean",
           str(path.resolve()), *args, order]
    result = subprocess.run(cmd, cwd=b.ROOT, text=True, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        (path / "error.log").write_text(result.stdout)
        raise RuntimeError(result.stdout[-1200:])
    output = [json.loads(line[3:]) for line in result.stdout.splitlines() if line.startswith("C1 ")]
    (path / "trials.jsonl").write_text("".join(map(b.dump, output)))
    decode(output, order, plan)


def report(root, create=False, study=None):
    plan = case()["plan"]
    runs = {}
    for order in ORDERS:
        path = root / order
        if create:
            measure(path, order, plan)
        inputs, _ = p.files(plan, ())
        log = path / "trials.jsonl"
        b.require(set(path.iterdir()) == {log, *(path / name for name in inputs)} and
                  all((path / name).read_text() == text for name, text in inputs.items()),
                  "Guide source changed")
        rows = [json.loads(s) for s in log.read_text().splitlines()]
        arms, checked = decode(rows, order, plan)
        runs[order] = dict(arms=arms, digest=b.sha(log), evidence=checked)
        print(order, {k: (v["accepted"], v["work"]) for k, v in arms.items()}, flush=True)
    for route in ROUTES:
        for key in ("accepted", "status", "used"):
            b.require(runs["forward"]["arms"][route][key] == runs["reverse"]["arms"][route][key],
                      "Reversed order changed a proof")
    if study:
        for i in (1, 2):
            path = study / f"replay{i}"
            models = json.loads((path / "policy.json").read_bytes())
            original, _ = p.read_block(path / "test" / FAMILY.replace("/", "."), plan, models)
            for route in ("direct", "pass", "buy"):
                expected = runs["forward"]["arms"][route]
                b.require(original[route]["primary"] == expected["status"]
                          and [plan["goals"][j]["line"] for j in original[route]["used"]]
                          == expected["used"], "Mismatch with the primary study")
    code = ("AcquisitionGuide.lean", "PurchaseCore.lean", "ProofBenchCore.lean",
            "SourceReuseCore.lean", "acquisition_guide.py", "purchase_benchmark.py")
    result = dict(ex.environment(code), family=FAMILY, runs=runs)
    ex.persist(root / "results.json", result, create)
    return result


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("action", choices=("run", "verify"))
    arg.add_argument("root", type=Path)
    arg.add_argument("--study", type=Path)
    opts = arg.parse_args()
    report(opts.root, opts.action == "run", opts.study)


if __name__ == "__main__":
    main()
