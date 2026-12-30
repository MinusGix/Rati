"""Can a deterministic trigger match the best lottery on these workloads?

Use the exact six-workload fits and the full hindsight games. This
post-fit analysis does not change or deploy any policy. The upper bound
covers every completion of a partial assignment. A separate Lean checker
verifies the proof tree. Check how much of the lottery's guaranteed
gain remains when no purchases are allowed.

    lake build examples.PureCertificate examples.RobustCertificate
    python3 -B examples/robust_pure.py write REPLAY
    python3 -B examples/robust_pure.py verify REPLAY
"""
import argparse
from fractions import Fraction
import json
from math import lcm
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import robust_experiment as study
else:
    import robust_experiment as study


ap, rb, b = study.ap, study.rb, study.b


def restrict(panels, key, regret):
    tables, reference = [], []
    for p in panels:
        tables.append(ap.restrict(p["table"], key, False))
        reference.append(p[key]["value"] if regret else 0)
    return tables, reference


def search(tables, reference):
    """Exact branch and bound with the same raw units as the lottery.

    All values used for comparisons are integers at common scale den.
    A leaf is a panel index. An internal node stores signal, Direct,
    Expand, Buy. The checker ignores the choice of splitting order.
    """
    b.require(tables and len(reference) == len(tables) and all(type(r) is int for r in reference),
              "Missing workloads or invalid references")
    width = len(tables[0]["buy"])
    for t in tables:
        rows = t["seen"]
        b.require(rows and all(b.nat(j) and j < width for row in rows for j in row) and
                  all(len(t[k]) == width and all(type(v) is int for v in t[k]) and
                      len(t[k+"_cost"]) == len(rows) and all(b.nat(v) for v in t[k+"_cost"])
                      for k in ("buy", "expand")), "Invalid incidence, gains or fees")
    sizes = [len(t["seen"]) for t in tables]
    den = lcm(*sizes)
    scale = [den//n for n in sizes]
    gross = [[max(0, x, y) for x, y in zip(t["expand"], t["buy"], strict=True)]
             for t in tables]
    indices = range(len(tables))
    order = sorted(range(width), key=lambda j: -max(gross[i][j]*scale[i] for i in indices))
    remaining = [[sum(g[j] for j in order[d:]) for g in gross] for d in range(width+1)]
    current = [0]*width
    best = min(-r*u for r, u in zip(reference, scale, strict=True))
    plan = current.copy()

    def visit(depth):
        nonlocal best, plan
        net = [(ap.table_value(t, current)-r)*u
               for t, r, u in zip(tables, reference, scale, strict=True)]
        value = min(net)
        if value > best:
            best, plan = value, current.copy()
        for i in indices:
            if net[i]+remaining[depth][i]*scale[i] <= best:
                return i
        # If a panel has just one positive gross left, charging its
        # unavoidable fees may close all three branches with one split.
        # The children are ordinary leaves checked by the same verifier.
        for i in indices:
            if net[i] > best:
                continue
            positive = [j for j in order[depth:] if gross[i][j] > 0]
            if len(positive) == 1:
                j, = positive
                arms = [current[:j]+[a]+current[j+1:] for a in (1, 2)]
                if all((ap.table_value(tables[i], a)-reference[i])*scale[i] <= best for a in arms):
                    return [j, i, i, i]
        j = order[depth]
        children = [visit(depth+1)]
        for action in (1, 2):
            current[j] = action
            children.append(visit(depth+1))
        current[j] = 0
        return [j, *children]

    tree = visit(0)
    answer = Fraction(best, den)
    return dict(actions=plan, num=answer.numerator, den=answer.denominator, tree=tree)


def optimum(game, menu, kind):
    tables, reference = restrict(game["panels"], menu, kind == "regret")
    cert = search(tables, reference)
    actions = cert["actions"]
    value = Fraction(cert["num"], cert["den"])
    actual = rb.column(tables, reference, actions)
    lottery = game[menu][kind]
    randomized = Fraction(lottery["num"], lottery["den"])
    b.require((menu == "joint" or 1 not in actions) and min(actual) == value <= randomized,
              "Invalid deterministic optimum")
    sign = -1 if kind == "regret" else 1
    print(f"  {menu:9} {kind:6} pure {float(sign*value)/1000:10.4f}   "
          f"lottery {float(sign*randomized)/1000:10.4f}   "
          f"improvement {float(randomized-value)/1000:9.4f}   "
          + "".join("DEB"[i] for i in actions), flush=True)
    return cert


def compare(paths):
    games = [g for path in paths for g in json.loads(path.read_text())]
    results = []
    for g in games:
        print(len(g["panels"]), "panels, configured heartbeats per file", flush=True)
        results.append({menu: {key: optimum(g, menu, key) for key in ("gain", "regret")}
                        for menu in rb.MENUS})
    return results


def signs(outcomes, mass):
    """Exact chances for one independent draw per file.

    Coalesce ties within each file and branch on the largest spreads
    first. Once the remaining interval excludes zero, every completion
    has the same sign. Integer masses avoid roundoff in tail events.
    """
    b.require(mass and all(b.nat(w) and w for w in mass), "Invalid lottery masses")
    total = sum(mass)
    choices = []
    mean = 0
    for row in outcomes:
        grouped = {}
        for value, w in zip(row, mass, strict=True):
            grouped[value] = grouped.get(value, 0) + w
            mean += value*w
        choices.append(sorted(grouped.items()))
    choices.sort(key=lambda q: q[0][0]-q[-1][0])
    n = len(choices)
    lo, hi, size = [0]*(n+1), [0]*(n+1), [1]*(n+1)
    for i in reversed(range(n)):
        lo[i] = lo[i+1]+choices[i][0][0]
        hi[i] = hi[i+1]+choices[i][-1][0]
        size[i] = size[i+1]*total
    numbers = [0, 0, 0]

    # Distinct rotation medians can differ by a few raw units even
    # when the same action is taken. Merge equal running totals as
    # well as identical outlays on an individual file.
    live = {0: 1}
    for i in range(n+1):
        todo = {}
        for value, weight in live.items():
            if value + lo[i] > 0:
                numbers[2] += weight*size[i]
            elif value + hi[i] < 0:
                numbers[0] += weight*size[i]
            elif hi[i] == lo[i]:
                numbers[1] += weight*size[i]
            else:
                for dx, w in choices[i]:
                    key = value+dx
                    todo[key] = todo.get(key, 0) + weight*w
        live = todo
    b.require(sum(numbers) == size[0], "Incomplete sign distribution")
    loss, tie, win = [str(Fraction(v, size[0])) for v in numbers]
    return dict(loss=loss, tie=tie, win=win, mean=str(Fraction(mean, total)),
                minimum=lo[0], maximum=hi[0])


def risk(root, create):
    """Probability of gaining or losing overall on each observed panel."""
    folder = root / "robust"
    scheme = json.loads((folder / "policy.json").read_text())["joint"]["gain"]
    scores = json.loads((folder / "results.json").read_text())["scores"]["joint"]["gain"]
    data, _ = study.earlier(root)
    cases = study.trial.fresh.cases()
    controls = study.trial.p.load(root / "alternative/controls", cases)
    live = json.loads((root / "alternative/policy.json").read_text())
    _, data["third"] = study.trial.load(root / "alternative/test", cases, live, controls)
    results = {}
    for name in study.DEPLOYMENT:
        files = data[name]
        details = [ap.simulate(files, a)["files"] for a in scheme["actions"]]
        outcomes = [[d[f.family]["net"] for d in details] for f in files]
        score = signs(outcomes, scheme["mass"])
        b.require(score["mean"] == scores[name]["net"], "Mean disagrees with lottery")
        results[name] = score
        print(f"{name:8}   loss {float(Fraction(score['loss'])):8.4%}   "
              f"tie {float(Fraction(score['tie'])):8.4%}   win {float(Fraction(score['win'])):8.4%}")
    study.ex.persist(folder / "risk.json", results, create)


def lookup(game):
    """Remove purchases, preserving files and fees in the same checker.

    Gross value zero for Buy means dropping any purchase weakly improves
    the payoff on every panel. A sharp upper bound on this relaxation
    applies to Direct/Expand. Check that the witnesses use only those two.
    """
    masked = [ap.restrict(p["table"], "lookup", False) for p in game["panels"]]
    result = rb.suite(masked)
    two = result["joint"]
    witnesses = [p["joint"]["actions"] for p in result["panels"]]
    witnesses += [two["pooled"]["actions"], *two["gain"]["actions"], *two["regret"]["actions"]]
    b.require(all(2 not in a for a in witnesses), "Lookup strategy attempted a purchase")
    base, joint = two["gain"], game["joint"]["gain"]
    floor = Fraction(base["num"], base["den"])
    extra = Fraction(joint["num"], joint["den"]) - floor
    b.require(extra >= 0, "Smaller menu has a better guarantee")
    print(f"{len(masked)} panels, lookup floor {float(floor)/1000:.5f}, "
          f"increment from allowing purchases {float(extra)/1000:.5f}", flush=True)
    return result


def lookup_check(paths, out, create):
    games = [lookup(g) for p in paths for g in json.loads(p.read_text())]
    study.ex.persist(out, games, create)
    study.verify_cases(out)


def check(paths, proofs, **kwargs):
    first, *rest = paths
    subprocess.run(["lake", "env", "lean", "-j1", "--run", "examples/PureCertificate.lean",
                    first, proofs, *rest], check=True, cwd=b.ROOT, **kwargs)


def reject_bad_leaf(path, proofs):
    """The first panel alone cannot rule out expanding on the active signal."""
    altered = json.loads(proofs.read_text())
    altered[0]["joint"]["gain"]["tree"] = 0
    bad = proofs.with_name("invalid.json")
    bad.write_text(b.dump(altered))
    try:
        check([path], bad, capture_output=True, text=True)
    except subprocess.CalledProcessError as exc:
        b.require("Invalid upper bound on deterministic triggers" in exc.stderr,
                  f"Unexpected checker failure: {exc.stderr}")
        print("Rejected invalid upper bound")
        return
    raise ValueError("Checker accepted invalid upper bound")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=("demo", "write", "verify"))
    parser.add_argument("replay", type=Path, nargs="?")
    args = parser.parse_args()
    if (args.action == "demo") == bool(args.replay):
        parser.error("Supply a replay for write or verify")
    if args.action == "demo":
        with TemporaryDirectory() as temp:
            path = Path(temp) / "game.json"
            path.write_text(b.dump([study.diagnostic()]))
            proofs = path.with_name("pure.json")
            proofs.write_text(b.dump(compare([path])))
            check([path], proofs)
            reject_bad_leaf(path, proofs)
            lookup_check([path], path.with_name("lookup.json"), True)
        return
    folder = args.replay.resolve() / "robust"
    paths = [folder / f"{k}.json" for k in ("fit", "ceilings")]
    proofs = folder / "pure.json"
    study.ex.persist(proofs, compare(paths), args.action == "write")
    check(paths, proofs)
    lookup_check(paths, folder / "lookup.json", args.action == "write")
    risk(folder.parent, args.action == "write")


if __name__ == "__main__":
    main()
