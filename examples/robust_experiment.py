"""Fit one advance purchase rule for multiple possible workload mixes.

    python3 -B examples/robust_experiment.py demo
    python3 -B examples/robust_experiment.py lock REPLAY
    python3 -B examples/robust_experiment.py report REPLAY
    python3 -B examples/robust_experiment.py verify REPLAY

Lock after the earlier definition controls, before starting third-panel
control or policy timings. Draw one complete rule independently per file.
Report exact expectations without Monte Carlo or live dispatch charges.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import activation_robust as rb, alternative_demo as demo
else:
    import activation_robust as rb, alternative_demo as demo

trial, ap, ex, b = demo.study, demo.ap, demo.ex, demo.b
PRIOR = ("train", "val", *trial.PANELS)
SUITES = {"original": trial.PANELS[:3], "earlier": trial.PANELS, "prior": PRIOR}
DEPLOYMENT = (*trial.PANELS, "third")


def verify_cases(path):
    subprocess.run(["lake", "env", "lean", "-j1", "--run", "examples/RobustCertificate.lean",
                    str(path.resolve())], check=True, cwd=b.ROOT)


def earlier(root):
    _, dev = trial.development(root)
    data = dict(zip(PRIOR[:2], trial.split(dev), strict=True))
    logs = {}
    for name in trial.PANELS:
        cases = trial.prior_cases(name)
        controls = trial.earlier_controls(root, name, cases)
        rows, data[name] = trial.load(root / "alternative/earlier" / name, cases, [], controls)
        logs[name] = {r["family"]: r["digest"] for r in rows}
    return data, logs


def fit(data, panels):
    names = [f.family for name in panels for f in data[name]]
    b.require(len(set(names)) == len(names), "Overlapping panels")
    return rb.suite([ap.panel(data[name]) for name in panels])


def display(name, suite):
    print(name, "configured heartbeats per file, before dispatch")
    for menu in rb.MENUS:
        for kind in ("gain", "regret"):
            game = suite[menu][kind]
            score = game["num"]/game["den"]/1000
            # The game maximizes the negative of regret. Report the loss as a ceiling.
            bound = ("ceiling" if kind == "regret" else "floor")
            if kind == "regret":
                score = -score
            print(f"  {menu:9} {kind:6} {score:+10.4f} {bound}, {len(game['mass'])} plans, "
                  f"{game['columns']} columns tried")
            for prob, actions in zip(rb.probabilities(game["mass"]), game["actions"], strict=True):
                print(f"    {float(prob):8.4%}", "".join("DEB"[k] for k in actions))


def lock(root, create):
    out = root / "robust"
    if create:
        b.require(not any((root / "alternative" / k).exists() for k in ("test", "controls")),
                  "Robust training must precede all third-panel evidence")
        out.mkdir()
    original = trial.lock(root)
    data, logs = earlier(root)
    suites = [fit(data, keys) for keys in SUITES.values()]
    fit_path = out / "fit.json"
    ex.persist(fit_path, suites, create)
    verify_cases(fit_path)
    for name, suite in zip(SUITES, suites, strict=True):
        display(name, suite)
    models = {}
    for menu in rb.MENUS:
        ref = suites[-1]["panels"][0][menu]["actions"]
        b.require(ref == original[ap.LIVE.index(menu)], "Changed original trained rule")
        study = suites[-1][menu]
        models[menu] = dict(original=dict(actions=[ref], mass=[1]),
                            pooled=dict(actions=[study["pooled"]["actions"]], mass=[1]))
        for key in ("gain", "regret"):
            game = study[key]
            models[menu][key] = {k: game[k] for k in ("actions", "mass")}
    ex.persist(out / "policy.json", models, create)
    code = ("activation_robust.py", "alternative_policy.py", "RobustCertificate.lean",
            "robust_experiment.py")
    stamp = dict(ex.environment(code), source=b.sha(root / "alternative/lock.json"),
                 measurements=logs, panels=SUITES, fit=b.sha(fit_path),
                 policy=b.sha(out / "policy.json"),
                 theorem=b.sha(b.ROOT / "Rati/Bridge/ActivationRobust.lean"))
    ex.persist(out / "lock.json", stamp, create)
    print("Robust policy", stamp["policy"], flush=True)
    return data, models


def expected(files, policy):
    laws = rb.probabilities(policy["mass"])
    sims = [ap.simulate(files, a) for a in policy["actions"]]
    b.require(len(sims) == len(laws), "Lottery size mismatch")

    def means(items):
        return {k: str(rb.dot(laws, [r[k] for r in items]))
                for k in ("net", "setup", "lookup", "added", "lost")}

    per_file = {f.family: means([s["files"][f.family] for s in sims]) for f in files}
    totals = means(sims)
    b.require(all(Fraction(totals[k]) == sum(Fraction(q[k]) for q in per_file.values())
                  for k in totals), "Missing file in expected return")
    return dict(totals, files=per_file)


def process(root, create):
    data, models = lock(root, False)
    out = root / "robust"
    cases = trial.fresh.cases()
    controls = trial.p.load(root / "alternative/controls", cases)
    live = json.loads((root / "alternative/policy.json").read_text())
    rows, data["third"] = trial.load(root / "alternative/test", cases, live, controls)
    suite = fit(data, DEPLOYMENT)
    ex.persist(out / "ceilings.json", [suite], create)
    verify_cases(out / "ceilings.json")
    display("deployment", suite)
    scores = {}
    for menu, plans in models.items():
        scores[menu] = {}
        for label, policy in plans.items():
            group = {k: expected(data[k], policy) for k in (*PRIOR, "third")}
            scores[menu][label] = group
            result = group["third"]
            net = float(Fraction(result["net"]))/1000
            print(f"Third {menu:9} {label:8} {net:+11.3f} total, "
                  f"{result['added']} added and {result['lost']} lost in expectation")
    ex.persist(out / "results.json", dict(scores=scores, deployment=DEPLOYMENT,
               measurements={r["family"]: r["digest"] for r in rows}), create)


def diagnostic():
    """An incompatible pair with a guaranteed gain available only by randomizing."""
    def row(x, y):
        return dict(expand=[x]+[0]*15, buy=[y]+[0]*15, expand_cost=[0], buy_cost=[0], seen=[[0]])
    return rb.suite([row(3000, 0), row(0, 1000)])


def run_demo():
    subprocess.run(["lake", "build", "examples.RobustCertificate"], check=True, cwd=b.ROOT)
    files = demo.records(demo.LEDGER.read_text())
    suites = [diagnostic(), rb.suite([ap.panel(q) for q in trial.split(files)])]
    for name, case in zip(("Opposing gains of 3 and 1", "Training and validation"), suites):
        display(name, case)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "fit.json"
        path.write_text(b.dump(suites))
        verify_cases(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=("demo", "lock", "report", "verify"))
    parser.add_argument("root", nargs="?", type=Path)
    opt = parser.parse_args()
    if (opt.action == "demo") == bool(opt.root):
        parser.error("Specify a replay directory except in demo mode")
    if opt.action == "demo":
        run_demo()
    elif opt.action == "lock":
        lock(opt.root, True)
    else:
        process(opt.root, opt.action == "report")


if __name__ == "__main__":
    main()
