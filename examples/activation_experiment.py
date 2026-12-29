"""Lock and run both the block buyer and the per-request activation experiment.

    python3 -B examples/activation_experiment.py build
    python3 -B examples/activation_experiment.py run NEW_DIRECTORY --jobs 2
    python3 -B examples/activation_experiment.py verify DIRECTORY
    python3 -B examples/activation_experiment.py compare DIRECTORY REPEAT
"""
import argparse
from pathlib import Path
import subprocess

if __package__:
    from . import activation_policy as ap, activation_sensitivity as sensitivity
    from . import request_benchmark as req
else:
    import activation_policy as ap
    import activation_sensitivity as sensitivity
    import request_benchmark as req

ex, b = ap.ex, ap.b
p = ex.p
FIXED = ("direct", "buy")
LIVE = ("shared", "repeated", "sunk", "matched")
ARMS = FIXED + LIVE


def lock(root, create=False):
    """Both decisions must be locked before either approach sees any deployment bills."""
    out = root / "activation"
    if create:
        b.require(not (root / "test").exists() and not (out / "test").exists(),
                  "Cannot fit after testing")
        out.mkdir(parents=True, exist_ok=False)
    ex.lock(root)
    data = [ap.extract(root, c) for phase in ("anchors", "dev") for c in ex.phase_cases(phase)]
    fit = ap.fit(data)
    ex.persist(out / "fit.json", fit, create)
    ex.persist(out / "policy.json", fit["model"], create)
    code = ("AcquisitionSignal.lean", "ActivationBenchmark.lean", "ActivationCertificate.lean", "activation_policy.py",
            "activation_experiment.py", "activation_sensitivity.py", "request_benchmark.py")
    meta = dict(ex.environment(code), development=b.sha(root / "lock.json"),
                bridge=b.sha(b.ROOT / "Rati/Bridge/Activation.lean"),
                shift=b.sha(b.ROOT / "Rati/Bridge/ActivationShift.lean"),
                fit=b.sha(out / "fit.json"), policy=b.sha(out / "policy.json"))
    ex.persist(out / "lock.json", meta, create)
    print("Frozen triggers", meta["policy"], flush=True)
    return fit["model"]


def certify(root):
    subprocess.run(["lake", "env", "lean", "-j1", "--run", "examples/ActivationCertificate.lean",
                    str((root / "activation/fit.json").resolve())], cwd=b.ROOT, check=True)


def account(model, name, goals, rows):
    decisions = []
    for i, g in enumerate(goals[1:], 1):
        label = None
        action = 2 if name == "buy" else 0
        if name in LIVE:
            label = ap.signal(model["scope"], goals[0]["header"], g["header"], i)
            if label in model["shared" if name == "matched" else name]:
                action = 1 if name == "matched" else 2
        decisions.append((action, label))
    return req.account(rows, decisions)


def decode(case, model, rows):
    arms = req.decode(case, model, rows, ARMS, account)
    b.require(arms["shared"]["active"] == arms["matched"]["active"]
              and set(arms["repeated"]["active"]) <= set(arms["shared"]["active"])
              <= set(arms["sunk"]["active"]), "Inconsistent active sets")
    return arms


runner = req.Runner("examples/ActivationBenchmark.lean", ap.validate, decode)


def measure(root, jobs):
    runner.measure(root / "activation/test", ex.phase_cases("test"), lock(root), jobs)


def load(root, model, reference):
    return runner.load(root / "activation/test", ex.phase_cases("test"), model, reference)


def verify(root, create=False):
    if __package__:
        from . import purchase_report as report
    else:
        import purchase_report as report
    model = lock(root)
    certify(root)
    sensitivity.study(root, create)
    _, _, primary = ex.lock(root)
    reference = p.load(root / "test", ex.phase_cases("test"), primary)
    rows = load(root, model, reference)
    result = report.activation(rows, model, FIXED, LIVE, reference)
    result["measurements"] = {r["family"]: r["digest"] for r in rows}
    ex.persist(root / "activation/results.json", result, create)
    report.brief(result)
    return rows, model


def signatures(rows):
    for r in rows:
        for name, a in r["arms"].items():
            yield (r["family"], name, a["labels"], a["active"], a["primary"], a["purchase"],
                   a["accepted"], a["used"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "run", "lock", "test", "report",
                                           "verify", "compare"))
    parser.add_argument("root", nargs="?", type=Path)
    parser.add_argument("repeat", nargs="?", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    root, action = args.root, args.action
    if action == "build":
        ex.build()
        subprocess.run(["lake", "build", "examples.ActivationBenchmark",
                        "examples.ActivationCertificate"], cwd=b.ROOT, check=True)
        return
    if not root or action == "compare" and not args.repeat:
        parser.error("Specify the required data directories")
    if action == "run":
        for phase in ("anchors", "dev"):
            ex.measure(root, phase, args.jobs)
        ex.lock(root, create=True)
    if action in ("run", "lock"):
        lock(root, create=True)
        certify(root)
    if action == "run":
        ex.measure(root, "test", args.jobs)
    if action in ("run", "test"):
        measure(root, args.jobs)
    if action in ("verify", "run", "report"):
        if action != "report":
            ex.verify(root, create=action == "run")
        verify(root, create=action != "verify")
    if action == "compare":
        ex.compare(root, args.repeat)
        first, a = verify(root)
        second, c = verify(args.repeat)
        b.require(a == c and list(signatures(first)) == list(signatures(second)),
                  "Trigger or receipt drift")
        print("Identical trigger tables, activations, purchases and proof dependencies")


if __name__ == "__main__":
    main()
