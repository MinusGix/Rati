"""Freeze and deploy numerical purchase forecasts on three panels.

    python3 -B examples/value_experiment.py build
    python3 -B examples/value_experiment.py lock RUN
    python3 -B examples/value_experiment.py block RUN
    python3 -B examples/value_experiment.py activation RUN
    python3 -B examples/value_experiment.py reserve RUN
    python3 -B examples/value_experiment.py screen RUN
    python3 -B examples/value_experiment.py first RUN
    python3 -B examples/value_experiment.py report RUN

Only 'report', 'verify' and 'compare' join the held-out receipts. The
development stage reads the test manifests but never any test bill.
"""
import argparse
import json
from pathlib import Path
import subprocess

if __package__:
    from . import acquisition_value as v, activation_experiment as act
    from . import value_blocks as reserve
else:
    import acquisition_value as v
    import activation_experiment as act
    import value_blocks as reserve

b, p, ex, req = v.b, v.p, v.ex, act.req
ARMS = ("value", "marginal", "matched")
PANELS = ("screen", "first", "reserve")
STAGES = ("block", "activation", *PANELS)


def cases(panel):
    b.require(panel in PANELS, "Unknown panel")
    if panel == "screen":
        return ex.phase_cases("test")
    return reserve.first.cases() if panel == "first" else reserve.cases()


def account(models, name, goals, rows):
    inputs = v.observe(goals[0]["header"], goals[1]["header"])
    marginal = name == "marginal"
    label = v.numerator(models[int(marginal)], inputs)
    action = (1 if name == "matched" else 2) if label > 0 else int(marginal)
    b.require(name in ARMS and all(type(r["action"]) is int for r in rows)
              and type(rows[0]["label"]) is int, "Expected an integer forecast")
    flags, charges = req.account(rows, [(action, label if i == 0 else None)
                                        for i in range(len(goals)-1)])
    del flags["active"]  # This is one block decision, including the Pass fallback.
    return dict(flags, action=action, decision=1), charges


def decode(case, models, rows):
    arms = req.decode(case, models, rows, ARMS, account)
    b.require(arms["matched"]["labels"] == arms["value"]["labels"], "Control mismatch")
    return arms


runner = req.Runner("examples/ValueBenchmark.lean", v.valid, decode)


def load(out, examples, models, reference):
    """Match each live block against its independently measured fixed plan."""
    b.require(set(out.iterdir()) == {out / c["family"].replace("/", ".") for c in examples},
              "Missing or unexpected value block")
    rows = []
    for case, ref in zip(examples, reference, strict=True):
        row = runner.read_block(out / case["family"].replace("/", "."), case, models)
        b.require(row["family"] == ref["family"] and row["lines"] == ref["lines"],
                  "Incorrect value control")
        for a in row["arms"].values():
            fixed = ref["arms"][p.FIXED[a["action"]]]
            b.require(all(a[k] == fixed[k] for k in ("primary", "accepted", "used", "purchase")),
                      "Value decision changed proof outcomes")
        rows.append(row)
    return rows


def certify(out):
    result = subprocess.run(["lake", "env", "lean", "-j1", "--run", "examples/ValueCertificate.lean",
                             str((out / "certificates.json").resolve())],
                            cwd=b.ROOT, text=True, capture_output=True)
    b.require(not result.returncode, result.stdout + result.stderr)
    count = len(v.REFERENCES)*(1+len(v.STRENGTHS)*(len(v.WIDTHS)-1))
    b.require(json.loads(result.stdout) == dict(checked=count, unique=count),
              "Expected a unique optimum for every model")
    print("Checked all", count, "fitted forecasts in Lean", flush=True)


def manifest():
    """Only file identity, split and source plans enter the freeze."""
    reserve.check()
    reserve.first.check()
    result = {}
    names = {c["family"] for c in ex.cases() if c["split"] != "test"}
    for panel in PANELS:
        items = cases(panel)
        result[panel] = []
        b.require(items and len({c["group"] for c in items}) > 1, "No group comparison")
        for c in items:
            b.require(c["split"] == "test" and not c["prior"] and c["family"] not in names,
                      "Repeated or non-test file")
            names.add(c["family"])
            result[panel].append(dict(family=c["family"], group=c["group"],
                                      plan=ex.digest(c["plan"])))
    return result


def lock(root, create=False):
    """Rebuild the two ridge fits and verify the original controls before use."""
    triggers = act.lock(root)
    trees = json.loads((root / "policy.json").read_bytes())
    dev = [c for phase in ("anchors", "dev") for c in ex.phase_cases(phase)]
    fit, models, certs = v.fit(list(v.observations(ex.development(root), dev)))
    out = root / "value"
    panels = manifest()
    if create:
        out.mkdir(exist_ok=False)
    files = dict(fit=fit, policy=models, certificates=certs, manifest=panels)
    for k, data in files.items():
        ex.persist(out / f"{k}.json", data, create)
    code = ("value_blocks.py", "acquisition_value.py", "value_experiment.py",
            "ValueBenchmark.lean", "ValueCertificate.lean")
    receipt = dict(ex.environment(code), triggers=b.sha(root / "activation/lock.json"),
                   first=b.sha(root / "prospective/lock.json"),
                   proof=b.sha(b.ROOT / "Rati/Bridge/AcquisitionValue.lean"),
                   files={k: b.sha(out / f"{k}.json") for k in files})
    ex.persist(out / "lock.json", receipt, create)
    print("Frozen numerical models", fit["selected"], receipt["files"]["policy"], flush=True)
    if create:
        certify(out)
    return models, fit, trees, triggers


def measure(root, stage, jobs):
    b.require(jobs > 0, "Need a worker")
    models, _, trees, triggers = lock(root)
    out = root / "value"
    if stage == "block":
        p.measure(out / "test", cases("reserve"), trees, jobs)
    elif stage == "activation":
        act.runner.measure(out / "activation/test", cases("reserve"), triggers, jobs)
    else:
        runner.measure(out / stage, cases(stage), models, jobs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "lock", *STAGES, "report", "verify", "compare"))
    parser.add_argument("root", nargs="?", type=Path)
    parser.add_argument("repeat", nargs="?", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    action, root = args.action, args.root
    if (action == "build") == bool(root) or (action == "compare") != bool(args.repeat):
        parser.error("Supply one directory per run, two for compare and none for build")
    if action == "build":
        imports = sorted({f"Mathlib.{d.replace('/', '.')}" for c in cases("reserve")
                          for d, _, _ in reserve.overlap.imports(c["family"])[1]})
        subprocess.run(["lake", "build", "examples.PurchaseBenchmark", "examples.ActivationBenchmark",
                        "examples.ValueBenchmark", "examples.ValueCertificate", *imports],
                       cwd=b.ROOT, check=True)
    elif action == "lock":
        lock(root, create=True)
    elif action in STAGES:
        measure(root, action, args.jobs)
    else:
        if __package__:
            from . import value_report
        else:
            import value_report
        if action == "compare":
            value_report.compare(root, args.repeat)
        else:
            value_report.verify(root, create=action == "report")


if __name__ == "__main__":
    main()
