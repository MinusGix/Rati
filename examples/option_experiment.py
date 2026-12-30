"""Train the history-dependent policy before any of the three deployments.

    python3 -B examples/option_experiment.py build
    python3 -B examples/option_experiment.py run NEW_DIRECTORY --jobs 2
    python3 -B examples/option_experiment.py compare DIRECTORY REPEAT
"""
import argparse
from pathlib import Path
import subprocess

if __package__:
    from . import activation_experiment as act, option_policy as op, purchase_report as report
else:
    import activation_experiment as act
    import option_policy as op
    import purchase_report as report

b, ex, p, ap, req = act.b, act.ex, act.p, act.ap, act.req


def lock(root, create=False):
    out = root / "option"
    if create:
        b.require(all(not path.exists() for path in (root / "test", root / "activation/test",
                                                     root / "prospective", out)),
                  "Cannot train after deploying")
        out.mkdir()
    pooled = act.lock(root)
    samples = [ap.extract(root, c) for phase in ("anchors", "dev") for c in ex.phase_cases(phase)]
    fit = op.fit([r for r in samples if r.split == "train"], pooled)
    val = [r for r in samples if r.split == "val"]
    fit["val"] = {a: op.replay(fit["model"], val, a) for a in op.ARMS[:-1]}
    ex.persist(out / "fit.json", fit, create)
    ex.persist(out / "policy.json", fit["model"], create)
    code = ("OptionBenchmark.lean", "OptionPolicy.lean", "OptionCertificate.lean",
            "option_experiment.py", "option_policy.py")
    meta = dict(ex.environment(code), activation=b.sha(root / "activation/lock.json"),
                bridge=b.sha(b.ROOT / "Rati/Bridge/AcquisitionOption.lean"),
                fit=b.sha(out / "fit.json"), policy=b.sha(out / "policy.json"))
    ex.persist(out / "lock.json", meta, create)
    print("Frozen history policy", meta["policy"], flush=True)
    return fit["model"]


def certify(root):
    subprocess.run(["lake", "env", "lean", "-j1", "--run", "examples/OptionCertificate.lean",
                    str((root / "option/fit.json").resolve())], cwd=b.ROOT, check=True)


def account(model, name, goals, rows):
    labels = [ap.signal(model["pooled"]["scope"], goals[0]["header"], g["header"], i)
              for i, g in enumerate(goals[1:], 1)]
    decisions = []
    cursors = []
    for label, r, (j, owned, action) in zip(labels, rows, op.path(model, name, labels), strict=True):
        b.require(b.nat(r["cursor"]) and r["cursor"] == j and r["ownedBefore"] is owned,
                  "Wrong history or ownership")
        cursors.append(j)
        decisions.append((action, label))
    flags, charges = req.account(rows, decisions)
    return dict(flags, cursors=cursors), charges


def decode(case, model, rows):
    arms = req.decode(case, model, rows, op.ARMS, account)
    a, m, s = (arms[k] for k in ("option", "myopic", "shadow"))
    b.require(a["active"] == s["active"] and a["cursors"] == s["cursors"] == m["cursors"]
              and set(m["active"]) <= set(a["active"]), "History or myopic action mismatch")
    return arms


runner = req.Runner("examples/OptionBenchmark.lean", op.validate, decode)


def measure(root, jobs):
    runner.measure(root / "option/test", ex.phase_cases("test"), lock(root), jobs)


def study(rows, reference, triggers):
    """Keep all four block baselines fixed. Compare the three paired mechanisms."""
    joint = report.paired_controls(rows, reference, op.ARMS)
    board = report.summary(joint, p.FIXED, op.ARMS)
    details = {}
    unknown = 0
    for r, t in zip(joint, triggers, strict=True):
        b.require((r["family"], r["lines"]) == (t["family"], t["lines"]),
                  "Activation and history panels differ")
        a, m = r["arms"]["option"], r["arms"]["myopic"]
        r["arms"]["shared"] = t["arms"]["shared"]
        unknown += a["cursors"].count(1)
        details[r["family"]] = dict(group=r["group"], lines=r["lines"],
                                     cursors=a["cursors"], labels=a["labels"],
                                     extra=sorted(set(a["active"])-set(m["active"])),
                                     purchase={k: r["arms"][k]["purchase"] for k in op.ARMS},
                                     active={k: r["arms"][k]["active"] for k in op.ARMS})
    return dict(splits=dict(test=board), unknown=unknown, streams=details,
                vs={k: report.paired(joint, "option", k) for k in (*op.ARMS[1:], "shared")},
                measurements={r["family"]: r["digest"] for r in rows})


def verify(root, create=False):
    model = lock(root)
    certify(root)
    cases = ex.phase_cases("test")
    reference = p.load(root / "test", cases, ex.lock(root)[2])
    triggers = act.load(root, model["pooled"], reference)
    rows = runner.load(root / "option/test", cases, model, reference)
    result = study(rows, reference, triggers)
    if __package__:
        from . import purchase_diagnostics
    else:
        import purchase_diagnostics
    result["charges"] = purchase_diagnostics.study(root, reference, triggers, rows)
    ex.persist(root / "option/results.json", result, create)
    report.brief(result)
    return rows, model


def compare_one(first, second):
    a, m = first
    c, n = second
    b.require(m == n and list(act.signatures(a)) == list(act.signatures(c)),
              "Decisions or tracked uses differ across runs")


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("action", choices=("build", "run", "lock", "test", "report", "verify", "compare"))
    arg.add_argument("root", nargs="?", type=Path)
    arg.add_argument("repeat", nargs="?", type=Path)
    arg.add_argument("--jobs", type=int, default=1)
    opts = arg.parse_args()
    action, root = opts.action, opts.root
    if action == "build":
        ex.build()
        subprocess.run(["lake", "build", "examples.ActivationBenchmark",
                        "examples.ActivationCertificate", "examples.OptionBenchmark",
                        "examples.OptionCertificate"], cwd=b.ROOT, check=True)
        return
    if not root or action == "compare" and not opts.repeat:
        arg.error("Expected run directories")
    if action == "run":
        for phase in ("anchors", "dev"):
            ex.measure(root, phase, opts.jobs)
        ex.lock(root, create=True)
        act.lock(root, create=True)
        act.certify(root)
    if action in ("run", "lock"):
        lock(root, create=True)
        certify(root)
    if action == "run":
        ex.measure(root, "test", opts.jobs)
        act.measure(root, opts.jobs)
    if action in ("run", "test"):
        measure(root, opts.jobs)
    if action in ("verify", "run", "report"):
        if action != "report":
            ex.verify(root, create=action == "run")
            act.verify(root, create=action == "run")
        verify(root, create=action != "verify")
    if action == "compare":
        ex.compare(root, opts.repeat)
        compare_one(act.verify(root), act.verify(opts.repeat))
        compare_one(verify(root), verify(opts.repeat))
        print("Same fits, decisions, solved statements and tracked helper uses")


if __name__ == "__main__":
    main()
