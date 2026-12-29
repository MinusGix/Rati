"""Transport fixed purchase policies to the first suitable offer in each file.

Run after option_experiment.py has locked all three policies. This extra
sample can only be deployed and verified. It is never used for fitting.
"""
import argparse
import json
from pathlib import Path
import subprocess

if __package__:
    from . import option_experiment as history, prospective_blocks as panel
    from . import purchase_diagnostics, purchase_overlap as overlap
else:
    import option_experiment as history
    import prospective_blocks as panel
    import purchase_diagnostics
    import purchase_overlap as overlap

b, ex, p, act, report = history.b, history.ex, history.p, history.act, history.report


def audit(cases):
    prior = ex.cases()
    dev = [r for r in prior if r["split"] != "test"]
    names = {c["family"] for c in cases}
    old = {f for _, f, *_ in ex.blocks.SCREEN}
    b.require(len(names) == len(cases) and names.isdisjoint(old)
              and names.isdisjoint(w.family for w in ex.transfer_streams.WINDOWS.values())
              and all(c["split"] == "test" and not c["prior"] for c in cases),
              "Challenge includes a development or previous screening file")
    sources = {c["family"] for c in dev}
    used = sources.union(*(overlap.dependencies(f, raw=True) for f in sources))
    b.require(names.isdisjoint(used), "Reachable from a development import")

    def headers(rows):
        return {(r["family"], g["line"]): g["header"] for r in rows for g in r["plan"]["goals"]}

    current = headers(cases)
    matches = {name: overlap.compare(before, current) for name, before in (
        ("dev", headers(dev)), ("first_panel", headers(prior)), ("prior", overlap.prior()),
        ("bounds", overlap.bounds()))}
    b.require(not any(x["same_files"] for x in matches.values()), "Reused a previous file")
    return dict(statements=matches, features=overlap.feature_overlap(dev, cases),
                dev_closure=ex.digest(sorted(used)))


def lock(root, create=False):
    out = root / "prospective"
    # This call verifies all three models against their original training receipts.
    model = history.lock(root)
    trees = json.loads((root / "policy.json").read_text())
    panel.check()
    cases = panel.cases()
    manifest = [dict(family=r["family"], group=r["group"], plan=ex.digest(r["plan"]),
                     lines=[g["line"] for g in r["plan"]["goals"]]) for r in cases]
    check = audit(cases)
    if create:
        out.mkdir(exist_ok=False)
    ex.persist(out / "manifest.json", manifest, create)
    ex.persist(out / "overlap.json", check, create)
    code = ("prospective_blocks.py", "prospective_experiment.py", "acquisition_selection.py",
            "purchase_overlap.py")
    meta = dict(ex.environment(code), original=b.sha(root / "option/lock.json"),
                manifest=b.sha(out / "manifest.json"), overlap=b.sha(out / "overlap.json"))
    ex.persist(out / "lock.json", meta, create)
    print("Frozen challenge", meta["manifest"], flush=True)
    return cases, trees, model


def measure(root, stage, jobs):
    out = root / "prospective"
    cases, trees, model = lock(root)
    b.require(jobs > 0, "Need a worker")
    if stage in ("run", "test"):
        p.measure(out / "test", cases, trees, jobs)
    if stage in ("run", "activation"):
        act.runner.measure(out / "activation/test", cases, model["pooled"], jobs)
    if stage in ("run", "option"):
        history.runner.measure(out / "option/test", cases, model, jobs)


def verify(root, create=False):
    out = root / "prospective"
    cases, trees, model = lock(root)
    ref = p.load(out / "test", cases, trees)
    triggers = act.runner.load(out / "activation/test", cases, model["pooled"], ref)
    options = history.runner.load(out / "option/test", cases, model, ref)
    fit = json.loads((root / "fit.json").read_text())
    primary = dict(splits=dict(test=report.summary(ref, p.FIXED, p.LIVE)),
                   signals=report.signals(ref, fit))
    activation = report.activation(triggers, model["pooled"], act.FIXED, act.LIVE, ref,
                                   subgroups=False)
    for result, rows in ((primary, ref), (activation, triggers)):
        result["measurements"] = {r["family"]: r["digest"] for r in rows}
    result = dict(block=primary, activation=activation, option=history.study(options, ref, triggers),
                  charges=purchase_diagnostics.study(out, ref, triggers, options))
    ex.persist(out / "results.json", result, create)
    for k in ("block", "activation", "option"):
        report.brief(result[k])
    return (ref, trees), (triggers, model["pooled"]), (options, model)


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    actions = ("build", "run", "lock", "test", "activation", "option", "report", "verify", "compare")
    arg.add_argument("action", choices=actions)
    arg.add_argument("root", nargs="?", type=Path)
    arg.add_argument("repeat", nargs="?", type=Path)
    arg.add_argument("--jobs", type=int, default=1)
    opts = arg.parse_args()
    action, root = opts.action, opts.root
    if action == "build":
        # A challenge file need not have been compiled. Replay only imports
        # its prerequisites and elaborates its source in chronological order.
        imports = sorted({f"Mathlib.{d.replace('/', '.')}" for c in panel.cases()
                          for d, _, _ in overlap.imports(c["family"])[1]})
        subprocess.run(["lake", "build", "examples.PurchaseBenchmark",
                        "examples.ActivationBenchmark", "examples.OptionBenchmark", *imports],
                       cwd=b.ROOT, check=True)
        return
    if not root or action == "compare" and not opts.repeat:
        arg.error("Supply the required run directories")
    if action in ("run", "lock"):
        lock(root, create=True)
    if action in ("run", "test", "activation", "option"):
        measure(root, action, opts.jobs)
    if action in ("run", "report", "verify"):
        verify(root, create=action != "verify")
    if action == "compare":
        (a, m), t, h = verify(root)
        (c, n), v, g = verify(opts.repeat)
        b.require(m == n and list(ex.signatures(a)) == list(ex.signatures(c)),
                  "Policy, decision or tracked use differs")
        history.compare_one(t, v)
        history.compare_one(h, g)
        print("Same fits, decisions, solved statements and tracked helper uses on the challenge")


if __name__ == "__main__":
    main()
