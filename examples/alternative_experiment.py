"""A paid choice between finding a definition and establishing a lemma.

Use an existing replay with the purchase and activation fits. Both training
ledgers must be locked before starting deployment measurements.

    python3 -B examples/alternative_experiment.py build
    python3 -B examples/alternative_experiment.py develop REPLAY
    python3 -B examples/alternative_experiment.py lock REPLAY
    python3 -B examples/alternative_experiment.py controls REPLAY
    python3 -B examples/alternative_experiment.py test REPLAY
    python3 -B examples/alternative_experiment.py earlier REPLAY
    python3 -B examples/alternative_experiment.py report REPLAY
    python3 -B examples/alternative_experiment.py compare REPLAY OTHER_REPLAY
"""
import argparse
import json
from pathlib import Path
import subprocess

if __package__:
    from . import alternative_policy as ap, alternative_blocks as fresh
    from . import inspection_experiment as previous, request_benchmark as req
else:
    import alternative_policy as ap
    import alternative_blocks as fresh
    import inspection_experiment as previous
    import request_benchmark as req

ex, b, p = ap.act.ex, ap.b, ap.p
PANELS = (*previous.value.PANELS, "second")
STAGES = ("develop", "controls", "test", "earlier")


def validate(models):
    b.require(isinstance(models, list) and len(models) in (0, len(ap.LIVE))
              and all(len(a) == ap.WIDTH and all(b.nat(x) and x < 3 for x in a) for a in models),
              "Bad alternative policies")
    if models:
        joint, lookup, purchase, replace, shared = models
        b.require(2 not in lookup and 1 not in purchase and 1 not in shared
                  and replace == [min(i, 1) for i in joint], "Wrong restrictions")


def account(models, name, goals, rows):
    decisions = []
    hint, checked, fee = None, False, 0
    for i, (g, r) in enumerate(zip(goals[1:], rows, strict=True), 1):
        if name in ap.FIXED:
            label, action = None, ap.FIXED.index(name)
        else:
            label = ap.act.signal(2, goals[0]["header"], g["header"], i)
            action = models[ap.LIVE.index(name)][label]
        decisions.append((action, label))
        start = action == 1 and not checked
        if start:
            checked, hint, fee = True, r["hint"], r["lookup"]
            b.require(hint is None or isinstance(hint, str) and hint, "Malformed hint")
        b.require(b.nat(r["lookup"]) and (r["lookup"] > 0) == start and r["checked"] is checked
                  and r["hint"] == hint and r["work"] >=
                  r["primary"]["work"]+r["setup"]+r["lookup"]+r["fee"],
                  "Unpaid or unstable definition lookup")
    status, charges = req.account(rows, decisions)
    status.update(hint=hint, actions=[a for a, _ in decisions])
    return status, dict(charges, lookup=fee)


def decode(case, models, rows):
    names = ap.FIXED + (ap.LIVE if models else ())
    arms = req.decode(case, models, rows, names, account)
    hint = arms["expand"]["hint"]
    for arm in arms.values():
        b.require(arm["hint"] == (hint if 1 in arm["actions"] else None), "Different hint")
        for i, action in enumerate(arm["actions"], 1):
            key = ap.FIXED[action] if action != 1 or hint else "direct"
            control = arms[key]
            b.require(arm["primary"][i-1] == control["primary"][i-1] and
                      (i in arm["used"]) == (i in control["used"]), "Proof mismatch")
    return arms


runner = req.Runner("examples/AlternativeBenchmark.lean", validate, decode)


def ledger(case, row):
    goals = case["plan"]["goals"]
    arms = [row["arms"][k] for k in ap.FIXED]
    requests = []
    for i, g in enumerate(goals[1:], 1):
        j = ap.act.signal(2, goals[0]["header"], g["header"], i)
        requests.append(ap.Request(g["line"], j, tuple(i in a["accepted"] for a in arms),
                                   tuple(a["commands"][i-1] for a in arms), i in arms[2]["used"]))
    return ap.File(row["family"], arms[1]["hint"], arms[1]["lookup"], arms[2]["setup"],
                   tuple(requests))


def load(folder, cases, models, reference):
    b.require(set(folder.iterdir()) == {folder / c["family"].replace("/", ".") for c in cases},
              "Unexpected alternative measurements")
    rows = []
    for case, control in zip(cases, reference, strict=True):
        path = folder / case["family"].replace("/", ".")
        row = runner.read_block(path, case, models)
        b.require(row["family"] == control["family"], "Mismatched comparison")
        for key in ("direct", "buy"):
            a, z = row["arms"][key], control["arms"][key]
            b.require(a["primary"] == z["primary"] and a["used"] == z["used"],
                      f"Changed original {key} results for {row['family']}")
        rows.append(row)
    return rows, [ledger(c, t) for c, t in zip(cases, rows, strict=True)]


def prior_cases(panel):
    return previous.fresh.cases() if panel == "second" else previous.value.cases(panel)


def earlier_controls(root, panel, cases):
    if panel == "second":
        return p.load(root / "inspection/controls", cases)
    folder = root / dict(screen=".", first="prospective", reserve="value")[panel]
    return p.load(folder / "test", cases, json.loads((root / "policy.json").read_bytes()))


def manifest():
    fresh.check()
    seen = {c["family"] for c in previous.development()}
    seen.update(c["family"] for panel in PANELS for c in prior_cases(panel))
    cases = fresh.cases()
    b.require(len({c["group"] for c in cases}) > 1, "Missing evaluation groups")
    for c in cases:
        b.require(c["family"] not in seen and c["split"] == "test" and not c["prior"],
                  "Repeated alternative file")
        seen.add(c["family"])
    return [dict(family=c["family"], group=c["group"], plan=ex.digest(c["plan"])) for c in cases]


def certify(path):
    subprocess.run(["lake", "env", "lean", "-j1", "--run", "examples/AlternativeCertificate.lean",
                    str(path.resolve())], check=True, cwd=b.ROOT)


def development(root):
    return load(root / "alternative/develop", previous.development(), [], ex.development(root))


def split(files):
    groups = [[], []]
    names = [set(), set()]
    for c, f in zip(previous.development(), files, strict=True):
        b.require(c["family"] == f.family, "Unmatched development ledger")
        i = ("train", "val").index(c["split"])
        names[i].add(c["group"])
        groups[i].append(f)
    b.require(all(groups) and names[0].isdisjoint(names[1]), "Group repeated across splits")
    return groups


def lock(root, create=False):
    out = root / "alternative"
    if create:
        b.require(not any((out / k).exists() for k in ("controls", "test", "earlier")),
                  "Cannot train after measuring deployment")
    triggers = previous.value.act.lock(root)
    b.require(triggers["scope"] == 2, "Different signal for the earlier Shared trigger")
    rows, files = development(root)
    train, val = split(files)
    fit = ap.fit(train)
    models = ap.policies(fit, triggers["shared"])
    validate(models)
    validation = {key: ap.simulate(val, a) for key, a in zip(ap.LIVE, models, strict=True)}
    parts = dict(manifest=manifest(), fit=[fit], policy=models, validation=validation)
    for k, obj in parts.items():
        ex.persist(out / (k + ".json"), obj, create)
    code = ("AlternativeBenchmark.lean", "AlternativeCore.lean", "AlternativeCertificate.lean",
            "alternative_policy.py", "alternative_blocks.py", "alternative_experiment.py",
            "inspection_blocks.py", "inspection_experiment.py", "value_blocks.py",
            "prospective_blocks.py", "purchase_report.py")
    stamp = dict(ex.environment(code), triggers=b.sha(root / "activation/lock.json"),
                 measurements={a["family"]: a["digest"] for a in rows},
                 theorem=b.sha(b.ROOT / "Rati/Bridge/ActivationAlternatives.lean"),
                 files={k: b.sha(out / (k + ".json")) for k in parts})
    ex.persist(out / "lock.json", stamp, create)
    print("Frozen alternative policies", stamp["files"]["policy"], flush=True)
    if create:
        certify(out / "fit.json")
        for name, a in zip(ap.LIVE, models, strict=True):
            print(name, a, ap.simulate(train, a)["net"], validation[name]["net"])
    return models


def measure(root, stage, jobs):
    b.require(jobs > 0, "Need a worker")
    out = root / "alternative"
    if stage == "develop":
        runner.measure(out / stage, previous.development(), [], jobs)
        return
    models = lock(root)
    if stage == "controls":
        p.measure(out / stage, fresh.cases(), (), jobs)
    elif stage == "test":
        runner.measure(out / stage, fresh.cases(), models, jobs)
    elif stage == "earlier":
        for panel in PANELS:
            runner.measure(out / stage / panel, prior_cases(panel), [], jobs)
    else:
        raise ValueError("Unknown measurement")


def verify(root, create=False):
    if __package__:
        from . import alternative_report
    else:
        import alternative_report
    return alternative_report.study(root, create)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=("build", *STAGES, "lock", "report", "verify", "compare"))
    parser.add_argument("root", type=Path, nargs="?")
    parser.add_argument("repeat", type=Path, nargs="?")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if ((args.action == "build") == bool(args.root)
            or (args.action == "compare") != bool(args.repeat)):
        parser.error("Supply a directory except for build, and a second for compare")
    if args.action == "build":
        modules = sorted({f"Mathlib.{f.replace('/', '.')}" for c in fresh.cases()
                          for f, _, _ in fresh.overlap.imports(c["family"])[1]})
        subprocess.run(["lake", "build", "examples.PurchaseBenchmark", "examples.AlternativeBenchmark",
                        "examples.AlternativeExamples", "examples.AlternativeCertificate", *modules],
                       cwd=b.ROOT, check=True)
    elif args.action in STAGES:
        measure(args.root, args.action, args.jobs)
    elif args.action == "lock":
        lock(args.root, True)
    else:
        summary = verify(args.root, args.action == "report")
        if args.repeat:
            b.require(summary == verify(args.repeat), "Changed retrieval, fit, decision or proof")
            print("Both alternative studies agree on definitions, choices and proofs")


if __name__ == "__main__":
    main()
