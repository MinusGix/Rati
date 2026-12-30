"""Fit definition and lemma choices and deploy them on one proof file.

    python3 -B examples/alternative_demo.py fit
    python3 -B examples/alternative_demo.py run
    python3 -B examples/alternative_demo.py check REPLAY1
"""
import argparse
import csv
import io
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import acquisition_study, alternative_experiment as study, inspection_demo
else:
    import acquisition_study
    import alternative_experiment as study
    import inspection_demo

ap, b, ex = study.ap, study.b, study.ex
LEDGER = Path(__file__).with_name("alternative_training.csv")
FIELDS = ("family", "lookup", "hint", "setup", "proved", "cited", *ap.FIXED)


def compact(root):
    _, files = study.development(root)
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(FIELDS)
    for f in files:
        outcome = ["".join(str(int(z)) for z in q.solved) for q in f.requests]
        work = [" ".join(str(q.work[i]) for q in f.requests) for i in range(3)]
        used = "".join(str(int(q.cited)) for q in f.requests)
        writer.writerow((f.family, f.lookup, f.hint or "", f.setup, " ".join(outcome), used, *work))
    return out.getvalue()


def records(source):
    rows = csv.reader(io.StringIO(source))
    b.require(tuple(next(rows)) == FIELDS, "Wrong alternative ledger header")
    data = []
    for row, case in zip(rows, study.previous.development(), strict=True):
        family, lookup, hint, setup, solved, used, *work = row
        b.require(case["family"] == family and len(work) == 3 and int(lookup) > 0 and int(setup) > 0,
                  "Invalid development account")
        samples = []
        offer, *goals = case["plan"]["goals"]
        columns = [map(int, col.split()) for col in work]
        for i, (g, mask, cited, *costs) in enumerate(zip(goals, solved.split(), used, *columns,
                                                         strict=True), 1):
            b.require(len(mask) == 3 and set(mask+cited) <= {"0", "1"}
                      and all(x > 0 for x in costs) and (hint or mask[0] == mask[1]),
                      "Invalid development request")
            label = ap.act.signal(2, offer["header"], g["header"], i)
            samples.append(ap.Request(g["line"], label, tuple(z == "1" for z in mask),
                                      tuple(costs), cited == "1"))
        data.append(ap.File(family, hint or None, int(lookup), int(setup), tuple(samples)))
    return data


def train(source, verify=None):
    train_files, val = study.split(records(source))
    fit = ap.fit(train_files)
    # Original Shared is a fixed comparator, fitted in the prior study.
    original = inspection_demo.train(inspection_demo.LEDGER.read_text())
    models = ap.policies(fit, original["model"]["shared"])
    study.validate(models)
    if verify:
        b.require(source == compact(verify), "Different development charges")
        ex.persist(verify / "alternative/fit.json", [fit], False)
        ex.persist(verify / "alternative/policy.json", models, False)
    print("Net gain over Direct before dispatch, configured heartbeats")
    print("Model      Train     Validation   Actions for signals 0 through 15")
    for key, actions in zip(ap.LIVE, models, strict=True):
        a, z = (ap.simulate(files, actions)["net"]/1000 for files in (train_files, val))
        print(f"{key:9} {a:10.3f} {z:10.3f}    {''.join('DEB'[i] for i in actions)}")
    return fit, models


def deploy(folder, models, family):
    candidates = study.previous.development()+study.fresh.cases()
    candidates.extend(c for k in study.PANELS for c in study.prior_cases(k))
    panel = [c for c in candidates if c["family"] == family]
    b.require(len(panel) == 1, "Choose a single file with a supplied offer")
    imports = ("Mathlib."+f.replace("/", ".") for f, _, _ in study.fresh.overlap.imports(family)[1])
    acquisition_study.run("lake", "build", "examples.PurchaseBenchmark",
                          "examples.AlternativeBenchmark", *imports)
    print("Replaying", family, flush=True)
    study.p.measure(folder / "controls", panel, (), 1)
    controls = study.p.load(folder / "controls", panel)
    study.runner.measure(folder / "test", panel, models, 1)
    (live,), (f,) = study.load(folder / "test", panel, models, controls)
    print("Retrieved definition", f.hint or "(none)")
    print("Plan        Actions     Solved    Lookup    Setup   Decision   Net vs Direct")
    direct = ap.p.policy.utility(live["arms"]["direct"])
    for key, a in live["arms"].items():
        net = ap.p.policy.utility(a)-direct
        names = "".join("DEB"[i] for i in a["actions"])
        print(f"{key:11} {names:8} {len(a['accepted']):6} {a['lookup']/1000:10.3f}"
              f" {a['setup']/1000:9.3f} {a['fee']/1000:9.3f} {net/1000:14.3f}")
    print("D Direct, E lookup and expand if found, B buy and offer the lemma")
    print("Source lines", live["lines"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("fit", "run", "check"))
    parser.add_argument("root", nargs="?", type=Path)
    parser.add_argument("--family")
    args = parser.parse_args()
    if (args.action == "check") != bool(args.root) or (args.family and args.action != "run"):
        parser.error("Use a directory only with check, and --family only with run")
    fit, models = train(LEDGER.read_text(), args.root)
    with TemporaryDirectory() as temp:
        folder = Path(temp)
        ex.persist(folder / "fit.json", [fit], True)
        acquisition_study.run("lake", "build", "examples.AlternativeCertificate")
        study.certify(folder / "fit.json")
        if args.action == "run":
            deploy(folder, models, args.family or "Dynamics/TopologicalEntropy/DynamicalEntourage")


if __name__ == "__main__":
    main()
