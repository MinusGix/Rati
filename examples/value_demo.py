"""Train from a compact development ledger and replay a single file.

    python3 -B examples/value_demo.py fit
    python3 -B examples/value_demo.py run --family Data/Nat/PrimeFin

The CSV has only the development outcomes of measurement 1. The 'check'
mode verifies them against the full raw receipts in that measurement.
"""
import argparse
import csv
from fractions import Fraction as Q
import io
import json
from math import sqrt
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import acquisition_study, value_experiment as study
else:
    import acquisition_study
    import value_experiment as study

v, b, ex, p = study.v, study.b, study.ex, study.p
LEDGER = Path(__file__).with_name("value_training.csv")
FIELDS = ["family", "group", "split", "buy_minus_direct_raw", "buy_minus_pass_raw"]


def cases():
    return [c for phase in ("anchors", "dev") for c in ex.phase_cases(phase)]


def compact(root):
    """Extract targets including the complete setup bill from development files only."""
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(FIELDS)
    for row in v.observations(ex.development(root), cases()):
        writer.writerow((row.family, row.group, row.split, *row.gains))
    return out.getvalue()


def data(source):
    """Reconstruct the same anonymous views from the pinned Mathlib sources."""
    result = []
    table = csv.DictReader(io.StringIO(source))
    b.require(table.fieldnames == FIELDS, "Incorrect columns in value ledger")
    for row, example in zip(table, cases(), strict=True):
        b.require(set(row) == set(FIELDS) and all(row[k] == example[k] for k in FIELDS[:3])
                  and row["split"] in ("train", "val"), "Unexpected development example")
        inputs = v.observe(*(g["header"] for g in example["plan"]["goals"][:2]))
        gains = tuple(int(row[k]) for k in FIELDS[3:])
        result.append(v.Observation(*(row[k] for k in FIELDS[:3]), inputs, gains))
    return result


def train(out, verify=None):
    source = LEDGER.read_text()
    if verify:
        b.require(source == compact(verify), "Development ledger differs from receipts")
    examples = data(source)
    count = sum(o.split == "val" for o in examples)
    print("Training on", len(examples)-count, "files, selecting on", count, flush=True)
    fit, models, certificates = v.fit(examples)
    if verify:
        for k, artifact in (("fit", fit), ("policy", models), ("certificates", certificates)):
            ex.persist(verify / "value" / f"{k}.json", artifact, False)
    for i, ref in enumerate(v.REFERENCES):
        selected = fit["selected"][i]
        item = fit["candidates"][selected]
        penalty = Q(*item["strength"])

        def error(c):
            return sqrt(float(Q(c["squared"][i])/count))/1000

        scope = ("constant", "offer", "offer + first request", "overlap bin")[item["scope"]]
        print(f"Buy vs {ref:6}  {scope:22}  penalty {penalty}  "
              f"validation RMSE {error(item):.3f}  constant {error(fit['candidates'][0]):.3f}")
    ex.persist(out / "certificates.json", certificates, True)
    return models


def deploy(out, models, family):
    examples = cases() + [c for key in study.PANELS for c in study.cases(key)]
    panel = [c for c in examples if c["family"] == family]
    b.require(len(panel) == 1, "Select a file in one of the supplied-offer panels")
    case, = panel
    print("Replaying", family, "from", case["split"], flush=True)
    offer, request = case["plan"]["goals"][:2]
    x = v.observe(offer["header"], request["header"])
    for ref, model in zip(v.REFERENCES, models, strict=True):
        pred = v.predict(model, x)
        print(f"Buy vs {ref:6}  forecast {float(pred/1000):+10.3f}  "
              f"choose {'buy' if pred > 0 else ref}", flush=True)
    imports = (f"Mathlib.{f.replace('/', '.')}" for f, _, _ in study.reserve.overlap.imports(family)[1])
    acquisition_study.run("lake", "build", "examples.PurchaseBenchmark", "examples.ValueBenchmark",
                          *imports)
    # Use the same seven-way rotations as the original control measurement.
    trees = json.loads(LEDGER.with_name("purchase_policy.json").read_bytes())
    p.measure(out / "control", panel, trees, 1)
    raw = p.load(out / "control", panel, trees)
    study.runner.measure(out / "live", panel, models, 1)
    live, = study.load(out / "live", panel, models, raw)
    controls = raw[0]["arms"]
    best = max(p.FIXED, key=lambda a: v.policy.utility(controls[a]))
    base = v.policy.utility(controls[best])
    print("Best fixed at", v.policy.PRICE, "configured heartbeats per proof is", best)
    print("Plan       Action  Proved   Setup   Decide     Work   Gain vs best")
    for k in (*p.FIXED, *study.ARMS):
        a = controls[k] if k in p.FIXED else live["arms"][k]
        print(f"{k:10} {p.FIXED[a['action']]:7} {len(a['accepted']):2}/{len(a['primary']):<2} "
              f"{a['setup']/1000:8.3f} {a['fee']/1000:7.3f} {a['work']/1000:9.3f} "
              f"{(v.policy.utility(a)-base)/1000:+11.3f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("fit", "run", "check"))
    parser.add_argument("root", type=Path, nargs="?")
    parser.add_argument("--family")
    args = parser.parse_args()
    if (args.action == "check") != bool(args.root) or args.family and args.action != "run":
        parser.error("Supply replay1 only for check and a family only for run")
    with TemporaryDirectory() as temp:
        out = Path(temp)
        models = train(out, args.root)
        if args.action != "check":
            acquisition_study.run("lake", "build", "examples.ValueCertificate")
            study.certify(out)
        if args.action == "run":
            deploy(out, models, args.family or "Data/Nat/PrimeFin")


if __name__ == "__main__":
    main()
