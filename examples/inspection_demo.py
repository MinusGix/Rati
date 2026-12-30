"""Train the paid inspection trigger, then run one Mathlib file in Lean.

    python3 -B examples/inspection_demo.py fit
    python3 -B examples/inspection_demo.py run --family Data/Nat/PrimeFin
    python3 -B examples/inspection_demo.py check REPLAY1

The compact ledger is from development only. The 'check' command verifies
each entry and the resulting policies against the original measurement.
"""
import argparse
import csv
from fractions import Fraction
import io
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import acquisition_study, inspection_experiment as study
else:
    import acquisition_study
    import inspection_experiment as study

ip, ex, p, b = study.ip, study.ex, study.p, study.b
ap = ip.ap
LEDGER = Path(__file__).with_name("inspection_training.csv")
FIELDS = ("family", "split", "setup", "recursive", "hits", "fees", "proofs", "work", "uses")


def compact(root):
    cases = study.development()
    samples = study.read_samples(root / "inspection/observe", cases)
    files = study.combine(lambda c: root / ("anchors" if c["prior"] else "dev"), cases,
                          ex.development(root), samples)
    output = io.StringIO()
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(FIELDS)
    for f in files:
        columns = (" ".join(str(int(getattr(q, field))) for q in f.queries)
                   for field in ("hit", "inspection", "proofs", "work", "used"))
        writer.writerow((f.family, f.split, f.setup, int(f.queries[0].recursive), *columns))
    return output.getvalue()


def records(source):
    files, blocks = [], []
    table = csv.reader(io.StringIO(source))
    b.require(tuple(next(table)) == FIELDS, "Unexpected ledger columns")
    for row, case in zip(table, study.development(), strict=True):
        family, split, setup, recursive, *columns = row
        b.require(family == case["family"] and split == case["split"]
                  and split in ("train", "val") and recursive in ("0", "1")
                  and len(columns) == 5, "Incorrect development manifest")
        offer, *requests = case["plan"]["goals"]
        signals = tuple(tuple(ap.signal(k, offer["header"], g["header"], i)
                              for i, g in enumerate(requests, 1)) for k in range(len(ap.WIDTHS)))
        queries = []
        data = (map(int, field.split()) for field in columns)
        for g, j, hit, fee, proof, work, used in zip(requests, signals[2], *data, strict=True):
            b.require(hit in (0, 1) and fee > 0 and proof in (-1, 0, 1) and used in (0, 1),
                      "Malformed query")
            queries.append(ip.Query(g["line"], j, bool(hit), bool(int(recursive)),
                                    fee, proof, work, bool(used)))
        files.append(ip.File(family, split, int(setup), tuple(queries)))
        gains = tuple(1000*ip.PRIZE*q.proofs-q.work for q in queries)
        blocks.append(ap.Block(family, case["group"], split, int(setup), gains, signals))
    return files, blocks


def train(source):
    files, blocks = records(source)
    return ip.fit(files, ap.fit(blocks)["model"])


def display(fit):
    print("Simulation in configured heartbeats, before cheap decisions and routing")
    print("Model       Checks on train   Net on train   Net on validation")
    for key in ("shared", "repeated", "inspect", "free", "eager", "rule"):
        tr, val = fit["training"][key], fit["validation"][key]
        print(f"{key:10} {tr['checks']:16} {tr['net']/1000:+14.3f} {val['net']/1000:+19.3f}")
    print("Signal j uses columns 2j (no) and 2j + 1 (yes). Upper prices rounded.")
    print("Upper proof price    Bins checked    Activated columns")
    for item in fit["path"]["segments"]:
        price = float(Fraction(item["end"]))
        calls = [j for j in range(ip.WIDTH) if ip.split(item["active"], j)]
        print(f"{price:17.3f}    {str(calls):15} {item['active']}")


def deploy(out, model, family):
    cases = study.development() + study.fresh.cases()
    cases.extend(c for key in study.value.PANELS for c in study.value.cases(key))
    panel = [c for c in cases if c["family"] == family]
    b.require(len(panel) == 1, "Choose a file from one of the supplied-offer panels")
    imports = ("Mathlib." + f.replace("/", ".") for f, _, _ in study.fresh.overlap.imports(family)[1])
    acquisition_study.run("lake", "build", "examples.PurchaseBenchmark",
                          "examples.InspectionBenchmark", *imports)
    print("Checking", family, "from", panel[0]["split"], flush=True)
    p.measure(out / "controls", panel, (), 1)
    controls = p.load(out / "controls", panel)
    ip.runner.measure(out / "test", panel, model, 1)
    live, = ip.runner.load(out / "test", panel, model, controls)
    arms = {**controls[0]["arms"], **live["arms"]}
    print("Line   Bin   Inspect?   Test if asked   Search")
    a = arms["inspect"]
    for i, (line, j, answer) in enumerate(zip(live["lines"], a["labels"],
                                             arms["rule"]["answers"], strict=True), 1):
        looked = i in a["calls"]
        reply = ("yes" if ip.checked(answer) else "no") if looked else "—"
        route = "Buy" if i in a["active"] else "Direct"
        print(f"{line:4} {j:5} {str(looked):>10} {reply:>15}   {route}")
    print("Policy     Proofs   Checks    Setup   Decision    Gain vs Direct")
    base = p.policy.utility(arms["direct"])
    for name, a in arms.items():
        gain = p.policy.utility(a) - base
        print(f"{name:10} {len(a['accepted']):6} {len(a.get('calls', [])):8} "
              f"{a['setup']/1000:8.3f} {a['fee']/1000:10.3f} {gain/1000:+17.3f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("fit", "check", "run"))
    parser.add_argument("root", type=Path, nargs="?")
    parser.add_argument("--family")
    args = parser.parse_args()
    if bool(args.root) != (args.action == "check") or args.family and args.action != "run":
        parser.error("Supply replay1 only for check and a family only for run")
    source = LEDGER.read_text()
    fit = train(source)
    if args.root:
        b.require(source == compact(args.root), "Evidence differs from original receipts")
        previous = json.loads((args.root / "inspection/fit.json").read_bytes())
        b.require(all(v == previous[k] for k, v in fit.items()), "Different training result")
    display(fit)
    with TemporaryDirectory() as tmp:
        out = Path(tmp)
        ex.persist(out / "fit.json", fit, True)
        acquisition_study.run("lake", "build", "examples.InspectionCertificate")
        study.certify(out)
        if args.action == "run":
            deploy(out, fit["model"], args.family or "Data/Nat/PrimeFin")


if __name__ == "__main__":
    main()
