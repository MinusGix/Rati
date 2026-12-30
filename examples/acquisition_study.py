"""Reproduce the acquisition study from the repository root.

    python3 -B examples/acquisition_study.py demo --family Data/Nat/PrimeFin
    python3 -B examples/acquisition_study.py build
    python3 -B examples/acquisition_study.py run NEW_DIRECTORY
    python3 -B examples/acquisition_study.py verify DIRECTORY

'run' measures the frozen workloads twice and can take hours. 'verify'
rebuilds the reports and checks certificates from existing receipts.
The underlying drivers also expose the individual phases.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
MODELS = ("purchase", "activation", "option")
ALL = (*MODELS, "prospective", "invariant", "value")


def run(*args):
    print("+", *map(str, args), flush=True)
    subprocess.run(args, cwd=ROOT, check=True, env=dict(os.environ, LEAN_NUM_THREADS="1"))


def script(name, *args):
    run(sys.executable, "-B", f"examples/{name}.py", *args)


def demo(family):
    """Replay one real offer using the archived policy and seven metered arms."""
    if __package__:
        from . import prospective_blocks, purchase_experiment as ex, purchase_report
    else:
        import prospective_blocks
        import purchase_experiment as ex
        import purchase_report
    items = [c for c in ex.cases() + prospective_blocks.cases() if c["family"] == family]
    if len(items) != 1:
        raise ValueError("Use a single file from the pinned purchase panels, e.g. Data/Nat/PrimeFin")
    case, = items
    models = json.loads((ROOT / "examples/purchase_policy.json").read_bytes())
    run("lake", "build", "examples.PurchaseBenchmark", case["plan"]["source"])
    print("Offer", family, case["split"], case["plan"]["goals"][0]["header"], flush=True)
    with TemporaryDirectory() as temp:
        out = Path(temp)
        ex.p.measure(out, items, models, 1)
        rows = ex.p.load(out, items, models)
    names = ex.p.FIXED + ex.p.LIVE
    best = purchase_report.best_fixed(rows, ex.p.FIXED)
    print("Best fixed at", ex.policy.PRICE, "configured heartbeats per proof is", best)
    print("Policy     Action  Proved     Work    Net vs best   Helper cited on source lines")
    for name in names:
        a = rows[0]["arms"][name]
        action = ex.p.FIXED[a["action"]]
        delta = purchase_report.score(rows, name)-purchase_report.score(rows, best)
        lines = [rows[0]["lines"][j-1] for j in a["used"]]
        print(f"{name:10} {action:7} {len(a['accepted']):>2}/{len(rows[0]['lines']):<2}"
              f" {a['work']/1000:10.3f} {delta/1000:+11.3f}    {lines}")


def build():
    for name in ("option_experiment", "prospective_experiment", "value_experiment", "bound_purchase"):
        script(name, "build")
    script("inspection_experiment", "build")
    script("alternative_experiment", "build")
    run("lake", "build", "examples.InvariantBenchmark", "examples.BoundMechanism",
        "examples.PurchasePresentation", "examples.AcquisitionGuide",
        "examples.ThresholdCertificate", "examples.HorizonCertificate", "examples.OracleCertificate",
        "examples.EntourageBenchmark", "examples.OnlineCertificate", "examples.RobustCertificate",
        "examples.PureCertificate", "examples.LotteryDraw", "examples.QuoteCertificate",
        "examples.LogicalLearningAudit")


def measure(root):
    root.mkdir(parents=True, exist_ok=False)
    trials = [root / "replay1", root / "replay2"]
    for folder in trials:
        for phase in ("anchors", "dev"):
            script("purchase_experiment", phase, folder)
        for method in ALL:
            script(method + "_experiment", "lock", folder)
        for phase in ("observe", "lock"):
            script("inspection_experiment", phase, folder)
        for phase in ("develop", "lock"):
            script("alternative_experiment", phase, folder)
    for i, folder in enumerate(trials, 1):
        for method in MODELS:
            script(method + "_experiment", "test", folder)
            script(method + "_experiment", "report", folder)
        for phase in ("test", "activation", "option", "report"):
            script("prospective_experiment", phase, folder)
        for phase in ("screen", "first", "report"):
            script("invariant_experiment", phase, folder)
        for phase in ("block", "activation", "reserve", "screen", "first", "report"):
            script("value_experiment", phase, folder)
        for phase in ("controls", "test", "earlier", "report"):
            script("inspection_experiment", phase, folder)
        script("alternative_experiment", "earlier", folder)
        script("robust_experiment", "lock", folder)
        script("bound_purchase", "run", root / f"bound{i}")
    # Fit both robust policies before either third-panel measurement.
    for folder in trials:
        for phase in ("controls", "test", "report"):
            script("alternative_experiment", phase, folder)
        script("robust_experiment", "report", folder)
        script("robust_pure", "write", folder)
        script("alternative_conflicts", "write", folder)
    for folder in trials:
        script("lottery_experiment", "lock", folder)
    for folder in trials:
        script("lottery_experiment", "measure", folder)
        script("lottery_experiment", "report", folder)
    run("lake", "env", sys.executable, "-B", "examples/purchase_presentation.py", "run",
        trials[0] / "policy.json", root / "presentation")
    script("bound_mechanism", "run", root / "mechanism1", root / "mechanism2")
    script("acquisition_guide", "run", root / "guide", "--study", root)
    script("acquisition_review", "write", root)
    script("acquisition_feedback", "write", root)
    script("acquisition_horizon", "write", root)
    script("acquisition_online", "write", root)
    script("entourage", "run", root / "entourage", "--study", root)
    script("acquisition_influence", "write", root)
    script("inspection_oracle", "write", root)
    script("quote_study", "write", root)


def verify(root):
    script("acquisition_selection", "check")
    script("prospective_blocks", "check")
    script("value_blocks", "check")
    script("inspection_blocks", "check")
    script("alternative_blocks", "check")
    first, second = root / "replay1", root / "replay2"
    # The history comparison rechecks the primary and trigger studies as well.
    for method in ("option", "prospective", "invariant", "value", "inspection", "alternative"):
        script(method + "_experiment", "compare", first, second)
    for folder in (first, second):
        script("robust_experiment", "verify", folder)
        script("robust_pure", "verify", folder)
        script("alternative_conflicts", "verify", folder)
        script("alternative_replay", folder / "alternative/requests.csv", "--match", folder)
    script("lottery_experiment", "compare", first, second)
    script("purchase_presentation", "verify", first / "policy.json", root / "presentation")
    script("bound_purchase", "compare", root / "bound1", root / "bound2")
    script("bound_mechanism", "verify", root / "mechanism1", root / "mechanism2")
    script("acquisition_guide", "verify", root / "guide", "--study", root)
    script("acquisition_review", "verify", root)
    script("acquisition_feedback", "verify", root)
    script("acquisition_horizon", "verify", root)
    script("acquisition_online", "verify", root)
    script("entourage", "verify", root / "entourage", "--study", root)
    script("acquisition_influence", "verify", root)
    script("inspection_oracle", "verify", root)
    script("quote_study", "verify", root)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=("build", "run", "verify", "demo"))
    parser.add_argument("directory", type=Path, nargs="?")
    parser.add_argument("--family", help="Mathlib file for a single-file demo")
    opts = parser.parse_args()
    if opts.action == "demo":
        if opts.directory:
            parser.error("Use --family to select a demo file")
        demo(opts.family or "Data/Nat/PrimeFin")
        return
    if opts.family:
        parser.error("A file can only be selected in demo mode")
    if (opts.action == "build") == bool(opts.directory):
        parser.error("Supply a directory only for run or verify")
    if opts.action == "build":
        build()
        return
    root = opts.directory.resolve()
    if opts.action == "run":
        measure(root)
    verify(root)


if __name__ == "__main__":
    main()
