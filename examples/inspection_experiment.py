"""Can the prover afford to check whether a lemma looks applicable?

Start from one measured purchase and activation development sample.

    python3 -B examples/inspection_experiment.py build
    python3 -B examples/inspection_experiment.py observe REPLAY
    python3 -B examples/inspection_experiment.py lock REPLAY
    python3 -B examples/inspection_experiment.py controls REPLAY
    python3 -B examples/inspection_experiment.py test REPLAY
    python3 -B examples/inspection_experiment.py earlier REPLAY
    python3 -B examples/inspection_experiment.py report REPLAY
    python3 -B examples/inspection_experiment.py compare REPLAY SECOND_REPLAY

Observe and earlier run just the inspector on old files. The second-ranked
files have their own live measurement. No earlier test data enter the fit.
"""
import argparse
import json
from pathlib import Path
from statistics import median
import subprocess

if __package__:
    from . import inspection_policy as ip, inspection_blocks as fresh, acquisition_review as review
    from . import value_experiment as value, purchase_report as report, inspection_value as iv
else:
    import acquisition_review as review
    import inspection_policy as ip
    import inspection_blocks as fresh
    import value_experiment as value
    import inspection_value as iv
    import purchase_report as report

b, p, ex = ip.b, ip.p, ip.ex


def development():
    return [c for phase in ("anchors", "dev") for c in ex.phase_cases(phase)]


def manifest():
    fresh.check()
    names = {c["family"] for c in development()}
    names.update(c["family"] for panel in value.PANELS for c in value.cases(panel))
    cases = fresh.cases()
    b.require(cases and len({c["group"] for c in cases}) > 1, "Need multiple evaluation groups")
    for c in cases:
        b.require(c["family"] not in names and c["split"] == "test" and not c["prior"],
                  "Repeated file in inspection study")
        names.add(c["family"])
    return [dict(family=c["family"], group=c["group"], plan=ex.digest(c["plan"])) for c in cases]


def read_samples(folder, cases):
    b.require(set(folder.iterdir()) == {folder / c["family"].replace("/", ".") for c in cases},
              "Unexpected or missing observation file")
    return [ip.runner.read_block(folder / c["family"].replace("/", "."), c, None) for c in cases]


def combine(directory, cases, controls, answers):
    files = []
    for c, r, a in zip(cases, controls, answers, strict=True):
        b.require(c["family"] == r["family"] == a["family"], "Mismatched observation")
        path = directory(c) / c["family"].replace("/", ".")
        files.append(ip.ledger(c, path, r["arms"], a["arms"]))
    return files


def certify(out):
    subprocess.run(["lake", "env", "lean", "-j1", "--run", "examples/InspectionCertificate.lean",
                    str((out / "fit.json").resolve())], check=True, cwd=b.ROOT)


def lock(root, create=False):
    out = root / "inspection"
    if create:
        b.require(not any((out / k).exists() for k in ("controls", "test", "earlier")),
                  "Cannot train after running a test stage")
    triggers = value.act.lock(root)
    cases = development()
    samples = read_samples(out / "observe", cases)
    controls = ex.development(root)
    files = combine(lambda c: root / ("anchors" if c["prior"] else "dev"), cases, controls, samples)
    fit = ip.fit(files, triggers)
    offers = iv.offers(cases, controls, samples)
    earlier_offers = {k: [x for c, x in zip(cases, offers, strict=True) if c["split"] == k]
                      for k in ("train", "val")}
    fit["commit"] = iv.choose(earlier_offers["train"])
    fit["commit_scores"] = {k: iv.study(xs, fit["commit"]) for k, xs in earlier_offers.items()}
    parts = dict(manifest=manifest(), fit=fit, policy=fit["model"])
    for k, obj in parts.items():
        ex.persist(out / (k + ".json"), obj, create)
    code = ("inspection_policy.py", "inspection_experiment.py", "inspection_blocks.py",
            "InspectionCore.lean", "InspectionBenchmark.lean", "InspectionCertificate.lean",
            "value_blocks.py", "prospective_blocks.py", "acquisition_review.py", "purchase_report.py",
            "inspection_value.py", "InspectionPair.lean")
    stamp = dict(ex.environment(code), triggers=b.sha(root / "activation/lock.json"),
                 observations={a["family"]: a["digest"] for a in samples},
                 bridges={k: b.sha(b.ROOT / "Rati/Bridge" / (k + ".lean")) for k in
                          ("ActivationInspection", "ActivationPrice", "InspectionValue", "InspectionChannel")},
                 files={k: b.sha(out / (k + ".json")) for k in parts})
    ex.persist(out / "lock.json", stamp, create)
    print("Frozen inspection", stamp["files"]["policy"], flush=True)
    if create:
        certify(out)
    return fit["model"]


def measure(root, stage, jobs):
    out = root / "inspection"
    b.require(jobs > 0, "Need at least one worker")
    if stage == "observe":
        ip.runner.measure(out / "observe", development(), None, jobs)
        return
    model = lock(root)
    if stage == "controls":
        p.measure(out / "controls", fresh.cases(), (), jobs)
    elif stage == "test":
        ip.runner.measure(out / "test", fresh.cases(), model, jobs)
    elif stage == "earlier":
        for panel in value.PANELS:
            ip.runner.measure(out / "earlier" / panel, value.cases(panel), None, jobs)
    else:
        raise ValueError("Bad phase")


def detail(files, model, panel):
    """Per-request simulation. These costs use the medians of individual
    inspections and commands. The deployment summary uses the entire bill."""
    rows = []
    for f in files:
        paid = False
        balance = 0
        for q in f.queries:
            ask, action = ip.instruction(model, "inspect", q.label, q.yes)
            setup = f.setup if action and not paid else 0
            paid |= bool(action)
            fee = q.inspection if ask else 0
            gross = 1000*ip.PRIZE*q.proofs-q.work if action else 0
            balance += gross - setup - fee
            rows.append(dict(panel=panel, family=f.family, line=q.line, signal=q.label,
                             hit=int(q.hit), recursive=int(q.recursive), answer=int(q.yes),
                             extra_if_used=q.proofs, cites_if_used=int(q.used),
                             work_if_used=q.work, fee_if_checked=q.inspection,
                             check=int(ask), activate=int(bool(action)), setup_if_paid=f.setup, setup=setup,
                             inspection=fee, net=gross-setup-fee, balance=balance))
    b.require(sum(row["net"] for row in rows) == ip.simulate(files, model)["inspect"]["net"],
              "The per-request ledger does not balance")
    return rows


def stable(root):
    data = json.loads((root / "inspection/results.json").read_bytes())
    yield json.loads((root / "inspection/fit.json").read_bytes())["commit"]
    for x in [data] + list(data["earlier"].values()):
        for q in x["signal"]["queries"]:
            yield tuple(q[k] for k in ("family", "line", "hit", "recursive", "label", "used", "extra"))
    for a in read_samples(root / "inspection/observe", development()):
        for answer, _ in a["arms"]:
            yield a["family"], answer["hit"], answer["recursive"]


def earlier(root, model, records, commit, scores):
    """Explain on earlier files, pricing the same query on the measured bills."""
    summary = {}
    trees = json.loads((root / "policy.json").read_bytes())
    for panel, directory in zip(value.PANELS, (".", "prospective", "value"), strict=True):
        cases = value.cases(panel)
        base = root / directory / "test"
        answers = read_samples(root / "inspection/earlier" / panel, cases)
        raw = p.load(base, cases, trees)
        files = combine(lambda c: base, cases, raw, answers)
        scores[panel] = iv.study(iv.offers(cases, raw, answers), commit)
        if panel == "reserve":
            pair = iv.motivating(cases, raw, answers)
        records.extend(detail(files, model, panel))
        summary[panel] = dict(scores=ip.simulate(files, model), signal=evidence(files),
                              observations={a["family"]: a["digest"] for a in answers})
    return summary, pair


def evidence(files):
    """How often would a structural veto discard an additional proof?"""
    facts = []
    for f in files:
        for q in f.queries:
            facts.append(dict(family=f.family, line=q.line, label=q.label, yes=q.yes, hit=q.hit,
                              recursive=q.recursive, used=q.used, extra=q.proofs, work=q.work,
                              inspection=q.inspection))
    return dict(queries=facts, hits=sum(t["hit"] for t in facts), yes=sum(t["yes"] for t in facts),
                additional=sum(t["extra"] > 0 for t in facts),
                lost=sum(t["extra"] < 0 for t in facts),
                rejected=sum(t["extra"] > 0 and not t["yes"] for t in facts),
                rejected_uses=sum(t["used"] and not t["yes"] for t in facts),
                total=sum(t["inspection"] for t in facts))


def verify(root, create=False):
    out = root / "inspection"
    model = lock(root)
    certify(out)
    cases = fresh.cases()
    fixed = p.load(out / "controls", cases)
    live = ip.runner.load(out / "test", cases, model, fixed)
    paired = report.paired_controls(live, fixed, ip.ARMS)
    summary = report.summary(paired, p.FIXED, ip.ARMS)
    for name in ip.ARMS:
        arms = [r["arms"][name] for r in live]
        summary["arms"][name].update(calls=sum(len(a["calls"]) for a in arms),
                                     inspection=sum(a["inspection"] for a in arms))
    # Independent command medians for post hoc comparisons. Match each
    # position to the rule arm's mandatory observation and actual fee.
    samples = []
    for c, row in zip(cases, live, strict=True):
        path = out / "test" / c["family"].replace("/", ".") / "trials.jsonl"
        log = [json.loads(s) for s in path.read_text().splitlines()][:-1]
        queries = [(a, median(r["inspection"] for r in log
                                 if r["arm"] == ip.ARMS.index("rule") and r["index"] == i))
                   for i, a in enumerate(row["arms"]["rule"]["answers"], 1)]
        samples.append(dict(family=c["family"], arms=queries))
    files = combine(lambda c: out / "controls", cases, fixed, samples)
    simulation = ip.simulate(files, model)
    for name, s in simulation.items():
        x = summary["arms"][name]
        b.require((s["paid"], s["checks"], s["cited"],
                   s["bill"]["extra"]) == (x["paid"], x["calls"], x["used"],
                                           x["gain_vs_direct"]["extra"]),
                  "Simulation differs from measured action")
    records = detail(files, model, "second")
    windows = review.live_windows(paired, ("shared", "repeated"), "trigger")
    windows.update(review.live_windows(paired, ip.ARMS[2:], "inspection"))
    fit = json.loads((out / "fit.json").read_bytes())
    commit, scores = fit["commit"], fit["commit_scores"]
    scores["second"] = iv.study(iv.offers(cases, fixed, samples), commit)
    prior, pair = earlier(root, model, records, commit, scores)
    iv.certify(out, scores, pair, create)
    result = dict(summary=summary, simulation=simulation, signal=evidence(files), windows=windows,
                  vs={k: report.paired(paired, "inspect", k) for k in ip.ARMS if k != "inspect"},
                  earlier=prior, commitments=scores, pair=pair,
                  controls={r["family"]: r["digest"] for r in fixed},
                  live={r["family"]: r["digest"] for r in live})
    text = review.csv_text(records)
    path = out / "decisions.csv"
    if create:
        with path.open("x") as target:
            target.write(text)
    else:
        b.require(path.read_text() == text, "Altered pricing simulation")
    ex.persist(out / "results.json", result, create)
    for name, row in summary["arms"].items():
        print(name, row["solved"], "proved with", row.get("calls", 0), "inspections",
              row["gain_vs_direct"]["net"], "raw over Direct")
    return model, paired


def signatures(rows):
    for row in rows:
        for key, a in row["arms"].items():
            yield (row["family"], key, a["accepted"], a["used"], a["purchase"], a["primary"],
                   a.get("retry"), a.get("calls"), a.get("labels"), a.get("answers"),
                   a.get("active"))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    stages = ("observe", "controls", "test", "earlier")
    parser.add_argument("action", choices=("build", "lock", *stages, "report", "verify", "compare"))
    parser.add_argument("root", nargs="?", type=Path)
    parser.add_argument("repeat", nargs="?", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if ((args.action == "build") == bool(args.root)
            or (args.action == "compare") != bool(args.repeat)):
        parser.error("Provide a replay except for build, and a second replay only for compare")
    if args.action == "build":
        subprocess.run(["lake", "build", "examples.InspectionBenchmark", "examples.InspectionCertificate",
                        "examples.InspectionExamples", "examples.InspectionPair"], check=True, cwd=b.ROOT)
    elif args.action in stages:
        measure(args.root, args.action, args.jobs)
    elif args.action == "lock":
        lock(args.root, True)
    else:
        model, rows = verify(args.root, args.action == "report")
        if args.repeat:
            second, other = verify(args.repeat)
            b.require(model == second and list(signatures(rows)) == list(signatures(other))
                      and list(stable(args.root)) == list(stable(args.repeat)),
                      "Fitted choices or deployment outcomes differ on repetition")
            print("Inspection fits, observations, choices and proof identities agree")


if __name__ == "__main__":
    main()
