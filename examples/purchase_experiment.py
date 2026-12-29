"""Grouped development, immutable model selection and paid deployment in Lean."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess

if __package__:
    from . import acquisition_blocks as blocks, purchase_benchmark as p, transfer_streams
else:
    import acquisition_blocks as blocks
    import purchase_benchmark as p
    import transfer_streams

b, policy = p.b, p.policy


def digest(obj):
    return sha256(b.dump(obj).encode()).hexdigest()


def cases():
    anchors = list(blocks.anchors())
    fresh = list(blocks.entries())
    b.require(anchors and fresh, "No fresh offers or anchors")
    groups = {g for g, _, _ in anchors}
    order = sorted({g for g, _, _ in fresh} - groups,
                   key=lambda g: sha256(("acquisition-v1/" + g).encode()).digest())
    split = {g: ("test", "test", "val", "train", "train", "train")[i % 6]
             for i, g in enumerate(order)}
    seen = {}
    reserved = {w.family for w in transfer_streams.WINDOWS.values()}
    result = []
    for prior, entries in ((True, anchors), (False, fresh)):
        for group, family, plan in entries:
            part = split.get(group, "train")
            b.require(family not in reserved and family not in seen,
                      f"Duplicate or shared stream {family}")
            seen[family] = part
            result.append(dict(group=group, family=family, plan=plan, prior=prior, split=part))
    b.require(set(seen.values()) == {"train", "val", "test"}, "Incomplete partition")
    return result


def phase_cases(phase):
    return [x for x in cases() if ("anchors" if x["prior"] else
            "test" if x["split"] == "test" else "dev") == phase]


def manifest():
    return [dict(family=x["family"], group=x["group"], split=x["split"], prior=x["prior"],
                 lines=[g["line"] for g in x["plan"]["goals"]], plan=digest(x["plan"]))
            for x in cases()]


def describe():
    data = manifest()
    for part in ("train", "val", "test"):
        subset = [x for x in data if x["split"] == part]
        freq = Counter(x["group"] for x in subset)
        print(part, len(subset), "blocks,", len(freq), "groups,",
              sum(len(x["lines"])-1 for x in subset), "requests")
        print(" ".join(f"{k}={v}" for k, v in sorted(freq.items())))


def build():
    modules = ["examples.AcquisitionPreflight", "examples.PurchaseBenchmark"]
    modules.extend(x["plan"]["source"] for x in cases())
    subprocess.run(["lake", "build", *modules], cwd=b.ROOT, check=True)


def persist(path, value, create):
    text = b.dump(value)
    if create:
        with path.open("x") as target:
            target.write(text)
    else:
        b.require(path.read_text() == text, f"Recomputed content differs at {path}")


def environment(code):
    packages = json.loads((b.ROOT / "lake-manifest.json").read_bytes())["packages"]
    return dict(toolchain=(b.ROOT / "lean-toolchain").read_text().strip(),
                mathlib=next(pk["rev"] for pk in packages if pk["name"] == "mathlib"),
                sha256={f: b.sha(b.ROOT / "examples" / f) for f in code})


def development(out):
    return [row for phase in ("anchors", "dev")
            for row in p.load(out / phase, phase_cases(phase))]


def lock(out, create=False):
    """Pin the split, fitting inputs, code, price and trees without reading test outcomes."""
    if create:
        b.require(not (out / "test").exists(), "Refusing to select after testing")
    rows = development(out)
    fit = policy.fit(rows, p.FIXED, p.LIVE, p.MENUS)
    models = [fit[name]["model"] for name in p.LIVE]
    persist(out / "manifest.json", manifest(), create)
    persist(out / "fit.json", fit, create)
    persist(out / "policy.json", models, create)
    code = ("ProofBenchCore.lean", "SourceReuseCore.lean", "StopTree.lean", "PurchasePolicy.lean",
            "PurchaseCore.lean", "PurchaseBenchmark.lean", "source_reuse.py", "residual_sources.py", "residual_blocks.py",
            "acquisition_blocks.py", "reuse_transfer.py", "transfer_streams.py", "stop_policy.py",
            "stop_benchmark.py", "residual_benchmark.py",
            "purchase_policy.py", "purchase_benchmark.py", "purchase_experiment.py")
    meta = dict(environment(code), prize=policy.PRICE, dev={r["family"]: r["digest"] for r in rows},
                manifest=b.sha(out / "manifest.json"), fit=b.sha(out / "fit.json"),
                policy=b.sha(out / "policy.json"))
    persist(out / "lock.json", meta, create)
    print("Frozen policy", meta["policy"], flush=True)
    return rows, fit, models


def measure(out, phase, jobs):
    b.require(jobs > 0, "Need at least one worker")
    models = lock(out)[2] if phase == "test" else ()
    p.measure(out / phase, phase_cases(phase), models, jobs)


def verify(out, create=False):
    if __package__:
        from . import purchase_report as report
    else:
        import purchase_report as report
    rows, fit, models = lock(out)
    rows += p.load(out / "test", phase_cases("test"), models)
    result = report.study(rows, fit)
    result["measurements"] = {r["family"]: r["digest"] for r in rows}
    persist(out / "results.json", result, create)
    report.brief(result)
    return rows, models


def signatures(rows, controls=False):
    for r in rows:
        for name, arm in r["arms"].items():
            if controls and name not in p.FIXED:
                continue
            yield (r["family"], r["first"], r["gate"], name, arm["primary"], arm["retry"],
                   arm["accepted"], arm["used"], arm["purchase"], arm["action"], arm["decision"],
                   arm["leaf"])


def compare(first, repeat):
    a, m = verify(first)
    c, n = verify(repeat)
    b.require(list(signatures(a, True)) == list(signatures(c, True)), "Control receipt drift")
    b.require(m == n, "Different fitted policies")
    b.require(list(signatures(a)) == list(signatures(c)), "Live decision drift")
    print("Identical fits, decisions, proof identities, purchases and dependencies")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "split", "anchors", "dev", "lock", "test",
                                           "report", "verify", "compare", "run"))
    parser.add_argument("out", nargs="?", type=Path)
    parser.add_argument("repeat", nargs="?", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.action == "build":
        build()
    elif args.action == "split":
        describe()
    elif not args.out or args.action == "compare" and not args.repeat:
        parser.error("Specify the required data directories")
    elif args.action == "lock":
        lock(args.out, create=True)
    elif args.action in ("anchors", "dev", "test"):
        measure(args.out, args.action, args.jobs)
    elif args.action == "compare":
        compare(args.out, args.repeat)
    else:
        if args.action == "run":
            for phase in ("anchors", "dev"):
                measure(args.out, phase, args.jobs)
            lock(args.out, create=True)
            measure(args.out, "test", args.jobs)
        verify(args.out, create=args.action != "verify")


if __name__ == "__main__":
    main()
