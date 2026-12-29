"""Third distinct file per directory in the archived first-offer inventory.

    python3 -B examples/alternative_blocks.py discover --cache available.txt
    python3 -B examples/alternative_blocks.py check
    python3 -B examples/alternative_blocks.py cases
    python3 -B examples/alternative_blocks.py audit
    LEAN_NUM_THREADS=1 lake env python3 -B examples/alternative_blocks.py preflight NEW_DIRECTORY --jobs 1

Retain every third-ranked nomination in its own hash order. All earlier
nominations count toward rank, including technical exclusions. These are
fresh files in previously sampled directories. Never replace an exclusion.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

if __package__:
    from . import inspection_blocks as inspection
else:
    import inspection_blocks as inspection

first, value, ex = inspection.first, inspection.value, inspection.ex
MATHLIB, overlap = inspection.MATHLIB, inspection.overlap
order, bucket = inspection.order, inspection.bucket
plan, reason = inspection.plan, inspection.reason
POOL_DIGEST = "fb66a5828fd66d66b2944ee0743aed59e2f9f40430bd59e2b6375059906b4996"
SCREEN_DIGEST = "0339f92fcb68c25ea32953b8c15011e6f977220e0c400669919bc8d737fad1d7"
ELIGIBILITY_DIGEST = "d4b5e9eaadf9a99f20fe6bc412e63f379055e57831d59c6d1df1b22f0fda751f"


def pin(data):
    return sha256((json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()).hexdigest()


def ranks(pool):
    """Split the sorted inventory, skipping fourth and later occurrences."""
    seen = Counter()
    rows = ([], [], [])
    for record in sorted(pool, key=lambda row: order(row[0])):
        key = bucket(record[0])
        if seen[key] < 3:
            rows[seen[key]].append(record)
        seen[key] += 1
    return rows


def inventory(path):
    cached = first.available(path)
    omit = cached | first.excluded()
    pool, counts = [], Counter()
    for p in MATHLIB.rglob("*.lean"):
        f = p.relative_to(MATHLIB).with_suffix("").as_posix()
        if f in omit or f.split("/")[0] in ("Tactic", "Control", "Lean"):
            continue
        if any(d not in cached for d, _, _ in overlap.imports(f)[1]):
            continue
        data = p.read_bytes()
        ns = first.select(data.decode().splitlines())
        if len(ns) < 2:
            counts["empty_future" if ns else "no_offer"] += 1
            continue
        pool.append((f, ns, sha256(data).hexdigest()))
    return counts, sorted(pool, key=lambda row: order(row[0]))


def discover(path=None):
    counts, pool = inventory(path)
    if len(pool) != 385 or pin(pool) != POOL_DIGEST:
        raise ValueError("Archived inventory changed")
    a, b, c = ranks(pool)
    prior = [(f, ns, d) for f, ns, d, _ in (*first.SCREEN, *value.SCREEN)]
    if (len(a), len(b)) != (156, 70) or a != prior or b != inspection.proposals():
        raise ValueError("Original nominations changed")
    counts.update(candidates=len(pool), buckets=len(a), second=len(b), third=len(c))
    return counts, c


def proposals():
    return [(f, ns, d) for f, ns, d, _ in SCREEN]


def check_selection():
    """Validate frozen sources without requiring the original cache."""
    if pin(proposals()) != SCREEN_DIGEST:
        raise ValueError("Changed alternative selection")
    for panel in (first, value, inspection):
        panel.check()
    omit = first.excluded() | {r[0] for r in (*first.SCREEN, *value.SCREEN, *inspection.SCREEN)}
    previous = {bucket(f): f for f, *_ in inspection.SCREEN}
    for f, ns, d in proposals():
        earlier = previous.pop(bucket(f), None)
        if f in omit or earlier is None or order(f) <= order(earlier):
            raise ValueError(f"Invalid rank, duplicate bucket or repeated file: {f}")
        data = (MATHLIB / (f + ".lean")).read_bytes()
        if sha256(data).hexdigest() != d or first.select(data.decode().splitlines()) != ns:
            raise ValueError(f"Selection changed in {f}")


def check_eligibility():
    for f, _, _, issue in SCREEN:
        if issue not in (None, "helper type", "target type", "helper relation", "predicate",
                         "source replay", "cursor", "premise", "syntax", "statement text",
                         "helper proof", "helper declaration"):
            raise ValueError(f"Unresolved eligibility for {f}: {issue}")
    if pin(SCREEN) != ELIGIBILITY_DIGEST:
        raise ValueError("Changed alternative eligibility")


def check():
    check_selection()
    check_eligibility()


def entries():
    check_eligibility()
    for f, ns, d, issue in SCREEN:
        if issue is None:
            yield f.split("/")[0], f, plan(f, ns, d)


def cases():
    return [dict(group=g, family=f, plan=p, prior=False, split="test") for g, f, p in entries()]


def screen_rows():
    """Header-only plans cover every nomination, including failed preflights."""
    return [dict(family=f, group=f.split("/")[0], prior=False, split="test",
                 plan=dict(goals=inspection.headers(f, ns))) for f, ns, _ in proposals()]


def audit(rows=None):
    """Extend the second-rank audit with both directions of exposure to that rank."""
    rows = cases() if rows is None else rows
    report = inspection.audit(rows)
    report["imports"] = {k.replace("inspection", "alternative"): v
                         for k, v in report["imports"].items()}

    def statements(records):
        return {(r["family"], g["line"]): g["header"] for r in records for g in r["plan"]["goals"]}

    here = statements(rows)
    files = {r["family"] for r in rows}
    for key, earlier in (("inspection_screen", inspection.screen_rows()),
                         ("inspection", inspection.cases())):
        names = {r["family"] for r in earlier}
        if files & names:
            raise ValueError("Shared inspection file")
        report["statements"][key] = overlap.compare(statements(earlier), here)
        report["features"][key] = overlap.feature_overlap(earlier, rows)
        report["imports"][key + "_to_alternative"] = overlap.exposure(names, files)
        report["imports"]["alternative_to_" + key] = overlap.exposure(files, names)

    owners = {bucket(f): (f, issue is None) for f, _, _, issue in inspection.SCREEN}
    for info in report["buckets"].values():
        info["second"], info["second_eligible"] = owners[info["bucket"]]
    return report


def scan(out, jobs=1):
    """Run the first-offer source checks, preserving every input and receipt."""
    if jobs != 1:
        raise ValueError("Preflight uses one worker")
    check_selection()
    out.mkdir(parents=True, exist_ok=False)
    source = Path(__file__).with_name("AcquisitionPreflight.lean").read_text()
    runner = out / "ProspectivePreflight.lean"
    if source.count("p.goals.size ≥ 6") != 1:
        raise ValueError("Review the original preflight entry point")
    runner.write_text(source.replace("p.goals.size ≥ 6", "p.goals.size ≥ 2")
                      .replace("at least five targets", "at least one target"))
    for f, ns, d in proposals():
        cfg = plan(f, ns, d)
        path = out / (f.replace("/", ".") + ".json")
        path.write_text(json.dumps(cfg, ensure_ascii=False, indent=2) + "\n")
        cmd = ["lean", "-j1", "--run", runner, MATHLIB / (f + ".lean"), path]
        result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                env=dict(os.environ, LEAN_NUM_THREADS="1"))
        log = result.stdout
        path.with_suffix(".log").write_text(log)
        ok = f"ELIGIBLE {cfg['source']} {len(ns)-1}" in log.splitlines()
        failed = "uncaught exception: " in log
        if "PANIC" in log or ok == failed or failed != bool(result.returncode):
            raise RuntimeError(f"Invalid preflight for {f}: {log[-200:]}")
        yield f, log if failed else None


def preflight(out, jobs=1):
    check_eligibility()
    for (f, log), (_, _, _, issue) in zip(scan(out, jobs), SCREEN, strict=True):
        actual = reason(log) if log else None
        if issue != actual:
            raise ValueError(f"Changed eligibility in {f}: {actual}")
        print(f, actual or "eligible", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check", "discover", "preflight", "cases", "manifest", "audit"))
    parser.add_argument("out", nargs="?", type=Path)
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--jobs", type=int, choices=(1,), default=1)
    args = parser.parse_args()
    if (args.action == "preflight") != bool(args.out) or args.cache and args.action != "discover":
        parser.error("Use an output directory for preflight and optional --cache for discover")
    if args.action == "discover":
        counts, queue = discover(args.cache)
        if queue != proposals():
            raise ValueError("Discovery changed")
        print(dict(counts))
    elif args.action == "preflight":
        preflight(args.out, args.jobs)
    elif args.action == "audit":
        check()
        print(ex.b.dump(dict(screen=audit(screen_rows()), eligible=audit())), end="")
    elif args.action in ("cases", "manifest"):
        for row in cases():
            print(json.dumps(row, ensure_ascii=False))
    else:
        check()
        print(len(SCREEN), "screened", len(cases()), "eligible")


# Family, source lines (offer first), SHA-256, preflight exclusion or None.
SCREEN = (
    ("Topology/Algebra/Module/Spaces/CompactConvergenceCLM", (186, 192),
     "9b9385ae1e05cce0585a974d8cd7d7038e2d1eee0230ed50597996962dd1c38b", "helper type"),
    ("Data/List/TakeWhile", (90, 96),
     "fe4e93ca0490864ae542b222e6b137396447cc4362eb75348d1b2b671131fa3a", None),
    ("Algebra/Group/Nat/TypeTags", (26, 28),
     "a6d3150779eaa895a5401594b7d76c750627c4dc1b404cf763dd8ac2118cd6f5", None),
    ("Topology/MetricSpace/Congruence", (94, 102, 105, 108, 112, 116, 120),
     "c0d27d7e8e71f6fc35859d0c74f44570bb982a73b0e3bbefa9aafd9287e131f1", None),
    ("Algebra/Order/UpperLower", (125, 129),
     "8f6d63ae4d61fe44d3db173cfc129b6500561c7efec2d5e6ba51fe42e7f73091", None),
    ("GroupTheory/NoncommCoprod", (96, 100, 104, 110, 115),
     "c17e3d4915b7f412705188c2ed94c86532bbd516d198600adcfc61ec60da3871", "premise"),
    ("Data/Nat/PSub", (37, 40),
     "9ff4d318f995e9fd82b4e767278ee11ee3561ff063ada45a6f43d0fa0ea06a30", None),
    ("Analysis/SpecialFunctions/OrdinaryHypergeometric", (116, 120),
     "1aeee4400b9b26410f1edda5b7cb3ed94d2ad2a92d432f3c68d6885f77dcb0f4", "target type"),
    ("Combinatorics/SimpleGraph/Cayley", (83, 86),
     "7c6792aa540a3453e0cf51bb0ddabdca384a16ff2a61ca8bb90eaade9e9e61ee", None),
    ("Analysis/Complex/UpperHalfPlane/Basic", (49, 53),
     "1b50718e411343a8d611da35b0a627bcb36677019e5bc2fa47f3e9cad9ed44a2", None),
    ("LinearAlgebra/Matrix/Orthogonal", (51, 57),
     "cce77014628e5fa27099a0290b4c26480ae69edaf1f1b812b27c4c4890269fa0", None),
    ("Analysis/Convex/ContinuousLinearEquiv", (31, 38),
     "59523acda7d13dc48a11434bea9631516fed8697a6a7852f24d313b0ec06120d", "helper type"),
    ("Topology/DerivedSet", (39, 41, 45),
     "cb8715d335a85e8acc14761bf090a47aaa46d449d48a606f886caf519cc8f81b", None),
    ("Order/Irreducible", (156, 160, 164, 168),
     "643a914ee646af7af08906cd4461e38c8b6b78f038711570ca3bc8170f2ff750", None),
    ("NumberTheory/FactorisationProperties", (199, 202, 208),
     "a2daf61c472db9ec209abdfaaa39084c8a682e722b7d4cb9376930aee0fb14ba", None),
    ("Data/BitVec", (63, 68, 73),
     "288316ccbadf915d26569396de8dbe8d9adb348d65df486610228cb4dcfac32f", "helper type"),
    ("Combinatorics/Additive/Energy", (101, 103),
     "a4fcae0330768fb816b81ebf11e4efecf9db100201b074a9a417d18d7f201312", None),
    ("Analysis/InnerProductSpace/LaxMilgram", (74, 79, 83),
     "eba401b4723e7107cb57769a28232f1f1d1eb670eaca647f7cdc66a9c67091cb", "premise"),
    ("Data/Vector/Snoc", (42, 46, 50, 56, 62),
     "341a05fa4ac813ed5209fa2b732ccf6f8344b70f9f8f6e307bf94ccd9edad2d2", None),
    ("Algebra/GradedMonoid", (118, 121, 124),
     "f3f7af4242c9ba38831f74843471282978f918bd4ade28567d57d4f84efdfb82", None),
    ("MeasureTheory/Measure/Haar/MulEquivHaarChar", (47, 62, 70, 82, 89),
     "e826cd5134894dc35f16827a4a5e768f17486b2f158f0be5aa78bd6a04c17a22", "target type"),
    ("Data/Fin/Init", (28, 29, 31),
     "22250ea5cc61df9c0c2a757a35f67e5628ef8263d26de8fe3897f83df1c278e4", None),
    ("GroupTheory/GroupAction/DomAct/ActionHom", (42, 47),
     "b5d41b72b47d34f9ba51a6a705eeab42460c90870799e786684014e880352d62", None),
    ("Analysis/Calculus/FDeriv/Pi", (38, 42),
     "4a3890dc387db8ce2c62e70003bf6cabf811e4ac85177c7211a52e03fcbc215d", None),
    ("LinearAlgebra/AffineSpace/Simplex/Centroid", (61, 65, 70),
     "a275cd0460368a1d6bdd012aec14f08e4f14daa91c27a3f50ca396ecd059799e", None),
    ("RingTheory/Polynomial/Wronskian", (52, 55, 59, 61, 64, 67, 70, 73, 76),
     "73137f92a714d4a3509754d3ca96b827531fa7987113a8ebfc4c63b8e2771bf7", "helper type"),
    ("Algebra/Algebra/Subalgebra/Unitization", (57, 66),
     "35c8da597790f20fc8ab16ea39c6e18e6cedcd809ef8e0929d163499bab22566", "helper type"),
    ("Analysis/CStarAlgebra/Multiplier", (150, 153, 156),
     "645b1707319257dfacc5d35ed8ef155f0c2164d4b7721477935bc9a3a37095fc", "source replay"),
    ("MeasureTheory/Function/LpSeminorm/LpNorm", (32, 34, 38, 42, 44, 46, 57, 61, 65),
     "43f807ebd24dff1ff1fccc4fe485593ae1d26e31d003c78aa29f3f5b25771e9b", None),
    ("Geometry/Convex/Cone/Dual", (57, 58, 59, 60, 62),
     "75a8261c95bfc0aabb418dd617392cc6ebf70a13419ea98edf327037c3c2032e", "helper type"),
    ("Data/Finsupp/NeLocus", (43, 47, 51, 56, 62, 65, 69, 74),
     "5eca9d71f47f30e1b3d0cabde7447af083843130d5a3c506af9c553bdc91b382", None),
    ("Topology/Order/NhdsSet", (36, 37, 38, 40, 43, 45, 48, 51),
     "8f84a568fe5e68827c8ee321f08cc13885cc94a4ad441e98c35c962f2d747260", "helper type"),
    ("Algebra/Polynomial/SumIteratedDerivative", (65, 70, 75, 81, 85, 90, 97, 102, 108),
     "64d8a873238134fbe4b1b99b1671a728644a2b0f53b621aa8060b34bdfde9b75", None),
    ("Analysis/ODE/PicardLindelof", (109, 111),
     "b4127612ed68f8d85e01434e8bb281f41e991be22963c95fa57e6beee5b7db59", None),
    ("MeasureTheory/Integral/IntervalIntegral/TrapezoidalRule", (62, 69, 74, 79),
     "7283d4ce6529c349539efdd764a019255f3779a2d80913f0b46ae46f2d666d45", "premise"),
    ("Algebra/Module/Injective", (82, 84),
     "62d59f3243c1eedcf1ba57dea96d4913df9d8e4f1596918668fc08310dbeb985", "helper type"),
    ("Probability/Kernel/Disintegration/MeasurableStieltjes", (81, 87),
     "8c5a631691d3202d05c8e901561fdc2e98e97f6844ccf69dc6bde9f53c603e41", None),
    ("Data/Int/Order/Lemmas", (26, 30, 34),
     "72f6f6c868be3fa90631a87c9bf86cfb56a8d364a0e1b30d34fe2c1dc0e12999", None),
    ("RingTheory/FreeRing", (107, 111, 115),
     "3700844151e28ef05a9acf68d99d252fb0927521d440a7c4f20241fd533a520c", "syntax"),
    ("Data/Set/MulAntidiagonal", (32, 36, 40),
     "ceaeb07274a6107dcc5a506197a2d9a5493175fff8a00f4b92f707ac806ff9d0", None),
    ("LinearAlgebra/TensorProduct/Submodule", (64, 66, 76),
     "e3eecead57710987d364f9c9ad13fe8e995b426dba96174c9d71a544160c9aaa", "target type"),
    ("Analysis/Real/OfDigits", (87, 98),
     "58f28ae74d5e2d65c1565e90c9fb331ded0d838a23787b97626dac43516c0d0d", None),
    ("Analysis/Normed/Algebra/MatrixExponential", (82, 85, 89, 93),
     "cd2fa04067c23d37171c3f60dc346b8bbd6df68cfc779a22d096108cd272f9dc", "helper type"),
    ("Combinatorics/Enumerative/Catalan/Basic", (59, 61, 64, 70),
     "88581f7baf7560a453f969ad6d7e42dcfc27a8a1e695794a306e14197d223e29", None),
    ("Algebra/Ring/Divisibility/Lemmas", (126, 132),
     "e857d4cd6833b1fa92faeb3d459712ff0f40f00da409bd1cf1a3ffc1a1021046", None),
    ("Basic/PEquiv", (118, 122, 126, 128, 131, 134, 137, 140, 144),
     "54d318742648a26dc05f2139c9dc3eb2085f79449a404dfe653c89cf01e26de6", None),
    ("Data/PNat/Prime", (31, 34, 38),
     "1b0406ca8302ef5a02fe52f665969d1dd00e6cbb86f203491e633575f6c3ee87", None),
    ("Order/Interval/Set/Nat", (25, 28, 31, 34, 37, 40, 43),
     "137f92e6a9636a7abfcfbc5269d10e4f579ca4dc107426a9ae8d966799d3dc64", None),
    ("Data/Sym/NatCard", (31, 40),
     "a71b0c580c755c2b781ffd450d45f80bf9e534318f7b367c4bbc8593a9f3ee8f", None),
)


if __name__ == "__main__":
    main()
