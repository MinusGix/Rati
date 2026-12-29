"""Freeze the second file per directory bucket for a paid inspection experiment.

    python3 -B examples/inspection_blocks.py discover --cache available.txt
    python3 -B examples/inspection_blocks.py check
    python3 -B examples/inspection_blocks.py audit
    LEAN_NUM_THREADS=1 lake env python3 -B examples/inspection_blocks.py preflight NEW_DIRECTORY

Reuse the first-offer hash order and eligibility rules. Count every previous
nomination, including technical exclusions, when assigning rank inside a
bucket. Keep the first 96 rank-two files or all if fewer. There are no
replacements. These are new files in *previously sampled* buckets. Group
by top-level Mathlib directory, as in prospective_blocks and value_blocks.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

if __package__:
    from . import value_blocks as value
else:
    import value_blocks as value

ex, first, overlap = value.ex, value.first, value.overlap
blocks, MATHLIB = value.blocks, value.MATHLIB
bucket = first.selection.bucket
SCREEN_DIGEST = "79caefffe8793e965dd136324cbb66468d648620ff71baa20b4d0f7ef2670727"
ELIGIBILITY_DIGEST = "861460d830acbafc97b89a54c761adf217e13a71863e4f932ce469e0916aacf8"


def order(family):
    return sha256(("prospective-v1/" + family).encode()).digest()


def ranks(pool):
    """The second occurrences retain their own hash order, independent of winner order."""
    winners, second = {}, {}
    for entry in sorted(pool, key=lambda row: order(row[0])):
        key = bucket(entry[0])
        if key in winners:
            second.setdefault(key, entry)
        else:
            winners[key] = entry
    return list(winners.values()), list(second.values())


def discover(path=None):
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
        numbers = first.select(data.decode().splitlines())
        if len(numbers) < 2:
            counts["empty_future" if numbers else "no_offer"] += 1
            continue
        pool.append((f, numbers, sha256(data).hexdigest()))
    winners, second = ranks(pool)
    previous = [(f, ns, digest) for f, ns, digest, _ in (*first.SCREEN, *value.SCREEN)]
    if len(previous) != 156 or winners != previous:
        raise ValueError("Original bucket winners changed")
    counts.update(candidates=len(pool), buckets=len(winners), second=len(second))
    return counts, second[:96]


def proposals():
    return [(f, ns, digest) for f, ns, digest, _ in SCREEN]


def check_eligibility():
    """Pin every classification, including the excluded files."""
    for f, _, _, issue in SCREEN:
        if issue not in (None, "helper type", "target type", "helper relation", "predicate",
                         "source replay", "cursor", "premise", "syntax", "statement text",
                         "helper proof", "helper declaration"):
            raise ValueError(f"Unresolved eligibility for {f}: {issue}")
    results = json.dumps(SCREEN, ensure_ascii=False, indent=2) + "\n"
    if sha256(results.encode()).hexdigest() != ELIGIBILITY_DIGEST:
        raise ValueError("Changed inspection eligibility")


def entries():
    check_eligibility()
    for f, ns, digest, issue in SCREEN:
        if issue is None:
            yield f.split("/")[0], f, plan(f, ns, digest)


def cases():
    return [dict(group=g, family=f, plan=p, prior=False, split="test") for g, f, p in entries()]


def check():
    """Verify the pinned proposals and earlier rank-one owners without using the cache."""
    text = json.dumps(proposals(), ensure_ascii=False, indent=2) + "\n"
    if sha256(text.encode()).hexdigest() != SCREEN_DIGEST:
        raise ValueError("Changed inspection selection")
    check_eligibility()
    omit = first.excluded()
    owners = {bucket(f): f for f, *_ in (*first.SCREEN, *value.SCREEN)}
    for f, ns, digest in proposals():
        earlier = owners.pop(bucket(f), None)
        if earlier is None or order(f) <= order(earlier) or f in omit:
            raise ValueError(f"Invalid rank, duplicate bucket or repeated source in {f}")
        data = (MATHLIB / (f + ".lean")).read_bytes()
        if sha256(data).hexdigest() != digest or first.select(data.decode().splitlines()) != ns:
            raise ValueError(f"Selection changed in {f}")


def headers(f, ns):
    lines = (MATHLIB / (f + ".lean")).read_text().splitlines()
    return [dict(blocks.declaration(lines, n), offset=i) for i, n in enumerate(ns)]


def plan(family, ns, digest):
    """Preserve each header and fix adjoining command starts mistaken for attributes.

    In Schroder, three consecutive one-line theorems begin with @[simp]
    and end with a bracket. The earlier parser backs up through them as
    if they were standalone attributes. Use the actual next command line,
    without changing the prefix, any declaration, or the supplied proof.
    """
    goals = headers(family, ns)
    if all(a["line"] < b["start"] for a, b in zip(goals, goals[1:])):
        return blocks.plan(family, ns, digest)
    data = (MATHLIB / (family + ".lean")).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Changed source for {family}")
    lines = data.decode().splitlines()
    for left, right in zip(goals, goals[1:]):
        if right["start"] <= left["line"] and right["line"] == left["line"] + 1:
            right["start"] = right["line"]
        if right["start"] <= left["line"] or not blocks.adjacent(lines, left, right):
            raise ValueError("Invalid command boundary")
    declaration = "\n".join(lines[ns[0]-1:goals[1]["start"]-1])
    intro = blocks.INTRO.match(declaration)
    prefix = declaration[:intro.end()-1] + goals[0]["header"] + " :="
    if not declaration.startswith(prefix):
        raise ValueError("Changed helper boundary")
    return dict(source="Mathlib." + family.replace("/", "."), sha256=digest, unfoldKey=None,
                goals=goals, predicates=[blocks.src.signature(g["header"], infer=True) for g in goals],
                suppliedProof=declaration[len(prefix):].rstrip(), repeats=1, cap=blocks.src.CAP)


def screen_rows():
    """Include all nominations in the audit, even malformed command boundaries."""
    return [dict(family=f, group=f.split("/")[0], prior=False, split="test",
                 plan=dict(goals=headers(f, ns))) for f, ns, _ in proposals()]


def audit(rows=None):
    """Compare source headers and import exposure, recording shared buckets separately."""
    rows = cases() if rows is None else rows
    report = value.audit(rows)
    files = {r["family"] for r in rows}
    report["imports"] = {key.replace("reserve", "inspection"): v
                         for key, v in report["imports"].items()}

    def statements(records):
        return {(r["family"], g["line"]): g["header"] for r in records for g in r["plan"]["goals"]}

    here = statements(rows)
    for key, earlier in (("value_screen", value.screen_rows(value.SCREEN)), ("value", value.cases())):
        names = {r["family"] for r in earlier}
        if files & names:
            raise ValueError("Shared value panel file")
        report["statements"][key] = overlap.compare(statements(earlier), here)
        report["features"][key] = overlap.feature_overlap(earlier, rows)
        report["imports"][key + "_to_inspection"] = overlap.exposure(names, files)
        report["imports"]["inspection_to_" + key] = overlap.exposure(files, names)

    # A new file can have a familiar directory and share mathematical structures.
    owners = {bucket(f): (f, panel, issue is None) for panel, screen in (
        ("first", first.SCREEN), ("value", value.SCREEN)) for f, _, _, issue in screen}
    report["buckets"] = {f: dict(bucket=bucket(f), winner=winner, panel=panel, eligible=ok)
                         for f in sorted(files) for winner, panel, ok in [owners[bucket(f)]]}
    return report


def scan(out):
    """Use the same preflight as the original first-offer screen."""
    check()
    out.mkdir(parents=True, exist_ok=False)
    # Reuse the complete earlier Lean check, including independent source replay
    # for every target. The only change is the lower bound on the block size.
    source = Path(__file__).with_name("AcquisitionPreflight.lean").read_text()
    runner = out / "ProspectivePreflight.lean"
    if source.count("p.goals.size ≥ 6") != 1:
        raise ValueError("Review the original preflight entry point")
    runner.write_text(source.replace("p.goals.size ≥ 6", "p.goals.size ≥ 2")
                      .replace("at least five targets", "at least one target"))
    for f, ns, digest in proposals():
        cfg = plan(f, ns, digest)
        path = out / (f.replace("/", ".") + ".json")
        path.write_text(json.dumps(cfg, ensure_ascii=False, indent=2) + "\n")
        result = subprocess.run(["lean", "-j1", "--run", runner, MATHLIB / (f + ".lean"), path],
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                env=dict(os.environ, LEAN_NUM_THREADS="1"))
        log = result.stdout
        path.with_suffix(".log").write_text(log)
        expected = f"ELIGIBLE {cfg['source']} {len(ns)-1}"
        if "PANIC" in log or (not result.returncode and expected not in log.splitlines()):
            raise ValueError(f"Invalid preflight for {f}")
        if result.returncode and "uncaught exception: " not in log:
            raise RuntimeError(f"Preflight infrastructure error for {f}: {log[-200:]}")
        yield f, log if result.returncode else None


def reason(log):
    if log.split("uncaught exception: ")[-1].startswith("Missing predicate: "):
        return "predicate"
    return value.reason(log)


def preflight(out):
    for (f, log), (_, _, _, issue) in zip(scan(out), SCREEN, strict=True):
        actual = reason(log) if log else None
        if actual != issue:
            raise ValueError(f"Changed eligibility in {f}: {actual}")
        print(f, actual or "eligible", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check", "discover", "preflight", "manifest", "audit"))
    parser.add_argument("out", nargs="?", type=Path)
    parser.add_argument("--cache", type=Path)
    args = parser.parse_args()
    if (args.action == "preflight") != bool(args.out) or args.cache and args.action != "discover":
        parser.error("Use an output directory for preflight and optional --cache for discover")
    if args.action == "preflight":
        preflight(args.out)
    elif args.action == "audit":
        check()
        print(ex.b.dump(dict(screen=audit(screen_rows()), eligible=audit())), end="")
    elif args.action == "manifest":
        for row in cases():
            print(json.dumps(row, ensure_ascii=False))
    elif args.action == "discover":
        counts, chosen = discover(args.cache)
        if chosen != [(f, ns, d) for f, ns, d, _ in SCREEN]:
            raise ValueError("Discovery changed")
        print(dict(counts))
    else:
        check()
        print(len(SCREEN), "screened", len(cases()), "eligible")


# Family, source lines (offer first), SHA-256, preflight exclusion or None.
SCREEN = (
    ("Topology/Algebra/Module/Spaces/PointwiseConvergenceCLM", (185, 189),
     "cb0de6a0931847055f76de0016bd97e93c73140c2d65e99524bd4005283edf5e", "helper type"),
    ("NumberTheory/SmoothNumbers", (112, 119, 128),
     "c209b78ad835631efc6da13f1ad8e67fd66dc1f2671c36c1137dac4d03f0a716", None),
    ("Data/PNat/Interval", (30, 33, 36, 39, 42, 44, 47, 50, 53),
     "870b6dd4bfb8c95da8aae32b7be92cbe1ca62024d9863141509da63322c54763", None),
    ("Algebra/Module/PointwisePi", (36, 41, 45),
     "d79be0f147bb866698ee2f51c4a914e6502069a6a51e840085eedc672de06050", None),
    ("Data/List/SplitLengths", (36, 40, 43, 47, 55, 65, 73, 84, 94),
     "4b070e79cbc4bff17bb49e56bd6e2c7a1d55178f3220a7f457d2574fb7d4e4ea", "predicate"),
    ("Topology/MetricSpace/Infsep", (108, 112, 115, 118, 121, 125, 130, 133, 136),
     "96ddf0b05c572500e23edefc424f78a103c675626487fe6e937d96db72d3deaf", None),
    ("Algebra/Algebra/Hom/Rat", (27, 32),
     "12c249d538139bb9a305396e4c35b870cf780daa16e99017df2c410708f1aea0", "helper type"),
    ("Algebra/Group/Subgroup/Even", (39, 42),
     "2cdcdd3169422653eb7c259804a5698d67213999cd244339d03803e54c86884a", None),
    ("Algebra/Order/Group/End", (41, 43, 44, 46, 47),
     "1087f9ca19d77cfc70b50d1a1c5565aaebc8464600dee2952196e6da46cf402d", None),
    ("Analysis/Complex/Convex", (28, 37, 41, 45),
     "49d96bc831cc6929b81c966f3146562a96d3ce472cadce9225d5ef9688f1960b", None),
    ("LinearAlgebra/Multilinear/DirectSum", (57, 66, 75),
     "abe9007a59c9d4b39ff1e72a130761c8f2c4432a214ea68c6f948e18edb14db5", "helper type"),
    ("Data/Nat/Hyperoperation", (47, 51, 55, 61, 65, 69, 73, 77, 81),
     "a9ed1ca02c953199e8fac21a926ae8308619949d11bbbd13842fe1893b914fcc", None),
    ("Data/Fin/Fin2", (133, 136, 139, 142),
     "de70323f3700cf289cefd6e735be6b5c3b17d7baac1a78467278a0401cff62ed", None),
    ("Topology/ContinuousMap/BoundedCompactlySupported", (37, 41, 54, 62, 69),
     "f17ad822020b9eca62fc25dc0d6974049ccbc67ea170ef3da24d0a302e4e5f5a", None),
    ("Analysis/InnerProductSpace/Affine", (25, 29),
     "3d51f5a3a8dfc3c5cd1a273428161ecdddca9d7f5dd40cc341b11349945ee57c", None),
    ("Combinatorics/Additive/FreimanHom", (274, 278, 282, 286),
     "ca654b374e6ee60e97afe20b7483bf358bc6c52ff1795be0a611bc8b3969dca3", None),
    ("GroupTheory/DoubleCoset", (40, 44, 48, 51, 58, 66),
     "be0786d83bb43ebaa91d7c52933bbac30917e534f378d279170e4f2cda4e4c62", None),
    ("Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/ConjSqrt", (38, 41, 43, 46, 53),
     "4e9e011ad9b25772ae93baaff852631e2440c21b4faa84f2c7e35e4eff126a69", "helper type"),
    ("Order/UpperLower/Prod", (58, 62, 65, 69, 73, 77, 81, 85, 89),
     "6f17e57eaeb4b1a21e7756ae14654ab3acb0a963cf8aba8821f9191b690ecbdd", None),
    ("Order/Nucleus", (64, 65, 66),
     "db3a6c0ef760d58f72751edba6748ea4ea82812a6ba00f4182751e569aaa4f8f", None),
    ("Analysis/CStarAlgebra/Unitary/Maps", (40, 43, 46, 49),
     "311b8919f04efa1f2f1bc9e0da12cc062658d9a888a4f8a1bd23f218ad4ed462", "helper type"),
    ("LinearAlgebra/Matrix/GeneralLinearGroup/Card", (89, 93),
     "d4290503a2a53a5fc1f8fdee72a1548df2b37097e8e11dd391d166e055bd8590", None),
    ("Data/Finset/CastCard", (43, 46, 49),
     "8949a02a8ca5b5af77f355ed706858920e5314e570848617bb603c2e1f8c3cc7", None),
    ("Analysis/Calculus/Gradient/Basic", (95, 99, 103, 107),
     "3a427ea97bc7675a1e42c96b618f7270001c50e3d2e7cbb88a01ccbc90f9425d", "helper type"),
    ("Analysis/Real/Pi/Bounds", (222, 225, 228),
     "c16fe22d8fdcd9a3690dffa055ad10548cf0360e0a72f762ef67a8d04091cbe5", None),
    ("LinearAlgebra/BilinearForm/Isometry", (77, 81),
     "7970298f796127b6ac10df40856ce13d5a52481c75d954812c0ec42ef9a700f7", "helper type"),
    ("Data/Int/CardIntervalMod", (66, 70),
     "58c40980fdc7f8576f83aa9c2ea5c18ed6bda6d90126d7e37c4000318b43dcc2", "premise"),
    ("Combinatorics/SimpleGraph/CycleGraph", (42, 43, 44, 45, 47, 50, 53, 60, 69),
     "ebe550c02e7eca0a0ae6adb303885a992fe96b8aae5f72726d142ca071a629df", "target type"),
    ("Data/Vector/Zip", (28, 33, 39, 45),
     "b35e088ab83ce8da03f5677ee06bca306447b121784f3c46da47810339fb4233", None),
    ("Topology/Order/WithTop", (201, 205),
     "64a69214c6877576930c29f4b0bfd135486b6b3786a1333ca32bd732e072b0e1", None),
    ("Analysis/Convex/Strong", (52, 55),
     "c082ba42484e5f5fe051eda1ed21b71bb54a8c42e48466acf82d6f2be0faaca7", None),
    ("RingTheory/Polynomial/Opposites", (42, 47, 51, 54),
     "51d4b47eabaf856034a8b5f3f610c018d1be556b26221d26009bbebefeb6de75", None),
    ("Analysis/ODE/Gronwall", (46, 49, 53, 67, 72, 78, 83, 86, 94),
     "deda8b08f889c42472ed5f44b878d5a0bd2c91c1ec95153ed1773c6719351f67", "target type"),
    ("Combinatorics/Matroid/Minor/Delete", (56, 58),
     "61d0c0fb56e9413ca065f9ef5ee460a2a0bf0e5d9ba9444018fce8dd2ca594be", None),
    ("Data/PFun", (82, 85),
     "69965d620a377260f12a71f7dfddf75c77d0addb6219b3267f7360e314702a86", None),
    ("Algebra/Polynomial/Sequence", (63, 67, 71, 74, 77),
     "fa5349d2c3650beae1659708a4097fecd6ab87d7090c60c57ee970be9517ee0f", None),
    ("Algebra/GroupWithZero/ProdHom", (85, 90, 94, 95, 98, 104, 109, 115, 120),
     "fdf81cb046b55548d142bba3cd92f272ba694708395316566910ab524f8d16fe", None),
    ("LinearAlgebra/AffineSpace/Dimension", (55, 59, 63, 69, 73, 77, 80, 84, 88),
     "7acd70b3f654fb76a4fb65a8d928ba0319cc91064f3839b19ae88f6a2e8e6f47", None),
    ("Topology/IsClosedRestrict", (47, 53, 59, 62, 70, 76),
     "75626d6572b708452def952006cb659ee0d2223a46fa356552157da795d2f101", "target type"),
    ("RingTheory/Algebraic/Denominator", (56, 61),
     "18cb77ecb16a4f8d37b24f84dae9730d4641e1f13b69566a2888068c8936078d", None),
    ("MeasureTheory/Measure/Tilted", (56, 59, 73, 77, 81, 83, 93, 100, 104),
     "1113e8d55a04d9954a4dd9b3f4fcb1b3aac5f394a85bfb2dbdbd7422893d9ec8", "target type"),
    ("Analysis/Normed/Lp/lpSpace", (80, 84, 87, 90, 93, 99, 109, 121, 128),
     "9b70cf14c195df1c446a0e1000417126dc30d3b900d7408b79d922e20b657343", None),
    ("Algebra/Quandle", (163, 165),
     "5019ed844820c3ed1c19c5d589ddeed6bed07c2f339c45bb725e0c940c97cf85", None),
    ("GroupTheory/GroupAction/SubMulAction/Closure", (40, 44),
     "8c50b5c64b0239ac191c08d55913136e5f172182036c115667b8e49d4e2778cc", None),
    ("Algebra/MvPolynomial/Comap", (42, 47),
     "9026f24c960dcd845460a9284c4a31ed71e870947fb7cf1bb8506cfe1d4054ac", None),
    ("SetTheory/Ordinal/FixedPointApproximants", (85, 89, 93, 98, 105, 114, 120, 127, 140),
     "4aa868012ca76eb1467bba9a041a08fa2548981392ad7c7bb9adabd9c212ce17", None),
    ("Order/SuccPred/Tree", (47, 52),
     "f4522ee0d64c812ee8d4345957d89012994421a4c25ba5819d29d91b2c63bdfd", None),
    ("Data/NNRat/BigOperators", (26, 30, 34, 38),
     "faa91cb233f95967b3e7aabbffa6f6ba65a37bb74a573ee76eeff66c39c14898", "helper type"),
    ("MeasureTheory/Function/ConditionalLExpectation", (149, 153, 160, 163),
     "639ba17e85c085f0fbe5777cd9cc1116c43c82e4ed8f18a3e14a6e3873068c15", "premise"),
    ("MeasureTheory/Integral/TorusIntegral", (84, 87, 91),
     "391827a177475a41b1d4806b563673c7a89e14da939511f4231c44933e21b23e", None),
    ("Geometry/Convex/Segment", (56, 65, 73, 76, 79),
     "81c0d2a83f17a3fd1fe2801725ea1d3f091b559ce66b44da7bab833dc93488eb", "helper type"),
    ("Probability/Kernel/WithDensity", (87, 92, 96, 101, 104, 111, 119, 127, 137),
     "4abbffdc98c4d9ea72470bf53f3b3967d7ee7bda6958ff69513b2e17a2ec2d84", None),
    ("Data/Finsupp/Sigma", (50, 62, 68, 74, 79, 83, 87, 95),
     "8bb6ac1e2b2bb1121b5099f1bf7a9e093da6193ca8ee73b85e5a552b8a2f6e27", None),
    ("GroupTheory/Perm/ClosureSwap", (126, 136),
     "a00944b2a4bedbb1eee077ac0b55d2cd60a5424980cc4ed0a3a9db51f6aaa121", "target type"),
    ("Data/Sym/Sym2/Finsupp", (29, 32),
     "de9ee10b714442080a402a37b7dea9d613e00b507bc6b3baeba7990c70cb98e3", None),
    ("Order/Interval/Basic", (59, 62),
     "0d9ca38748e50a1d46c182f7983075547255624b1953a38628872d9ee2aa5ff4", None),
    ("Data/Set/SMulAntidiagonal", (41, 45, 50),
     "583a384cd3e7d8dacc15255e6ce6342695c6740fc335c5088dcae724b6f9810f", None),
    ("Combinatorics/Enumerative/Schroder", (59, 60, 61, 63),
     "3ed36c6f531862e110644874e75bec773d1237fda047e51c709f2dc642c0f0d8", None),
    ("RingTheory/UniqueFactorizationDomain/Finsupp", (35, 39, 42, 46, 52, 57, 61),
     "9631fa2f9091797c1f6839159f70b61e4db4ee28df9ad43563576fcb21b5eb4a", None),
    ("RingTheory/Idempotents", (531, 535, 538, 541, 545),
     "11a7cddf88cfef1f260d92e0897aa0338d4929233138c0e09804c56dd9f93d38", "premise"),
    ("Basic/Opposite", (59, 62, 67, 71),
     "d12a0eb199783a115472a0f624399b929ed81bd49b332623c9c93152a688c95f", None),
    ("Data/Matrix/ColumnRowPartitioned", (55, 59, 63, 67, 71, 75, 79, 83, 87),
     "320c8098a7f731ef60e66b2ded4fa9c1bd52ac42b05f82fcf5b5e189e7f7406c", None),
    ("RingTheory/Localization/NumDen", (61, 65),
     "f48978aeac8515d5f00300c18bbd2e990c0efce377cb2d33ca1d002226c03177", None),
    ("LinearAlgebra/TensorProduct/Prod", (50, 54),
     "c9060c3fdb1e4347a77551dbbae31cd122cb22e642f90508486c2c19ea0b6e26", None),
    ("Algebra/FreeMonoid/Symbols", (28, 31, 34, 38),
     "9e6739ba1d63f58d7d7e6927a25ba65c1e3dfdc05552f554e0ea9a80f968ae3c", None),
    ("Algebra/Ring/CentroidHom", (108, 111, 115, 119, 122),
     "37b66ef416f22a6242ff838354076cbc8daecb4d0a50eb9613f7a1fec5a88014", "target type"),
    ("MeasureTheory/Group/AEStabilizer", (54, 57, 62, 65, 68, 72),
     "eed1db13880c852bddd936f9298b1e49163dcfc719ebc10f07d767e1382feaa4", None),
    ("RingTheory/Valuation/Quotient", (55, 62, 72),
     "b376c0559882858033ce68ff29b2c6c70f2066b392495fc661adf887736ac03a", "target type"),
    ("Algebra/Star/Conjneg", (37, 38, 40, 41, 42, 43, 45, 46, 48),
     "52bfc968d2240384f3260172e1661afcb873a9bb7dbf46df6a827b4537ba18f8", None),
    ("Logic/Function/FromTypes", (34, 36, 39, 42),
     "9a2e472028bdd8627af33e87b0db9b0bae2f9f6c0b04c4ff6dc3cd40ccee6a99", None),
)


if __name__ == "__main__":
    main()
