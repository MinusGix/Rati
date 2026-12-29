"""A held-out panel with no preference for recurring helper tokens.

    python3 -B examples/prospective_blocks.py check
    python3 -B examples/prospective_blocks.py discover [--cache available.txt]
    LEAN_NUM_THREADS=1 lake env python3 -B examples/prospective_blocks.py preflight NEW_DIR

Use the first syntactically suitable helper in each file. Require one adjacent
request after fixing the helper, then take up to eight in order. Keep failures
in the pinned screen. Never substitute a later helper or a different file.
The controller still gets a supplied proof. No later proof is part of a plan.

Discovery uses a snapshot of the 3,035 compiled Mathlib files from the original
screen. Verification and deployment use only the pinned source declarations.
Groups here are top-level Mathlib directories for sensitivity checks. They
can share structures or definitions with one another and with development.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

if __package__:
    from . import acquisition_selection as selection, purchase_overlap, support_triggers
    from . import transfer_streams
else:
    import acquisition_selection as selection
    import purchase_overlap
    import support_triggers
    import transfer_streams

blocks = selection.cohort
MATHLIB = blocks.MATHLIB
CACHE_DIGEST = "d418a98cddc1cf4bb96fa61fde417cb52b546d45497406d916b81c94584a4576"
SCREEN_DIGEST = "32881bf74f9fa9005fddbc0d1d318bd3746bfcd5640aca6fcd0b38cfe141a78a"


def suitable(header):
    """Retain the earlier syntactic constraints on the offer alone."""
    binders, body = blocks.src.signature(header, infer=True).split(":= (", 1)
    return (not any(s in body for s in "→∀∃") and blocks.RELATION.search(body) is not None
            and not re.search(r"[({]h\w* +:|Decidable \(", binders))


def select(lines):
    """Return an empty tuple for no offer or a singleton for an empty future."""
    chosen = []
    for i, line in enumerate(lines, 1):
        if not blocks.INTRO.match(line):
            continue
        try:
            goal = blocks.declaration(lines, i)
        except ValueError:
            if chosen:
                break
            continue
        if not chosen:
            if not suitable(goal["header"]):
                continue
        elif not blocks.adjacent(lines, chosen[-1], goal):
            break
        chosen.append(goal)
        if len(chosen) == 9:
            break
    return tuple(g["line"] for g in chosen)


def excluded():
    """Older studies, all screening attempts and every raw development dependency."""
    omit = selection.excluded() | {f for _, f, *_ in blocks.SCREEN}
    omit.update(w.family for w in transfer_streams.WINDOWS.values())
    t = support_triggers
    omit.update(f for f, *_ in (*t.TRANSFER, *t.LATE, *t.OTHERS))
    omit.add(t.FAMILY)
    # Reconstruct purchase_experiment.cases() from group metadata only.
    anchors = set(blocks.ANCHOR_GROUPS.values())
    order = sorted({g for g, _, _, _, issue in blocks.SCREEN if not issue} - anchors,
                   key=lambda g: sha256(("acquisition-v1/" + g).encode()).digest())
    groups = anchors | {g for i, g in enumerate(order) if i % 6 >= 2}
    dev = {f for g, f, _, _, issue in blocks.SCREEN if not issue and g in groups}
    dev.update(blocks.ANCHOR_GROUPS)
    if len(dev) != 120:
        raise ValueError("Development split changed")
    visited = set()
    while dev:
        family = dev.pop()
        visited.add(family)
        dev.update(d for d, _, _ in purchase_overlap.imports(family)[1] if d not in visited)
    return omit | visited


def available(path=None):
    if path is None:
        root = selection.OBJECTS
        names = sorted(p.relative_to(root).with_suffix("").as_posix() for p in root.rglob("*.olean"))
    else:
        names = path.read_text().splitlines()
    if sha256(("\n".join(names) + "\n").encode()).hexdigest() != CACHE_DIGEST:
        raise ValueError("Cache changed. Use --cache with the original available.txt")
    return set(names)


def discover(path=None):
    """Take at most one file per directory bucket, in stable hash order."""
    cached = available(path)
    omit = cached | excluded()
    pool = []
    counts = Counter()
    for p in MATHLIB.rglob("*.lean"):
        f = p.relative_to(MATHLIB).with_suffix("").as_posix()
        if f in omit or f.split("/")[0] in ("Tactic", "Control", "Lean"):
            continue
        if any(d not in cached for d, _, _ in purchase_overlap.imports(f)[1]):
            continue
        data = p.read_bytes()
        numbers = select(data.decode().splitlines())
        if len(numbers) < 2:
            counts["empty_future" if numbers else "no_offer"] += 1
            continue
        pool.append((f, numbers, sha256(data).hexdigest()))
    pool.sort(key=lambda r: sha256(("prospective-v1/" + r[0]).encode()).digest())
    first = {}
    for row in pool:
        first.setdefault(selection.bucket(row[0]), row)
    counts.update(candidates=len(pool), buckets=len(first))
    return counts, list(first.values())[:110]


def entries():
    """Yield (coarse topic, family, plan) for preflight survivors only."""
    for f, numbers, digest, issue in SCREEN:
        if issue is None:
            yield f.split("/")[0], f, blocks.plan(f, numbers, digest)


def cases():
    return [dict(group=g, family=f, plan=p, prior=False, split="test") for g, f, p in entries()]


def check():
    """Check the frozen sample without requiring the original build cache."""
    queue = [(f, ns, digest) for f, ns, digest, _ in SCREEN]
    text = json.dumps(queue, ensure_ascii=False, indent=2) + "\n"
    if sha256(text.encode()).hexdigest() != SCREEN_DIGEST:
        raise ValueError("Frozen preflight queue changed")
    omit = excluded()
    for f, ns, digest in queue:
        data = (MATHLIB / (f + ".lean")).read_bytes()
        if f in omit or sha256(data).hexdigest() != digest or select(data.decode().splitlines()) != ns:
            raise ValueError(f"Selection changed in {f}")


def reason(log):
    text = log.split("uncaught exception: ")[-1]
    if text.startswith("Statement mismatch at "):
        return "statement text"
    if text.startswith("Invalid supplied lemma: "):
        return "helper proof"
    if text.startswith("Missing supplied lemma: "):
        return "helper declaration"
    return selection.reason(log)


def preflight(out):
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
    for f, ns, digest, issue in SCREEN:
        plan = blocks.plan(f, ns, digest)
        path = out / (f.replace("/", ".") + ".json")
        path.write_text(json.dumps(plan, ensure_ascii=False, indent=2) + "\n")
        result = subprocess.run(["lean", "-j1", "--run", runner, MATHLIB / (f + ".lean"), path],
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                env=dict(os.environ, LEAN_NUM_THREADS="1"))
        log = result.stdout
        path.with_suffix(".log").write_text(log)
        expected = f"ELIGIBLE {plan['source']} {len(ns)-1}"
        if "PANIC" in log or (not result.returncode and expected not in log.splitlines()):
            raise ValueError(f"Invalid preflight for {f}")
        actual = reason(log) if result.returncode else None
        if actual != issue:
            raise ValueError(f"Changed eligibility in {f}: {actual}")
        print(f, actual or "eligible", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check", "discover", "preflight", "manifest"))
    parser.add_argument("out", nargs="?", type=Path)
    parser.add_argument("--cache", type=Path)
    args = parser.parse_args()
    if (args.action == "preflight") != bool(args.out) or args.cache and args.action != "discover":
        parser.error("Use an output directory for preflight and optional --cache for discover")
    if args.action == "preflight":
        preflight(args.out)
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
    ("RingTheory/Trace/Defs", (76, 79),
     "b373a0e0d8e22859ef552324ee3600646f369db424f13adf0134f0053e8dd546", "helper type"),
    ("Algebra/Group/WithOne/Basic", (67, 71, 75, 79, 82),
     "328d9cbff2745b28bdcd6b474c4b4bd8a732386b2d3dea0b8e6fc8213f309928", None),
    ("Order/UpperLower/Relative", (32, 36),
     "e0aa30fd3fec7bc3d1ceb5be840d5cbbd422e9929c96fb093006a69473efded1", None),
    ("Analysis/Normed/Module/MStructure", (97, 100, 134, 151),
     "6eab5da519bf9eea4732330b90d5ac01d9e626b3c6d5237925dc0df10380cf40", None),
    ("Analysis/InnerProductSpace/Positive", (181, 183),
     "30edbc1dec9123c52764401480bfaf4a2229bb9728d0346aed1024bf81ecd692", None),
    ("Data/Finset/Slice", (51, 53),
     "b7d3102a26131bf8a17e0740bf6bdbf6fbb1f3f95b6682f338974d3890341de5", "statement text"),
    ("Analysis/SpecialFunctions/Log/PosLog", (44, 47),
     "57a7f9936e34eeab0bbd8b621141c25aa0782877086552aaf4bd27118826c09a", None),
    ("NumberTheory/Multiplicity", (155, 168, 172),
     "54f6d09d69399bf1613e390668133c24454dae4368993fcfdbaa0f4023bcb8bb", "premise"),
    ("LinearAlgebra/Matrix/Determinant/Bird/Defs", (101, 105, 110, 117, 123, 129, 133, 138),
     "7f2bd67469c6a973f8ea88764a9f31df90963c94908baad32a6f7f2f82c25f6f", None),
    ("Algebra/Algebra/Subalgebra/Rank", (32, 45, 49),
     "e90a70ad95cce0d0b1440b6543e0eeeb8b0cd05d6cae6ad45a0ee85485a4b793", "helper type"),
    ("Algebra/Order/Monoid/Unbundled/Units", (30, 33, 36, 39, 42, 45),
     "6124dba2e2ac1a3e9d7205c46e1939f9657996cea269594e95b4233b3ab57fcf", "helper type"),
    ("Algebra/MvPolynomial/Division", (53, 58, 63, 66, 69, 73, 78, 83, 88),
     "e6afbaf3f80fcea947ef5edb138b5dce4b503ece059a7da832fb1348f5d84ff6", "target type"),
    ("Algebra/Polynomial/CoeffList", (69, 72, 77, 80),
     "4db32956b711b5cf277029cca1ae7247cc83fbeb8fe3ba30a3917160c998d5ae", None),
    ("Data/Int/Log", (74, 82, 86, 92, 96, 100),
     "5fc911f8e6a26a0876c58904c2a5fe94b34ad1d2900c808f2d1e46d11cd38df3", None),
    ("RingTheory/Polynomial/ContentIdeal", (55, 58, 62, 69, 76, 81, 86, 89, 91),
     "f71339fb70a7102a3a3fde7a4a1cc09bf3ce80a8a4cf60a76e51bec823df3bb5", None),
    ("Data/Stream/Init", (45, 49, 53, 57, 61, 65, 68, 70, 73),
     "69ea4daa006ab2817e0807ee6b515e673c452b662ee814f7b203ad84cc1a485c", None),
    ("Data/PNat/Find", (93, 95, 97, 101, 104),
     "71e2ea20d21607422ab612e93f1dbc10b8fd076a95d8ac90975cba7d4c48afcc", "premise"),
    ("GroupTheory/MonoidLocalization/Order", (53, 57),
     "c955e89de7d7c40f9e0a0863df150b83e6032e84aa5f3a6a95492acc3b965799", None),
    ("LinearAlgebra/AffineSpace/AffineSubspace/Range", (50, 53, 57, 59, 62, 64, 67),
     "077ecaf8505e2a1421efff23044969d3759457d8c75ba808053758205e3f3e6d", "target type"),
    ("Data/Pi/Interval", (38, 41, 44, 47, 50),
     "f90feb943f36b11b2391ffb78f5c56366c31d45d1eee0e75c2a67d31a0572638", None),
    ("Data/Nat/Dist", (30, 33, 35, 37, 39, 41, 44, 45, 46),
     "9c15cafd54b701645adcf41830f38db04cf14e9f211abc5397dd8d429d4c578d", None),
    ("Topology/ContinuousMap/Ideals", (135, 139, 145),
     "454c2611d26516d0bbb11256fbdb945de30786b2385bc5dfb4f61a414819aef2", None),
    ("Data/Matrix/DMatrix", (54, 58),
     "5ce44ed3ebf4122acc01d3dc0c07689505dcd9cc66ca4a4e04de09ce82c9a264", None),
    ("LinearAlgebra/BilinearForm/Orthogonal", (111, 113, 115, 118, 122, 127, 132, 136),
     "7235a12611e5e1f729bd3c73c8b5aafbe1584af9e0958082f85ed3591bdb46e6", "target type"),
    ("Algebra/GroupWithZero/Action/ConjAct", (29, 30),
     "e91a71482b0c02218655bda1f0ed7542783925b5e87547d6cf6763746b0727d0", None),
    ("Topology/Algebra/Group/SubmonoidClosure", (118, 123),
     "eff66dcf71c23c56947c25fecb8882de5fd73cff11ade9a9320b877e29443245", "helper type"),
    ("RingTheory/Algebraic/Pi", (47, 52),
     "2fa7139b167952d899444ef799beae3b3f45f53c07126e265a0b4e6e4ad46f40", None),
    ("Data/List/ModifyLast", (33, 46),
     "9c3797911f266a40dce0fb4cb32520c18ba49ea9803d79435d381a56005939b6", "helper proof"),
    ("Analysis/Convex/GaugeRescale", (41, 45, 47, 52, 57),
     "953db19440ca3ebf0466e3977c323df29fa37ea0de26225fddd7c4d245416c35", None),
    ("Order/Booleanisation", (63, 64),
     "f234831dd70312a7abf3790f3340c566c1ba34671b240f2c7b2bc2ecc3a3b969", None),
    ("Data/Fin/Tuple/Finset", (24, 28, 32, 36, 42, 48),
     "461bb135ca89304624d2afbe295718438860b2fa8db775269a6266dd87601c5f", "helper type"),
    ("Topology/Order/SuccPred", (78, 82, 86, 90, 99),
     "6ad5608f636b3d1efefe9108689595f7be9e63f9ddf9e13f27d3ad38ec98702e", "helper type"),
    ("GroupTheory/Perm/Cycle/Concrete", (199, 202, 205, 207, 211, 214, 217, 220),
     "1d45cbd06d77cad79a69daaa2023b7571eae087200b3c22d01b2c9a1399609ca", "predicate"),
    ("MeasureTheory/Measure/SubFinite", (38, 54, 63),
     "412c92aef5db235a41ba29f58629a0be5bfb96a48a49750f2eb26dcc4224b28c", None),
    ("Combinatorics/Additive/Dissociation", (62, 67, 73),
     "2009eba853c2b38954ca5c8b57548506d8c023bd3e409a1a849dbdc48453d57d", None),
    ("Topology/MetricSpace/BundledFun", (58, 60),
     "8d28be3982ef4848b290b6b794aec5790e2c9b89158757404f53507ef8b2612e", "premise"),
    ("Topology/ShrinkingLemma", (117, 127),
     "5f1cbd40d320f89d2a7d183de674ea1b31a05c4e0bbd1b24e85e44141b3969ae", "premise"),
    ("Analysis/SpecificLimits/ArithmeticGeometric", (46, 48, 51, 63, 67),
     "a71337af815cf69f1c4985c85d232124ba9ad53ede011b9e792b786b5b3f4117", None),
    ("LinearAlgebra/FreeModule/PID", (409, 424, 429),
     "64cd00b2c04f188a9d87edc8e249aac4ee6ebfae66a92a092cbbcbf0cee33f48", "helper type"),
    ("Algebra/Lie/Basic", (117, 120),
     "d5c8eb913a8bbc88f13bf1baa2b775a0fbc036c753907ccb1457e72434ef016f", None),
    ("Algebra/MonoidAlgebra/Cardinal", (27, 31, 34, 38, 41, 45),
     "bc4427b1cf2414c1cb0482e2b1d067163ba81edcffefda2374ecd12cc43a0459", None),
    ("Dynamics/Ergodic/Ergodic", (249, 251),
     "f27e34021fbf4ec68dace6b79a5b844c4a3bbe57015777e7ed69d9d3470f6255", None),
    ("Algebra/Module/LinearMap/FiniteRange", (62, 66),
     "2795b89626d39aeb05425dc7892c83c5a10d0929ff4ce2db28e4201fc1c55605", None),
    ("Topology/Instances/PNat", (29, 32, 34),
     "976f81e89c0e826b20cc64532e6bd9b87a445dae6892571771a2efc64288ca7a", None),
    ("Analysis/Fourier/Notation", (114, 118, 122, 126),
     "01b8fc5d076207bf7019fbe0c6c7c520e38ebe4b6569cda76011fb15229079f1", "helper type"),
    ("LinearAlgebra/Multilinear/Pi", (120, 127, 131),
     "efa85ec324cc4c995b03563732f19a1e6e4c5f5d98baee3c2b9d65e0cd1f8a54", None),
    ("NumberTheory/Zsqrtd/Basic", (49, 52),
     "2e19f74094a0f12741b52b06d0f67b1c4c91a79040766b26b5690ee9ad283eb6", None),
    ("Algebra/PresentedMonoid/Basic", (95, 97),
     "c27083b8f8cde0437299c837bd1f7a4c8446e30ca2254817bcb2958bf94cb26d", None),
    ("LinearAlgebra/PerfectPairing/Basic", (71, 72, 74, 77),
     "5192a4229e0f63d9e6a5a99e566e75d4bb891cf41a130a3867c7470a2ab8aa89", "helper type"),
    ("RingTheory/LocalRing/RingHom/Basic", (93, 96, 100),
     "a62a2ae5df5d54b356809e07c4779dafb2485075928f593a913be55a54187aff", "helper type"),
    ("Analysis/Calculus/Deriv/Abs", (202, 205),
     "10bc26d251c4a097894f0e740db3fabe6ea078602f6e75b91cbe473ab66cd2f3", None),
    ("Analysis/Complex/ExponentialBounds", (50, 53, 56, 61, 67, 71, 74, 86, 89),
     "210f05f598ad2af13ba2f8777a9cfe9dd07626028ae7962847ed19198b34396b", "target type"),
    ("Analysis/Asymptotics/LinearGrowth", (168, 173, 178, 181, 184, 187, 190, 194, 198),
     "012b007612da056732cd7b6ce84b5824120784f5d655a3a173fd9b5c026b8477", None),
    ("LinearAlgebra/QuadraticForm/Isometry", (71, 75),
     "0c4bbf478e179a8d4607efc379f08f1d4754e369104b83df3df20cfb019a6157", None),
    ("SetTheory/Ordinal/Veblen", (69, 72),
     "ac80a4f22fa029284d11c6834117a7c93652322a0847d06b39a2b4a78dd69f24", None),
    ("MeasureTheory/Group/ModularCharacter", (52, 93, 99, 105, 109),
     "254fce310234c815c1f8e2bd414b44bb0c0a17c81307a8bbabeacfc634d27881", "helper type"),
    ("Algebra/SkewMonoidAlgebra/Lift", (62, 65, 68, 72, 75, 79, 82),
     "8932bf9e8d2327cb86c1848c3a1fb5b8580dd415f4961d2c35b8e981f99fee14", "target type"),
    ("GroupTheory/PGroup", (275, 286),
     "a3dd415e9237c716462406ee62b29cb7a88bab34147bcde390979028ab60a540", "premise"),
    ("Combinatorics/Matroid/Sum", (114, 116),
     "299f933e86491f4679464fe02eeb7c131c4c9332bdfa98ceedbf6d9781ceedb7", None),
    ("Topology/Homotopy/Basic", (133, 137, 141),
     "884a91a7dd19ed0ab6557cd603595a8975c501fba5163ff9a864f405bf47e844", None),
    ("MeasureTheory/Integral/IntervalAverage", (48, 51, 58, 63),
     "17fff98d2f8b9fa4967d6347677c2b050f454984f32e5c18949af7ff113e0c5a", None),
    ("Dynamics/TopologicalEntropy/DynamicalEntourage", (55, 59, 62, 66, 79),
     "af41ab3347139c81112e69a9e5b819ca4c2e962f281ea74d7189b59c07d70c28", None),
    ("Combinatorics/Young/YoungDiagram", (81, 85),
     "cba6a6072d18590a0bfe7a5e73d10a4f2620c2a054ab7d0b3df1d1c6b157a73c", None),
    ("Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Unitary", (42, 50, 54),
     "3ba9ef8026a7646963b89875c206bd2e4f10a701625d052cc65bc04639c5fb3b", "helper type"),
    ("LinearAlgebra/Quotient/Pi", (83, 87),
     "f5cceda20bb09b99b90e0bac255e9a7f8f94e054b0a16084138230eed9a6ed72", None),
    ("LinearAlgebra/Basis/MulOpposite", (35, 38, 42, 46),
     "ff42c845dda16dd9fe2a13251ec7ad6364e8bb2113eb5f36cc84a98d45c9e089", "target type"),
    ("Order/Heyting/Hom", (192, 195),
     "c494f58fffcdc96d5d6c50c782430b7ab140d912a7bdc3471f08249e77b112b4", "helper type"),
    ("Algebra/Ring/Subring/IntPolynomial", (41, 44, 47, 51),
     "4b6f092d29e3282590dbef8b8a54d1f963a999c33d0f17902ec002272d11220f", "premise"),
    ("Data/Semiquot", (46, 51, 54, 58, 61),
     "7e9a841cd5a7fdd839d35b6729181d2f41bba53977027f1d1573bad13b9d9795", None),
    ("Algebra/CubicDiscriminant", (102, 106, 110, 114, 117, 119, 121, 123, 125),
     "1c997a71a53cb0ef78e7e8b9d841bbd636cafaf195edf5e1e2b4f0e3f19b3050", None),
    ("RingTheory/Ideal/IsPrincipal", (65, 68, 71, 77),
     "8c613c11e5d1d36fb03d2f8cf7972ae51a0c6e7aaf78326b56860e3c6844d2b8", None),
    ("RingTheory/FiniteLength", (76, 85),
     "c9a1db6a31e16de08e16a2915f9d33adb49f929e9f009770a4204bc4324a9d81", "target type"),
    ("MeasureTheory/Function/Holder", (99, 106, 113, 120),
     "a6b0654923e8f6b84b5da20c6ddd5cd8f8831b232577230dbe7a4458e85d318a", "helper type"),
    ("Basic/Real/Sign", (43, 47, 50, 57, 61, 70, 77, 83, 91),
     "bb127c9a3ade7a89b6b59df81286a65f589871c4aa50d2d26c2331e1010d2a7c", None),
    ("MeasureTheory/MeasurableSpace/Card", (139, 156, 163),
     "9c3e03d90dd002b0db1786bb943d800374719dac533fc7d0ab45e6fa17095628", "predicate"),
    ("Basic/TwoPointing", (56, 58, 61),
     "33e9b626ffe87812e58357a1425e4d3a938f25fdc07e8cb1e53b6a79686a568d", None),
    ("Combinatorics/SimpleGraph/Trails", (86, 91),
     "365ad444c22260cb0d1606e41b0cd286c41b32a802efb1a262c9054f8dc84afe", None),
    ("Algebra/BigOperators/Ring/Nat", (26, 34, 38),
     "6c210c6856718084512792a2e605a04997b6403151266fa294278bf4b7846b53", None),
    ("Algebra/TotalMonoidAlgebra/Defs", (104, 105),
     "110f19a9567275fbe938118201edff42a4656dffa9e49333c4ccdfdd1fc161a4", None),
    ("Analysis/Real/Pi/Wallis", (50, 54, 61, 76, 82, 87, 94),
     "8c47aa086ed8432eb2930a9e7291049c4ba9556e8ca6ea290c360c21ec88e6b9", "helper type"),
    ("Topology/Convenient/GeneratedBy", (146, 149),
     "7fbbe847ebe2fe52076beebf875770c280ffc50997e34a248798af2efd1479e3", None),
    ("Analysis/ODE/Basic", (62, 66),
     "81012212aa96b2f96f4e27ba177a2baf01064fe6a165b5c5c98b9f27789505b6", None),
    ("Geometry/Manifold/StructureGroupoid", (329, 333, 339),
     "a20c5ac2d22b72b587fdc6eda059a846e24ae097a187aaf7a85ec8ff5053ae63", None),
    ("Data/Vector/Mem", (43, 46, 50, 54, 57, 60, 66, 73, 79),
     "20a33e03effd06fb52b6f2983449879dcfa4ff818c567b402a2614f2b67abaf7", "predicate"),
    ("RingTheory/KrullDimension/Basic", (41, 47, 50, 54, 58, 66, 71),
     "ea48a21e3533782c56a86cfbb0bc57035a6d6d6d0b8d8b5ed462f2712c95aa05", None),
    ("Order/SuccPred/Fin", (35, 38, 42, 47),
     "0631980c277f85d58a912d3410188e394b35abcd3cd70e12b4c5982dc524392c", None),
    ("Analysis/Matrix/MeasurableSpace", (67, 69, 72, 76),
     "cd1624f41e760b64a4cb192903181e1532f6602fd8bbc91fb3a082a9019504ac", None),
    ("Algebra/AddConstMap/Basic", (83, 89, 92, 97, 102, 105, 111, 115, 121),
     "f47c28f84748590934f832645500de0efb05e1cfb28d49ab2012b3ec5c346152", None),
    ("LinearAlgebra/SpecialLinearGroup", (132, 136, 140, 144, 148, 152, 156),
     "cfcbb4997eaf202a00cd4eeafc2880e5d31ea22c9a8ecdda09577dd4673e2115", "target type"),
    ("Order/Bounds/Lattice", (34, 39, 45),
     "501aeea038e8df57b0f53d0bb866c86e9461a177673bb29ca13beb37d11d6191", None),
    ("Data/ENat/BigOperators", (34, 38),
     "aa967e882f0b4246309d0364ec6c676cd70f5114352c5a62732fc85cda07a86f", None),
    ("LinearAlgebra/SesquilinearForm/Star", (51, 55),
     "a1703b180f58c3f41cb6b0b37a25fa3276b036da56f0e210a930003e79db8923", "helper type"),
    ("RingTheory/UniqueFactorizationDomain/Kaplansky", (37, 41, 53),
     "32ec32ca8520abea1e3646b15cccb156dcdbdf6668b664a74d45fdd385914140", "helper declaration"),
    ("FieldTheory/PerfectClosure", (87, 91),
     "7ba66898bb04c387e373b0e9e59186a8df485e8f0f0e38fb77cc7f3280c06592", "source replay"),
    ("Probability/Kernel/Composition/Lemmas", (79, 85, 97, 112, 119),
     "be28fb176d77706a55c07479d2f17715bd6f3ac27e40b568f4d4cc93fe1f8cc6", None),
    ("Data/Finsupp/Pointwise", (47, 51, 55, 58, 62, 66),
     "9b1de078303aedf78428d3b256ef6b7a4bbf6dc125f9b040695f6448b3e67e28", None),
    ("Combinatorics/Enumerative/Pentagonal/Basic", (35, 37, 40, 43, 47, 50, 56, 59, 62),
     "e7d9944fdf4b8953bdd31dfef6d83ebff7a187b153bef778b3107a08b27f3228", None),
    ("Analysis/Polynomial/SignRight", (98, 101, 110, 114, 121, 127, 130, 133, 138),
     "101a76d6dac2eb01d4cfe31f73bcf089ead527cc86b73e3ab64c6231e4aa8035", None),
    ("Geometry/Convex/Hull", (58, 61),
     "cfde44b98b4b6a836cba00cbef1f701a215afb006c4c1f8bf7d44905829b1f08", None),
    ("RingTheory/Radical/NatInt", (50, 53, 55, 60, 62, 65, 69, 72, 75),
     "0d9f9a9f5117989cad21abba591f23746c6f0c649950620e9fb8cdeda005b207", None),
    ("Combinatorics/SetFamily/Compression/Down", (55, 59, 66, 70, 76, 80, 84, 91, 105),
     "7e93111b947b1c6444c7efeae309d081551fe4ed220995bddeee8da1cdf2df53", None),
    ("RingTheory/Localization/Submodule", (47, 51, 55, 60, 64, 69, 74),
     "62dd000168a4a0067a1b932066303793dada39f4dd8a0948b24dbc5ae3fdca02", "target type"),
    ("Order/Partition/Basic", (93, 95, 99, 102, 105, 108, 111, 115, 119),
     "0536331d1ab89908047f4364c93b37f3f7c191b26ba6660db0ee5b80eac6baf4", None),
    ("GroupTheory/FreeGroup/Reduce", (45, 46),
     "7ce5bebb803450812efc6960d4d4def2709a79451ef38a7bcd15d9b8908e93bd", None),
    ("Basic/Logic/Lemmas", (30, 31, 32),
     "6a066be596b761b8a969f49a17e80c093b8531d82a3466485fbc1fe787fd56f2", None),
    ("Analysis/RCLike/Inner", (53, 57, 61, 62, 64, 68, 72, 75, 78),
     "4787e33ce71bb98c27debd404d33d3cf962cba9641497f1e2a97d0e9bf0602b4", "cursor"),
    ("Algebra/Tropical/Basic", (89, 93, 97, 101),
     "83d8997341276f9a8d93c54e0f1b30c3e8d0b178ab4335a5d3efd287c331bdfa", None),
    ("Data/Ordering/Lemmas", (25, 30, 35, 40),
     "74b868abeab0181479bbaee26e4a9c580d83d7abf64daf4f9bbbb0bded004f0a", None),
    ("Data/NNRat/Floor", (40, 43, 46, 49),
     "5c844ff15219243522dbb2b13b84a9d4095fb7077ae57c86db0e6ac582282492", None),
    ("RingTheory/RootsOfUnity/PrimitiveRoots", (93, 97),
     "71693987b05c89022fb8c6e671ff54f0b2d408abc5ac36645f30ec5d3e1713ac", None),
)


if __name__ == "__main__":
    main()
