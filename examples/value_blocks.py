"""The remaining directory winners from the frozen first-offer screen.

    python3 -B examples/value_blocks.py discover --cache available.txt
    python3 -B examples/value_blocks.py check
    python3 -B examples/value_blocks.py audit
    LEAN_NUM_THREADS=1 lake env python3 -B examples/value_blocks.py preflight NEW_DIRECTORY

Select every winner after the first 110. No new ranking, horizon preference,
substitution or filtering on expected utility. Only technical eligibility
may remove a block. The group is the top-level Mathlib directory.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

if __package__:
    from . import prospective_blocks as first, purchase_overlap as overlap
else:
    import prospective_blocks as first
    import purchase_overlap as overlap

ex = overlap.exp
blocks, MATHLIB = first.blocks, first.MATHLIB
ELIGIBILITY_DIGEST = "943496fb2c13b12a569a96875c1ab26500204d81496a14eed86f1730d8f467a7"
SCREEN_DIGEST = "538d2adc513356ac528c893a11c70d926a07a6aa7e9d60ce6600905d5baeffd6"


def discover(path=None):
    """Reproduce prospective_blocks.discover before its final slice."""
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
    pool.sort(key=lambda r: sha256(("prospective-v1/" + r[0]).encode()).digest())
    winners = {}
    for row in pool:
        winners.setdefault(first.selection.bucket(row[0]), row)
    ordered = list(winners.values())
    earlier = [(f, ns, digest) for f, ns, digest, _ in first.SCREEN]
    if len(earlier) != 110 or ordered[:110] != earlier:
        raise ValueError("Original screen not reproduced")
    counts.update(candidates=len(pool), buckets=len(ordered))
    return counts, ordered[110:]


def entries():
    for f, ns, digest, issue in SCREEN:
        if issue is None:
            yield f.split("/")[0], f, blocks.plan(f, ns, digest)


def cases():
    return [dict(group=g, family=f, plan=p, prior=False, split="test") for g, f, p in entries()]


def proposals():
    return [(f, ns, digest) for f, ns, digest, _ in SCREEN]


def check():
    """Verify the queue and source pins independently of the live build cache."""
    text = json.dumps(proposals(), ensure_ascii=False, indent=2) + "\n"
    if sha256(text.encode()).hexdigest() != SCREEN_DIGEST:
        raise ValueError("Changed reserve selection")
    results = json.dumps(SCREEN, ensure_ascii=False, indent=2) + "\n"
    if sha256(results.encode()).hexdigest() != ELIGIBILITY_DIGEST:
        raise ValueError("Changed reserve eligibility")
    omit = first.excluded()
    used = {first.selection.bucket(f) for f, *_ in first.SCREEN}
    for f, ns, digest in proposals():
        data = (MATHLIB / (f + ".lean")).read_bytes()
        bucket = first.selection.bucket(f)
        if f in omit or bucket in used or sha256(data).hexdigest() != digest:
            raise ValueError(f"Reused bucket or changed source in {f}")
        if first.select(data.decode().splitlines()) != ns:
            raise ValueError(f"Changed first offer in {f}")
        used.add(bucket)


def screen_rows(screen):
    """Source plans including eligibility exclusions. Never run proof trials on these."""
    return [dict(group=f.split("/")[0], family=f, plan=blocks.plan(f, ns, digest),
                 prior=False, split="test") for f, ns, digest, _ in screen]


def audit(rows=None):
    """Compare source headers, observable vectors and imports independently of outcomes."""
    rows = cases() if rows is None else rows
    names = {r["family"] for r in rows}
    if not rows or len(names) != len(rows) or any(r["prior"] or r["split"] != "test" for r in rows):
        raise ValueError("Expected distinct held-out files")
    previous = ex.cases()
    dev = [c for c in previous if c["split"] != "test"]
    sources = {r["family"] for r in dev}
    used = sources.union(*(overlap.dependencies(f, raw=True) for f in sources))
    if names & used:
        raise ValueError("Reachable from a development import")

    def headers(records):
        return {(r["family"], g["line"]): g["header"] for r in records for g in r["plan"]["goals"]}

    historical = dict(dev=dev, screened=screen_rows(r[1:] for r in blocks.SCREEN),
                      first_screen=screen_rows(first.SCREEN), first=first.cases(),
                      main=[c for c in previous if c["split"] == "test"])
    panels = {key: headers(records) for key, records in historical.items()}
    panels.update(prior=overlap.prior(), bounds=overlap.bounds())
    current = headers(rows)
    statements, imports = {}, {}
    for key, earlier in panels.items():
        statements[key] = overlap.compare(earlier, current)
        if statements[key]["same_files"]:
            raise ValueError(f"Reused a previous file from {key}")
        files = {f for f, _ in earlier}
        imports[key + "_to_reserve"] = overlap.exposure(files, names)
        imports["reserve_to_" + key] = overlap.exposure(names, files)
    imports["within_reserve"] = overlap.exposure(names, names)
    return dict(files=len(names), requests=len(current)-len(names),
                groups=Counter(r["group"] for r in rows),
                statements=statements, dev_closure=ex.digest(sorted(used)),
                features={k: overlap.feature_overlap(panel, rows) for k, panel in historical.items()},
                imports=imports)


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
        if result.returncode and "uncaught exception: " not in log:
            raise RuntimeError(f"Preflight infrastructure error for {f}: {log[-200:]}")
        yield f, log if result.returncode else None


def reason(log):
    if log.split("uncaught exception: ")[-1].strip() == "Expected an equation or iff":
        return "helper relation"
    return first.reason(log)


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
        print(ex.b.dump(dict(screen=audit(screen_rows(SCREEN)), eligible=audit())), end="")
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
    ("GroupTheory/GroupAction/OfQuotient", (33, 37),
     "b414ef7b3140b76a17b50fd052bc87780b9f9a9378569bdea6683b631b5758bd", "helper type"),
    ("RingTheory/Coalgebra/Basic", (97, 102),
     "a136eb9360b3e9ef66726a68d5f8f06fd60b2c025826c28facbed4d7b2d20565", "helper type"),
    ("Dynamics/BirkhoffSum/Basic", (33, 37),
     "60583eec3435252d14f64df386758ef6164e11e28bda32e2714341538b4d20c7", None),
    ("GroupTheory/Submonoid/Inverses", (103, 107),
     "eb578ff51dc6c7c1c46ece1cc6ec818152f2b5b05755db1564cd806f5fa0d4d3", None),
    ("Order/Types/Defs", (91, 93, 96),
     "b337e1192998a0c5f839209535bed3c7c1e287d47f8ab13530c6afa2c0c8af18", None),
    ("RingTheory/MvPowerSeries/Basic", (139, 144),
     "6bebc3ad93f3e4d25760c8979f4ca0773aa9cd2a904d5bfc64265e58f464df29", None),
    ("Combinatorics/Schnirelmann", (118, 133, 144, 148, 152, 158, 163, 168),
     "314eca92e6ee0484d79deb12495e545dca7347164b9c40e32247a1e4eb7c141b", None),
    ("RingTheory/Congruence/Hom", (57, 61, 65, 68, 72),
     "207421289a2f7d23a265e2d1026c58e5b7e4f4dc0badb6e85be3c9044e23210c", "helper type"),
    ("Logic/Function/Coequalizer", (47, 50),
     "bdfb4b1c873611a979fbf9efac9a7b619dabe11cdbaf02ed61ef2e82c89eef4b", None),
    ("RingTheory/Valuation/ValuativeRel/Basic", (124, 125, 126),
     "8f753d55ac069e3b57176405eac7373638f12fef129faf1419349d45046d5c03", None),
    ("Data/Sum/Interval", (116, 120, 124, 127),
     "c7d7678d017fc34003aef60558efe0fe509342fa39d1a26d4df134d462ab06a4", None),
    ("LinearAlgebra/Alternating/Curry", (43, 48, 52, 57),
     "00446b5ce02eb1a5a2b2b5837ef4568bd4efb5c6afae953bce4360a4bd30e874", "helper type"),
    ("Order/Interval/Finset/Floor", (30, 33, 36, 39, 42, 44, 46, 48),
     "ca5d200b523c81933d25fd479abec73532d24c24f16049581b864f6a7626db18", None),
    ("RingTheory/MvPolynomial/DeterminantalIdeal", (33, 38, 43),
     "1da5a694ba00a5e99562308f125c60cd81bd9d24ada52b18777249d911ee323c", None),
    ("Algebra/Homology/ComplexShape", (104, 106),
     "d57f778f5bee6d86538debfc82c89c2d773eaec11e5bb7fc272426af4b8505ec", None),
    ("Order/Filter/FilterProduct", (79, 82),
     "53d945c33f3c93c182d78192264a58e59de6f7b61619dda1617c7fc8c196a964", None),
    ("LinearAlgebra/Complex/Determinant", (25, 31),
     "d536e26caa5d57b9ddad8d47ce7116ae3d272886bcfe3a79f0d33f6e2341cc7b", "helper type"),
    ("Algebra/FreeMonoid/Count", (34, 37),
     "45e721f042af0f0ceae3183c6220428849aa3a4d703cb037b952907399b7fa78", None),
    ("Topology/Compactness/CountablyCompact", (210, 214, 217),
     "ee0537e3bae5ab2753fe3a91b47b21663aee0b92b520256994fa163c386675b5", None),
    ("GroupTheory/Coprod/Basic", (164, 167, 170, 173),
     "fa9f49f41994e967c98996a8c3017bbe2c94af8eb4f9301f88125b329353ac89", "helper type"),
    ("Data/Sym/Sym2/Card", (32, 36, 40, 44, 48, 53, 59, 63),
     "2d1b56960a94e11e9b90cc3c64487f9ab9424fa63005073cdcd32f4acb7c9559", "target type"),
    ("Algebra/TrivSqZeroExt/Basic", (99, 103, 107),
     "a65675633755ebc8f1edad62cfa3097ec244a99a9993f6a871977d388f784b80", None),
    ("Order/Sum/Lattice", (54, 55),
     "9b905ec9badf73bb4b2f624a2a048f240a5b99c2a4e928d99d64cdc141a64d49", None),
    ("RingTheory/Int/Basic", (36, 40, 44, 56, 60),
     "f05b342a1f27d91a21de5bef53f38b686c219a636b0319aaf9458a2f7a1b484e", None),
    ("Algebra/Regular/ULift", (30, 34, 38, 42, 46, 50),
     "3845e5a176e2a1cd862273f1c7e64e70dab2b54301ae390b1e00c7392c720add", None),
    ("Data/Set/Finite/List", (30, 33, 36),
     "884785ada2cf4db06d00034a95b765f80a31d3349321ae9c49facb7262c98a85", "helper relation"),
    ("Algebra/Field/ULift", (33, 34, 35, 36),
     "3f85bc6c74bfae9839fa95b3d3da0159bd8625ff5a4d9abe1892d1fa3778c1d4", "predicate"),
    ("Combinatorics/Graph/Basic", (139, 142, 145),
     "2a06cebb7d3b605e345bdd1bf7461bd1b009316696d957855bf93fa4484a4af4", None),
    ("NumberTheory/LSeries/Basic", (77, 82, 88, 92),
     "7d8a7aaf776feaa8d04fd5e5287438ebc0fa219ebc2b0f6cbc85088967d7607d", None),
    ("RingTheory/Finiteness/Nilpotent", (42, 46, 51, 61),
     "57117e733ac00f074a06589f2b7e04f5acc084a4cd0a7d7a5cec8e5377684679", None),
    ("SetTheory/ZFC/PSet", (51, 55),
     "27983b8c83a95dba2a294842a78464d51db93e352cc06f0835c380bf1f14402f", None),
    ("Analysis/LocallyConvex/WeakOperatorTopology", (210, 213, 216, 219, 222, 229),
     "c043e035ce044626f2aeab4dc6a811b46730a70aa7fc2c688dde06c8f0bf1b39", None),
    ("Data/String/Lemmas", (22, 24, 27),
     "882c788a1e42688614543149b046509c146120477c1be1c8e943edf8da9f776c", None),
    ("LinearAlgebra/TensorProduct/Opposite", (57, 62),
     "13b1c431d6566b872a5f9890f14d6f446d0634938dcba3564eb093c6eb3341ef", "helper type"),
    ("Computability/Primrec/Basic", (190, 195, 198, 201, 205, 208),
     "bef2f170dfb37c3002973b3a715a80b4c899f85c7e5101b0db58177bdc59b642", None),
    ("Topology/OpenPartialHomeomorph/Constructions", (92, 96, 101, 106, 111),
     "bab77525e437e362cd4eb4bb66aa30d4c1aa15eba32496d23c23dd95d479a5e3", "cursor"),
    ("FieldTheory/IntermediateField/ExtendRight", (53, 57, 61),
     "2278b3d9c175fe313bf187f6ddfffa41c6421d547d3f68e5596cdc79b93f5b86", "helper type"),
    ("NumberTheory/FLT/Basic", (143, 146, 149),
     "11dd0f7720f65a6f81db1137351ee2ee21f20e2d3493e2bb90ccf9e47d7b7ba2", None),
    ("Probability/Decision/Risk/Defs", (68, 72, 76, 80, 84, 88),
     "a6a17b55e7ce46f426e2bff0a44f6a0cf63ecf36c3d863f0da0520dfec896a80", None),
    ("Algebra/Star/Free", (34, 39),
     "c7fde758bac0774adb9fc21766af47efac0dbdc56bb19e75ece4f369d19bf30a", None),
    ("Algebra/GCDMonoid/PUnit", (42, 46, 50),
     "2c199d6a3a8aa5350097c47e3b0a1e38676ed0f34f962cecaee70f72463c3041", None),
    ("SetTheory/Cardinal/UnivLE", (23, 34),
     "f80992e55c8f4d15e0a70fee8a30926bdcd91b419798578969ce2e8d936022b6", None),
    ("Computability/Language", (99, 102, 105, 108, 111),
     "745974b5f9f1088157dfebb3fda8b1ee442ec4237ee587f5a4978bfff9ed51bb", None),
    ("Topology/Compactification/StoneCech", (179, 185),
     "7f8ab87efad046a9c49cc82371a6a50880e944ab2e6108b06a373171d783af9f", "helper type"),
    ("NumberTheory/Harmonic/Defs", (26, 30),
     "09da493f443f3677d9d79298b8cfdd643951f00ac23f37c8d9fba6ccbf22d2d5", None),
    ("RingTheory/Nilpotent/Exp", (169, 173, 177, 181, 186, 193, 198),
     "7954611e6d83407fc0f7f67fc7bec68749d60629d674d5c1f46d5857b6d36a70", None),
)


if __name__ == "__main__":
    main()
