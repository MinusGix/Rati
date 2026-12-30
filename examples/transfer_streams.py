"""Chronological Mathlib requests for MinedBoundsCore.

Run `python3 -B examples/transfer_streams.py` at the repo root for the manifest.
Each prefix is fixed for the entire block. Extract ordinary named theorems
and lemmas only. No inserted duals, renamings, aliases or shuffled requests.

This is a purposive sample. We screened theorem types in 3,035 cached Mathlib
modules for local role triples, then selected windows around named source
roles. We checked candidate establishment and exact request types before
measuring search on later requests. No sampling by later costs or outcomes.
Metadata includes those preflight results for audit only. Give the prover
only the prefix and one anonymous request at a time.
"""
from dataclasses import dataclass
import re

if __package__:
    from . import mixed_demand as mixed
else:
    import mixed_demand as mixed

b = mixed.b


@dataclass(frozen=True)
class Window:
    group: str
    family: str
    namespace: str
    cut: int     # Last line of prefix, inclusive.
    stop: int    # Last line eligible to start a request, inclusive.
    count: int
    sha256: str


WINDOWS = {
    "multiset": Window("collections", "Data/Multiset/UnionInter", "Multiset.", 144, 236, 19,
        "ef5054393c96f94f53aa03525d53c6dc2ae94de005d042baf2b994cf0e6f81d0"),
    "euclid": Window("divisibility", "Algebra/EuclideanDomain/Basic", "EuclideanDomain.", 274, 314, 4,
        "ba7e36c3ea97e2a485b0249c8adfdcaec7219d8cce0b580d0b5a08377f3bcd66"),
    "linear": Window("order", "Order/Defs/LinearOrder", "", 169, 205, 12,
        "25744c3dd45882124c46baf95367729fa1cf4bc9f7e6bb43ec4d5c99bb5f96e6"),
    "cau": Window("sequences", "Algebra/Order/CauSeq/Basic", "CauSeq.", 867, 873, 2,
        "1bdb94ca083c60083def8b88148692209120eacbd57724228591c1b6e378f2d9"),
    "monoid": Window("divisibility", "Algebra/GCDMonoid/Basic", "", 784, 915, 26,
        "f46c02c3dbc17b56cc208a8278a578f89cec1a5eaa0e9a4496e74557311a144d"),
    "list": Window("collections", "Data/List/Lattice", "List.", 140, 169, 7,
        "045af3cebbbc901ce93f16be11ee394e0d1b40c30495961dc4443f074930c892"),
    "finset": Window("collections", "Data/Finset/Lattice/Basic", "Finset.", 195, 268, 27,
        "3b88ad5092c42e65554593c9be3e790ad348ee577b0d47795b8c8722903ee9c9"),
    "set": Window("collections", "Data/Set/Basic", "Set.", 805, 920, 36,
        "5d61e1e40f1209ddcf671fe83893caf994ffc313e0085f1d3de47538964fb78d"),
    "lattice": Window("order", "Order/Defs/Lattice", "", 244, 274, 8,
        "ce1d4b791f0ceebb3f2d89d0e71d31f9dd0a81dfb6e36c5b3afa3e646f538581"),
    "bool": Window("boolean", "Data/Bool/Basic", "Bool.", 176, 214, 11,
        "ef5d16088cda817c0fbfa74e2d6b0ef58156f55854f87964c488724641146b5e"),
    "ae": Window("measurable", "MeasureTheory/Function/AEEqFun", "MeasureTheory.AEEqFun.", 604, 624, 3,
        "731c7404a4c5d9a585f454531dc50b64915e14426a9f0c86b8e8ac6a1d7e97b7"),
    "filter": Window("filters", "Order/Filter/Prod", "Filter.", 146, 210, 14,
        "1b3a22d87796fca2031cee4905ac50931cf9180399b0a2eb8321c044b234af39"),
    "cardinal": Window("cardinal", "SetTheory/Cardinal/Arithmetic", "Cardinal.", 169, 235, 3,
        "75e0cb57090b4fc72a9647650910c4940dfb3e15330914de2bd0f7b77f2bfbc0"),
}

# Candidate order is the discoverer's Name.quickLt ordering. Each line
# gives (operation, role-2 theorem). All candidates within a file share
# one relation. Preflight reports below never enter the request stream.
CANDIDATES = {
    "multiset": (
        ("Inter.inter", "Multiset.le_inter"),
        ("Union.union", "Multiset.union_le"),
    ),
    "euclid": (
        ("EuclideanDomain.lcm", "EuclideanDomain.lcm_dvd"),
        ("EuclideanDomain.gcd", "EuclideanDomain.dvd_gcd"),
    ),
    "linear": (
        ("Min.min", "le_min"),
        ("Max.max", "max_le"),
    ),
    "cau": (
        ("Min.min", "CauSeq.le_inf"),
        ("Max.max", "CauSeq.sup_le"),
    ),
    "monoid": (
        ("GCDMonoid.lcm", "lcm_dvd"),
        ("GCDMonoid.gcd", "GCDMonoid.dvd_gcd"),
    ),
    "list": (
        ("Inter.inter", "List.subset_inter"),
    ),
    "finset": (
        ("Max.max", "Finset.union_subset"),
        ("Min.min", "Finset.subset_inter"),
    ),
    "set": (
        ("Max.max", "Set.union_subset"),
        ("Min.min", "Set.subset_inter"),
    ),
    "lattice": (
        ("Min.min", "le_inf"),
        ("SemilatticeInf.inf", "SemilatticeInf.le_inf"),
        ("Max.max", "sup_le"),
        ("Lattice.inf", "Lattice.le_inf"),
    ),
    "bool": (
        ("Bool.or", "Bool.or_le"),
        ("Bool.and", "Bool.le_and"),
    ),
    "ae": (
        ("Max.max", "MeasureTheory.AEEqFun.sup_le"),
    ),
    "filter": (
        ("SProd.sprod", "Filter.Tendsto.prodMk"),
    ),
    "cardinal": (
        ("HMul.hMul", "Cardinal.mul_le_of_le"),
    ),
}

# Exclude the very equivalences being proposed. Cardinal 223 independently
# failed to elaborate as a predicate (unresolved universe in a Nat cast).
EXCLUDED = {"multiset": (145, 146), "euclid": (276,), "set": (806,), "cardinal": (223,)}
RELATION = {"euclid": "Dvd.dvd", "monoid": "Dvd.dvd", "list": "HasSubset.Subset",
            "filter": "Filter.Tendsto"}
FAILED_ALL = {"euclid", "monoid", "filter", "cardinal"}

# Exposure at the file level. Only the listed lines overlap this sample.
# Previous mixed-demand purchases used different goals in finset and lattice.
OTHER = {
    "linear": (["residual_challenge"], [204]),
    "list": (["residual_wide"], [141, 159]),
    "finset": (["bundle_search", "mined_bounds", "residual_wide"], [217, 219]),
    "set": (["bundle_search", "mined_bounds", "proof_benchmark"], [846]),
    "lattice": (["bundle_search", "join_hints", "mined_bounds", "residual_challenge"], []),
    "bool": (["proof_benchmark"], [183, 200]),
}

# Known prefix equivalents by zero-based candidate index. Lean checked the
# application of each declaration to the proposed body, allowing reordered
# binders or typeclass specialization. "same_type" compares the entire types
# by definitional equality. Simp registration alone does not imply matching.
# This is a partial inventory, especially for imports.
INF = ("le_inf_iff", True,
       "∀ {α : Type u} [inst : SemilatticeInf α] {c a b : α}, c ≤ min a b ↔ c ≤ a ∧ c ≤ b")
SUP = ("sup_le_iff", True,
       "∀ {α : Type u} [inst : SemilatticeSup α] {a b c : α}, max a b ≤ c ↔ a ≤ c ∧ b ≤ c")
MIN = ("le_min_iff", False,
       "∀ {α : Type u_1} [inst : LinearOrder α] {a b c : α}, c ≤ min a b ↔ c ≤ a ∧ c ≤ b")
MAX = ("max_le_iff", False,
       "∀ {α : Type u_1} [inst : LinearOrder α] {a b c : α}, max a b ≤ c ↔ a ≤ c ∧ b ≤ c")
GCD = "∀ {α : Type u_1} [inst : CommMonoidWithZero α] [inst_1 : GCDMonoid α] "
LOCAL = {
    "lattice": [(0, True, INF), (1, True, INF), (2, True, SUP), (3, False, INF)],
    "linear": [(0, True, MIN), (1, True, MAX)],
    "monoid": [
        (0, False, ("lcm_dvd_iff", False, GCD + "{a b c : α}, lcm a b ∣ c ↔ a ∣ c ∧ b ∣ c")),
        (1, False, ("dvd_gcd_iff", False, GCD + "(a b c : α), a ∣ gcd b c ↔ a ∣ b ∧ a ∣ c")),
    ],
    "set": [(0, True, ("Set.union_subset_iff", False,
                       "∀ {α : Type u} {s t u : Set α}, s ∪ t ⊆ u ↔ s ⊆ u ∧ t ⊆ u"))],
}
IMPORTED = {"finset": (SUP, INF), "set": (SUP, INF), "multiset": (INF, SUP), "bool": (MAX, MIN)}

# An attribute on the preceding line must never consume another theorem.
DECL = re.compile(r"^(?:@\[[^\n]*?\] )?(?:protected )?(?:theorem|lemma) (\S+)( .*?) :=", re.S)


def _block(key):
    w = WINDOWS[key]
    path = b.sources.MATHLIB / (w.family + ".lean")
    b.require(b.sha(path) == w.sha256, f"Source changed in {w.family}")
    lines = path.read_text().splitlines()
    numbers, items = [], []
    for i in range(w.cut + 1, w.stop + 1):
        if i in EXCLUDED.get(key, ()):
            continue
        match = DECL.match("\n".join(lines[i-1:i+6]))
        if match:
            name, header = match.groups()
            numbers.append(i)
            items.append((w.namespace + name, header))
    b.require(len(items) == len({name for name, _ in items}) == w.count,
              f"Unexpected or duplicated declaration in {w.family}")
    return lines, numbers, items


def streams():
    for key in WINDOWS:
        yield key, _block(key)[2]


def files(key, items):
    """Build the four replay artifacts in mixed_demand format."""
    w = WINDOWS[key]
    lines, _, expected = _block(key)
    b.require(items == expected, f"Altered requests for {key}")
    commands = [dict(header=h, predicate=mixed.bundle.source_reuse.signature(h, infer=True))
                for _, h in items]
    data = {"prefix.lean": "\n".join(lines[:w.cut]) + "\n" + mixed.MARKER,
            "check.lean": "\n".join(lines) + "\n" + mixed.MARKER,
            "requests.jsonl": "".join(map(b.dump, commands)),
            "names.json": b.dump([name for name, _ in items])}
    return data, ["Mathlib." + w.family.replace("/", "."), w.cut+1, len(lines)+1]


def metadata():
    """Describe the sample, scope and preflight. Indices are zero-based except source lines."""
    result = {}
    for key, w in WINDOWS.items():
        ops, sources = zip(*CANDIDATES[key])
        n = len(ops)
        established = [key not in FAILED_ALL] * n
        other, overlaps = OTHER.get(key, ([], []))
        existing = [dict(index=i, name=name, simp=simp, type=ty, local=True, same_type=same)
                    for i, same, (name, simp, ty) in LOCAL.get(key, ())]
        existing.extend(dict(index=i, name=name, simp=simp, type=ty, local=False, same_type=False)
                        for i, (name, simp, ty) in enumerate(IMPORTED.get(key, ())))
        result[key] = dict(
            group=w.group, family=w.family, sha256=w.sha256, cut=w.cut, stop=w.stop,
            lines=_block(key)[1], excluded=list(EXCLUDED.get(key, ())),
            ops=list(ops), sources=list(sources), relations=[RELATION.get(key, "LE.le")] * n,
            notation=["Min.min", "Max.max"] if key == "lattice" else list(ops),
            le_antisymm_iff=key != "list", established=established, existing=existing,
            proposals=n, accepted=sum(established), rejected=n - sum(established),
            prior_purchase=key in ("lattice", "finset"),
            prior_other=list(other), prior_lines=list(overlaps))
    return result


if __name__ == "__main__":
    print(b.dump(metadata()), end="")
