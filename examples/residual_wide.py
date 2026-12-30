"""Two panels selected by header syntax and earlier grind directives.

Pin lists and actual source digests to make selection independent of which
Mathlib modules happen to be compiled. No proof actions enter the sample.
"""
import re

if __package__:
    from . import residual_benchmark as b
else:
    import residual_benchmark as b

TASKS = ("Order/BooleanAlgebra/Basic", "Data/Finset/Union")
DIRECTIVE = re.compile(r"^(?:attribute |@)\[[^\]]*\bgrind\b")
# Panel, module, rotation offset in the original pool, sample size and source hash.
SOURCES = (
    ("extra", "Data/Nat/ModEq", 0, 32,
     "62e3729ebb5372d64ee7ffb00354c5a7b0b8db2b7f6e22ce1812dee552f91165"),
    ("extra", "Data/Int/ModEq", 1, 32,
     "d6b9234a738b0385fd6cb8e9eef3c82e417aa6a9ef6272f2a8935e043299f326"),
    ("extra", "Data/Nat/Prime/Defs", 2, 32,
     "d9b12ed44b833a11aa33eca0e0fffc5ec2d879cf903039bae0f44b7451934e9e"),
    ("extra", "Data/Int/Cast/Lemmas", 3, 20,
     "aadf0092604482b7ba777fa8da63222210edc65f3ba8d4a27e461f836d49c5cf"),
    ("extra", "Data/List/Nodup", 4, 23,
     "b975c0b9075e72bf6463c35296b88943cd9438db7b7c0ff61ac5bd1789f3b6a0"),
    ("extra", "Data/List/MinMax", 5, 21,
     "ffcd5bc7636c677fd3ad6259122c38f2d3056187c35fa38dab08fdd2b6fd7c0a"),
    ("extra", "Data/List/Lattice", 6, 18,
     "045af3cebbbc901ce93f16be11ee394e0d1b40c30495961dc4443f074930c892"),
    ("extra", "Data/Fin/VecNotation", 7, 21,
     "5c636e6d665ce3a6bd7ad3ba5c242371515aa7d1888c8466f71b7d662264cd17"),
    ("extra", "Data/Multiset/ZeroCons", 8, 32,
     "b6b4244f0f3748e48f18fb604e1c5125f6471f88753b73dbfe07ccb4ef1b324c"),
    ("extra", "Data/Set/Lattice/Indexed", 9, 32,
     "7106fe4c0db91f85f0d939c922466f614d6de28a7861b86a6c6d9030964d1d36"),
    ("extra", "Data/Finset/Lattice/Basic", 10, 32,
     "3b88ad5092c42e65554593c9be3e790ad348ee577b0d47795b8c8722903ee9c9"),
    ("extra", "Data/Finset/BooleanAlgebra", 11, 23,
     "07ff19c4d5a40361ebda65b3a2e36a33f99d61729a36956a5bd82c2de05259b8"),
    ("extra", "Order/BooleanAlgebra/Basic", 12, 32,
     "7605dd4ac754cf486588e7774abfec4b88ba64bf8726280a9086d9ceb5d4f7a0"),
    ("extra", "Order/Hom/CompleteLattice", 13, 16,
     "395d1611fc233e70ae3915c1133c0ebb1c251251bb178dec93612e35bfaa57c9"),
    ("extra", "Algebra/Order/Field/Basic", 14, 32,
     "fabd3062223bbdcd4efae38a4a586f88241f67da533e79ee06c56ba507c27b2d"),
    ("extra", "Algebra/Order/Group/Unbundled/Basic", 15, 32,
     "6d3ea5dfd2f7de7898e63bad5f7cea45c30f66a41f5766ded6bb694bbf5bf18d"),
    ("extra", "Algebra/Order/Floor/Semiring", 16, 32,
     "7c0fa92ce68350dc4e97bac5ba8cadc3d2c4da70f36eb6c42d5647176d587f68"),
    ("extra", "Basic/Rel", 17, 32,
     "383ab3e5b8b3624506146f01278f86ca4b9071521cd1995f72f50bfd9b9fa49a"),
    ("direct", "Logic/Equiv/Prod", 0, 20,
     "2b5201c4bd688fe4618c1c73ad478ac48003561a66885ce6a519b85b94a64eda"),
    ("direct", "Data/Finsupp/Defs", 2, 30,
     "1b460af59962887bd25376aa5b85530e95816fb5936504f50166957b19d09962"),
    ("direct", "Order/Disjoint", 3, 55,
     "f014cfc1b5d1724363db5662d694146ba66ce27949fd3d79c4b666bb9f90598b"),
    ("direct", "Data/List/Sort", 6, 45,
     "4519491473dacdf7b1816ada028717440f48a92abc38ff6b9c06d73b708c78e2"),
    ("direct", "Algebra/Polynomial/Degree/Defs", 11, 55,
     "3a7f766a3778c5f4e242c9af0c434dd4756ec85f83b3d5db3f41ae35f917eaaa"),
    ("direct", "Algebra/GroupWithZero/Units/Basic", 12, 55,
     "b45738e73039cfad07d9c6bd64928cfb1b0d8ea493893b1772c8d61cd4027a94"),
    ("direct", "Algebra/Star/SelfAdjoint", 13, 43,
     "17e9eface996703b4e474760db94f1c730379e99a6447b1c76295439b7aef4b7"),
    ("direct", "Data/Finset/Defs", 14, 38,
     "b4285f8ddcd64480c7a6da74e4ff9f649fc230af9a040d9b8cdeb706b4786c1f"),
    ("direct", "Data/Finset/Lattice/Lemmas", 15, 14,
     "d3ead4b87cff5c7dc0782f9e298634235683c3e1563f996d1206ae9946c8a883"),
    ("direct", "Algebra/Star/Basic", 18, 21,
     "d33b37acffbecaa40f4a808dd2245460891defa01cf7bfbd44806bf95d5455f7"),
    ("direct", "Order/Interval/Set/Defs", 19, 11,
     "11e684142a37b40f8e815841e042247a0ca2dab41b20d8be50fa9d6e28f43293"),
    ("direct", "Data/Part", 20, 55,
     "f4e9ba7470c3871ff4c4c8f34a7705455521fceee25d844692ef9d38313f9590"),
    ("direct", "Data/Finset/Prod", 22, 45,
     "13c8756add2710072abee567b38e3447ddb798a2cdac3c9e67a72ac896feec92"),
    ("direct", "Data/Nat/Choose/Basic", 23, 35,
     "93491194090f09347942fee620591489c7c1ee40b861f85df0ca1e85fa24bb93"),
    ("direct", "Data/Finset/Union", 24, 15,
     "c04fb62156e4dc19aad54581567315d94c75cb5aad8517c938390812aad32a4e"),
)


def short(text):
    return (len(text) <= 110 and " where " not in text
            and all(text.count(a) == text.count(b) for a, b in ("{}", "()", "[]")))


def configs():
    for split, family, first, size, digest in SOURCES:
        path = b.sources.MATHLIB / (family + ".lean")
        b.require(b.sha(path) == digest, f"Source changed in {family}")
        lines = path.read_text().splitlines()
        goals = [g for g in b.sources.eligible(lines) if short(g["header"])]
        if split == "extra":
            goals = [g for g in goals if any(t in g["header"] for t in ("(h", "→", "¬", "↔"))]
            limit = 32
        else:
            marks = [i for i, s in enumerate(lines, 1) if DIRECTIVE.match(s)]
            b.require(len(marks) >= 5 and len(lines) <= 900, f"Changed grind directives in {family}")
            goals = [g for g in goals if g["line"] > marks[0]]
            limit = 55
        b.require(min(len(goals), limit) == size, f"Changed selection in {family}")
        goals = b.sources.spaced(goals, size)
        yield dict(split=split, family=family, source="Mathlib." + family.replace("/", "."),
                   sha256=digest, cap=200000, suppliedProof="", unfoldKey=None, predicates=[],
                   tasks=family in TASKS, repeats=4,
                   goals=[dict(g, offset=first+i) for i, g in enumerate(goals)])
