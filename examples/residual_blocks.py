"""Pinned Mathlib blocks for a decision after simplification.

    python3 -B examples/residual_blocks.py

One JSON record per file. The split and order are fixed. Each block supplies a
helper and the next six to eight theorem statements, all on a single snapshot
from immediately before the helper. Selection used statements and helper
source, without replaying candidate tactics. Files are disjoint across splits,
but Mathlib imports and mathematical themes can overlap.
"""
import json

if __package__:
    from . import reuse_transfer
else:
    import reuse_transfer

MATHLIB = reuse_transfer.MATHLIB

# Split, file, definition to unfold, helper then target lines, source SHA-256.
BLOCKS = (
    ("train", "Data/Finset/Erase", "Finset.erase", (56, 59, 62, 64, 67, 71, 74, 78, 81),
     "a0b4348076f89cf2de80abe639609dfc45c8227c220d923281daec203cc39775"),
    ("train", "Data/Finset/Sort", "Finset.sort", (45, 49, 53, 57, 61, 65, 69),
     "7406405adb644f84405b1bbbf7ec3c8cedf9a61901e0c8e0a75d5de701cb6eeb"),
    ("train", "Data/Multiset/Dedup", "Multiset.dedup", (41, 45, 49, 52, 55, 58, 61, 65, 69),
     "defd60db41c74ef81873eaf0367ccbf82d0e14eae3a183ecfcb9226c2d1ca838"),
    ("train", "Data/Multiset/Bind", "Multiset.bind", (117, 122, 126, 129, 132, 135, 138, 141, 147),
     "f265cc697f05a215d6d519c93351aaebf6627c85a719156c228ec06b0c079e34"),
    ("train", "Data/List/GetD", "List.getI", (97, 101, 105, 108, 111, 114, 117, 120),
     "c5774f8c07be57e7bbc6681dbaeff36884e5172ecfb2d28052fff0bc81a319b1"),
    ("train", "Algebra/Group/Indicator", "Set.mulIndicator", (151, 155, 160, 165, 170, 175, 179),
     "81acaba3ac1ad1fb036505a505348e3dac5be9aa9c9bdfc0defce2a797322128"),
    ("train", "Order/Concept", "upperPolar", (78, 81, 85, 89, 93, 97, 101, 106, 111),
     "865d16e9b24e89dee0ebe674af1c2edf14d0f2ef3acd5fafd79196613e1fa976"),
    ("train", "Data/List/Zip", "List.revzip", (112, 116, 120, 124, 127, 131, 133),
     "cd236c5d6690e60733216fda3898e048baa297f544b894795d73b1dd00199aca"),
    ("train", "Algebra/Order/Kleene", "KStar.kstar", (172, 175, 178, 181, 184, 187, 189, 191, 194),
     "a95b5dd0be519045c81fc437e0c7a46d4e3f5057d733cb29fb77b488dd848c5a"),
    ("val", "Data/Finset/Sum", "Finset.disjSum", (65, 69, 73, 77, 79, 82, 85, 88, 92),
     "0f383b603d87d7cdad80e1e86de933f4158edcaa85883521fa8a8fb369673b5b"),
    ("val", "Data/Multiset/Count", "Multiset.count", (128, 133, 137, 141, 144, 148, 151, 154, 158),
     "18879839610265af9b95a178a5f3859d7433c93a8ac076aa6aabbb4e7e09442e"),
    ("val", "Data/Option/NAry", "Option.map₂", (49, 54, 56, 59, 62, 65, 69, 72, 77),
     "96321c27cdd80162d4cdb3ff5dd5d5a0c2b5548e03cb390133102923d039404e"),
    ("val", "Order/SymmDiff", "symmDiff", (113, 116, 119, 122, 126, 130, 134, 138, 142),
     "113b75365febda67d77b1d0036b55187881e6968d038be90448054c813f23e28"),
    ("val", "Algebra/Group/Prod", "MonoidHom.fst", (364, 368, 372, 376, 380, 384, 388, 392, 396),
     "bcea2bd325f7a19fd506ee4b27853dc40832a1532c2991afd751076e4b63610f"),
    ("test", "Data/Finset/Insert", "Finset.cons", (247, 250, 253, 257, 260, 263, 267, 271, 276),
     "1e465087981ff376291ee28e7e060a36d143502b255773fb2afce914c41b22b5"),
    ("test", "Data/Multiset/MapFold", "Multiset.map", (100, 104, 108, 112, 115, 118, 128, 144, 149),
     "3faa14aa22e84663317e4e6698a7c53abb07bc5e99c56d1f591d20fe022e52c2"),
    ("test", "Data/List/ReduceOption", "List.reduceOption", (26, 31, 35, 39, 46, 51, 55, 64, 80),
     "4c5b9cb97cc700d976032607ce5a28ac0dfb7736532df47058fc7a07f34ea8c2"),
    ("test", "Data/Set/Sups", "HasSups.sups", (75, 77, 80, 83, 86, 89, 92, 95, 99),
     "a5e2dc019b2c84bf96cce0d648bb0c3bd9f0da535f24a007d912a727c8ea2e0d"),
    ("test", "Order/WithBot", "WithBot.map", (131, 135, 140, 144, 148, 152, 157, 163),
     "63a3e15a9d9316a8e2724b434e1ac9523209e22253e16802ac43271636cef86b"),
    ("test", "Algebra/Order/ToIntervalMod", "toIcoMod", (711, 715, 720, 724, 728, 732, 735, 738),
     "c39579716066ee90a5e8a44d275f5f8a9fa6ee1eeb1fe3e17e3a611da19bca4d"),
    ("test", "Algebra/Ring/BooleanRing", "ofBoolRing", (441, 445, 449, 453, 457, 461, 465, 470, 474),
     "aaa985f26cdd14de9ee7ac15a6417d915ade047a8f8fa075e846686e13e67fdc"),
)

# Lean starts this command at a multiline doc comment before the theorem line.
DOC_STARTS = {("Data/Option/NAry", 49): 47}


def entries():
    """Yield (split, family, SourceReuse plan) in frozen file order."""
    for split, family, key, lines, digest in BLOCKS:
        plan = reuse_transfer.plan(family, key, lines, digest)
        for goal in plan["goals"]:
            goal["start"] = DOC_STARTS.get((family, goal["line"]), goal["start"])
        yield split, family, plan


def manifest():
    for split, family, plan in entries():
        yield dict(split=split, family=family, plan=plan)


if __name__ == "__main__":
    for record in manifest():
        print(json.dumps(record, ensure_ascii=False))
