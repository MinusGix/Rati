"""Pinned one-helper blocks for measuring the value of a supplied lemma.

Each plan has a helper (offset zero) followed by ordinary Mathlib statements
in source order. Replay them all from immediately before the first declaration.
No proof of a later statement enters the plan. Preflight never runs a target
proof method. Run acquisition_selection.py to audit the screen and exclusions.

Groups are assigned by the principal mathematical operation or structure in
each file's block before measuring any target. They keep analogous rewrites,
duals and common definitions together even across module directories. For
example, the List and Multiset antidiagonals belong to FiniteCollections and
the two opposite-substructure APIs belong to Opposites. The groups describe
mathematical topics. Their underlying Mathlib imports can overlap.
Keep groups containing an anchor on the training side for fresh-group tests.
"""
from hashlib import sha256
import json
import re

if __package__:
    from . import residual_blocks, source_reuse as src
else:
    import residual_blocks
    import source_reuse as src

MATHLIB = residual_blocks.MATHLIB
INTRO = re.compile(r"^(?:@\[[^\]]+\] +)*(?:theorem|lemma) ([\w']+) ")
RELATION = re.compile(r" (?:=|↔) ")


def declaration(lines, n):
    """Conservative source boundaries. Lean independently verifies each cursor and type."""
    line = lines[n-1]
    m = INTRO.match(line)
    if not m:
        raise ValueError("Expected a top-level declaration")
    start = n
    while start > 1:
        prev = lines[start-2]
        if prev.startswith("@[") and prev.endswith("]"):
            start -= 1
        elif prev.startswith("/--") and prev.endswith("-/"):
            start -= 1
        else:
            break
    if start > 1 and lines[start-2].endswith((" in", "-/", "-/]")):
        raise ValueError("Unsupported command boundary")
    rest = [line[m.end()-1:]]
    for cont in lines[n:n+4]:
        if not cont.startswith(" "):
            break
        rest.append(cont)
    header, boundary, _ = "\n".join(rest).partition(" :=")
    if (not boundary or any(t in header for t in ("--", "/-", " by ", " where", " let ", " have "))
            or any(header.count(a) != header.count(b) for a, b in ("{}", "[]", "()"))):
        raise ValueError("Unsupported signature")
    src.signature(header, infer=True)
    return dict(start=start, line=n, target=m[1], header=header)


def adjacent(lines, left, right):
    return all(not s or s.startswith((" ", "--")) for s in lines[left["line"]:right["start"]-1])


def plan(family, numbers, digest):
    data = (MATHLIB / (family + ".lean")).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Source changed for {family}")
    lines = data.decode().splitlines()
    gs = [dict(declaration(lines, n), offset=i) for i, n in enumerate(numbers)]
    if any(not adjacent(lines, a, b) for a, b in zip(gs, gs[1:])):
        raise ValueError(f"Unexpected intervening command in {family}")
    command = "\n".join(lines[numbers[0]-1:gs[1]["start"]-1])
    first = INTRO.match(command)
    prefix = command[:first.end() - 1] + gs[0]["header"] + " :="
    if not command.startswith(prefix):
        raise ValueError(f"Helper boundary changed in {family}")
    proof = command[len(prefix):].rstrip()
    return dict(source="Mathlib." + family.replace("/", "."), sha256=digest, unfoldKey=None,
                goals=gs, predicates=[src.signature(g["header"], infer=True) for g in gs],
                suppliedProof=proof, repeats=1, cap=src.CAP)


# The prior residual experiment's 21 reuse blocks are anchors. This map does
# not inherit its training/validation/test labels.
ANCHOR_GROUPS = {
    "Data/Finset/Erase": "FiniteCollections",
    "Data/Finset/Sort": "FiniteCollections",
    "Data/Finset/Sum": "FiniteCollections",
    "Data/Finset/Insert": "FiniteCollections",
    "Data/Multiset/Dedup": "FiniteCollections",
    "Data/Multiset/Bind": "FiniteCollections",
    "Data/Multiset/Count": "FiniteCollections",
    "Data/Multiset/MapFold": "FiniteCollections",
    "Data/List/GetD": "FiniteCollections",
    "Data/List/Zip": "FiniteCollections",
    "Data/List/ReduceOption": "FiniteCollections",
    "Algebra/Group/Indicator": "Indicator",
    "Order/Concept": "Polars",
    "Algebra/Order/Kleene": "Kleene",
    "Data/Option/NAry": "Option",
    "Order/SymmDiff": "SymmDiff",
    "Algebra/Group/Prod": "ProductMaps",
    "Data/Set/Sups": "PointwiseSets",
    "Order/WithBot": "WithTop",
    "Algebra/Order/ToIntervalMod": "ModularInterval",
    "Algebra/Ring/BooleanRing": "BooleanRing",
}


def anchors():
    """Reuse the existing statements, helper source and cap without free unfolding."""
    for _, family, p in residual_blocks.entries():
        cfg = {k: v for k, v in p.items() if k != "routes"}
        yield ANCHOR_GROUPS[family], family, dict(cfg, unfoldKey=None, repeats=1)


def entries():
    """Yield (group, module path, SourceReuse plan) only for eligible fresh blocks."""
    for group, family, numbers, digest, issue in SCREEN:
        if issue is None:
            yield group, family, plan(family, numbers, digest)


# Principal group, module, consecutive declaration lines, source SHA-256 and
# preflight exclusion (None for an eligible block). Do not replace rejected
# helpers with other candidates in the same file.
SCREEN = (
    ("Spectrum", "Algebra/Algebra/Spectrum/Basic", (204, 207, 218, 221, 224, 227, 230, 233, 236),
     "bf74584b1491c142077461b3880767c461a3cb53687ab7f7354ca510e56a34bc", None),
    ("BigOperators", "Algebra/BigOperators/Expect", (124, 126, 128, 131, 134, 138, 142, 146, 149),
     "7da93d47e35c14bfcebdd9a4e2d734912b98c44d775e48b49b32d890cffbf74d", None),
    ("BigOperators", "Algebra/BigOperators/Group/Multiset/Defs", (57, 60, 65, 69, 73, 77, 81, 85, 89),
     "c72a964c621da1f2d32cf6633ef488887c4754786e3c6640c4f012a5f938ed0e", None),
    ("BigOperators", "Algebra/BigOperators/Intervals", (49, 55, 60, 65, 73, 78, 83, 88, 93),
     "30b554ca35ff7c622100253d3bca5b0f2d0707a60e04eb3e689c6e33a9faa764", None),
    ("Frobenius", "Algebra/CharP/Frobenius", (40, 43, 46, 50, 53, 57, 60, 64, 68),
     "4c3c522955a60fcd52045aab9f010a55660170fbdc70aa80518cf392084a7f14", None),
    ("DirectSum", "Algebra/DirectSum/Decomposition", (163, 167, 171, 175, 180, 185, 189),
     "876a2605c2e75e0334c2e0dad85afeb15f3797f3eed834b2d38f243987a6c2c1", "target type"),
    ("Units", "Algebra/Divisibility/Units", (122, 125, 128, 131, 134, 138),
     "ba49d9556485cf4b1dbed55a2a9a57ff55e501c2dd997d728f384b1cb7004b43", None),
    ("EuclideanDivision", "Algebra/EuclideanDomain/Defs", (127, 130, 133, 137, 141, 144, 149, 151, 156),
     "4ae636387c099b7b0165c58eb6e48e7dad3cd9142bbc2667c8af7394d5455878", None),
    ("Field", "Algebra/Field/Basic", (32, 34, 36, 38, 41, 45, 49, 53, 56),
     "f00868c1578e139ee97af0c5aa5f099e41f63fc5bed48ea3e83bc20582e71aea", None),
    ("Finsupp", "Algebra/FreeAbelianGroup/Finsupp", (107, 111, 116, 120, 124, 128, 134),
     "da1e5724fcef80b7923333a1df5e8570d6eed7bb0fff41d404839a837337edb9", None),
    ("GCD", "Algebra/GCDMonoid/Multiset", (123, 127, 131, 135, 138, 142, 145, 149, 152),
     "2c9dcac79d7e95903e14d498a3e39211ba33dd1451b2f5176fc950dcd68613ba", None),
    ("Group", "Algebra/Group/Defs", (62, 66, 69, 73, 77, 81, 85, 89),
     "2862e96c66aea952864a5016bb106ca4cf043000a8915d89e24623132e12fb6c", None),
    ("Parity", "Algebra/Group/Int/Even", (53, 55, 58, 60, 62, 64, 69, 72, 75),
     "ba33bd6aad37aaa8cab70f440aabe4e14d93182cf999ab814a33709eab0f3355", None),
    ("Group", "Algebra/Group/Shrink", (34, 38, 43, 48, 53, 57, 62, 67, 72),
     "a707866f23f0e3b4bd97413fb98738b5007abd85cd448605b77b02b0626c618f", None),
    ("Opposites", "Algebra/Group/Subgroup/MulOppositeLemmas", (39, 42, 45, 48, 51, 54, 57, 60, 63),
     "a499bc8e27b0a58f3528519e9db15f36ed39f614f7073c5b71c3bcd60956f28c", None),
    ("Opposites", "Algebra/Group/Subsemigroup/MulOpposite", (93, 96, 99, 102, 105, 108, 111, 114, 117),
     "9f246c46f6f169c764c9541889d5d039e7eb398715ff8c9e768b6021b8b8740e", None),
    ("Homomorphisms", "Algebra/GroupWithZero/Hom", (180, 182, 184, 187, 191, 196, 199, 202, 204),
     "181e68fa3ae6299b0400f280c4e0366daf5ee3de9781019672485212792b52d3", None),
    ("Submodule", "Algebra/Module/Submodule/Bilinear", (82, 89, 96, 100, 104, 108, 116, 126, 131),
     "b64f8744e467f808fe93342a4dc8ac3565fa1352f6a80204b0609b1638f71975", "helper type"),
    ("Submodule", "Algebra/Module/Submodule/Ker", (62, 66, 70, 73, 76, 80, 83, 87, 90),
     "505a6af04e7800d1be0591b20f8e3a46757decbeb0429e7814ae8cd11c506604", "target type"),
    ("Submodule", "Algebra/Module/Submodule/Lattice", (212, 216, 220, 229, 233, 237, 241, 245, 249),
     "3aab2f669daaca4bcc4138f68b8fe4d5e39b462dce092b1f17aceb6e82ad4e90", None),
    ("Submodule", "Algebra/Module/Submodule/RestrictScalars", (153, 158, 163, 168, 173, 178, 183, 188),
     "1cc405b7e88f71bf697595ba546b65013f0a34cdeb7c37b5a944ee53d5a7265b", None),
    ("MonoidAlgebra", "Algebra/MonoidAlgebra/Division", (141, 149, 157, 160, 169, 173),
     "dcff34a08959c8dd877e9598fb77dbc0057c51ed25bbf89f5a242a606dc0170f", None),
    ("MvPolynomial", "Algebra/MvPolynomial/Monad", (178, 182, 185, 189, 194, 197, 201, 206, 210),
     "d783f0ef9d12d55d0303c4df328e0d335e349410786de317a86e248459aaeb60", None),
    ("MvPolynomial", "Algebra/MvPolynomial/PDeriv", (96, 99, 102, 106, 109, 113, 117, 120, 135),
     "82e29c5f5b71b40f91065fdf086337199b4563091a625d3abce54d22e3e5d264", None),
    ("MvPolynomial", "Algebra/MvPolynomial/Variables", (127, 131, 135, 139, 142, 145, 148, 153, 158),
     "1f77940a9c200e86588a36aa11490f6b065c87f87cee27ca7cb2910009c673e9", None),
    ("Indicator", "Algebra/Notation/Indicator", (139, 143, 149, 157, 163, 168, 172, 176),
     "4e95f3afce5088e60dc0d59a7d4c067df3d41223f904192e1481b072f533e42d", None),
    ("Pi", "Algebra/Notation/Pi/Basic", (46, 49, 54, 60, 64, 69, 78, 83, 88),
     "1adf9b2832408795b836320671b53dbff298a6ae24b14e953ba9342bc9e7e1e3", None),
    ("Indicator", "Algebra/Notation/Support", (44, 47, 50, 54, 58, 62, 67, 72, 77),
     "9c937e210e4070a5990b59536e0aed50da12d2be1bcc756143a878a75537a757", None),
    ("Opposites", "Algebra/Opposites", (205, 207, 209, 211, 213, 215, 217, 219, 221),
     "1225fc2c4006a1bf8aa7b301a1392ef9dd26324487c63a5d7675bf4ba7bd80c1", None),
    ("Intervals", "Algebra/Order/Interval/Finset/Basic", (31, 36, 41, 46, 51, 56, 61, 66),
     "7af9eb7e476d5600d16e713f66aeb886d10c36e30df7d62680accc82eb4c1526", "helper type"),
    ("Archimedean", "Algebra/Order/Ring/Archimedean", (200, 203, 206, 211, 216, 220, 224, 229, 234),
     "1c8fe296870d00b5edd644379adb9200f199de9e9baf83bb9a005a1f3b011225", "helper type"),
    ("WithTop", "Algebra/Order/Ring/WithTop", (193, 196, 199, 203, 206, 209, 210, 213),
     "f64e03f0a82611474076cb452966327e809a2d074ec782bb744993fd6e17ce04", None),
    ("Rounding", "Algebra/Order/Round", (101, 106, 110, 116, 120, 124, 129, 133, 138),
     "f03bf96043d1aed08ad462f565e9841b8513f99d1ce702b607fba3554b9df569", "helper type"),
    ("Polynomial", "Algebra/Polynomial/Expand", (54, 58, 62, 65, 70, 74, 77, 82, 86),
     "4d16f9d37f3f25c91b14b4bde27c502ecf0b7d429f5b4c08a7d0234003613328", None),
    ("Polynomial", "Algebra/Polynomial/HasseDeriv", (87, 90, 96, 101, 105, 117, 121, 124, 129),
     "db4c8261d7487050957e7362f453daeb5b96e3befd96a5f37806031b41e0f28d", None),
    ("Polynomial", "Algebra/Polynomial/Inductions", (40, 43, 47, 51, 53, 56, 59, 62, 67),
     "b470cff61abf30f6960a231fa426466f2fd95be94846c17c65a483ff39c0018b", None),
    ("Polynomial", "Algebra/Polynomial/Mirror", (41, 43, 51, 54, 57, 66, 72, 90, 111),
     "9bc5da196f157d0f8f8ad35d24f1b463bab6fa2e7da7163b5689d39bc48c3d95", None),
    ("Polynomial", "Algebra/Polynomial/Taylor", (46, 49, 52, 54, 57, 60, 63, 67, 78),
     "9d5c9cd0fffb0cf987e7396e84d454eb2b484dcff6781f61b9d528759ddd784c", None),
    ("Units", "Algebra/Ring/Invertible", (68, 73, 78, 81, 85, 90, 94, 102, 108),
     "33c79034834b02a0e254582e913321338ad72aa96a584893a433f468c0c3faff", "target type"),
    ("PointwiseSets", "Algebra/Star/Pointwise", (57, 59, 62, 65, 70, 73, 76, 80, 84),
     "6b3c0af6bfaa7a1fbd13e3d034997ce823844117300d564d80dcc32e37f10d51", None),
    ("Star", "Algebra/Star/UnitaryStarAlgAut", (47, 50, 53, 56, 60, 64, 67, 72, 77),
     "fd9e024638dd62598aa25af52cded53381703a4c4513342083e01044fa3693dd", "target type"),
    ("Affine", "Algebra/Torsor/Basic", (94, 98, 102, 107, 112, 117, 122),
     "530eedbdadacccb884de6c00baffd775a3b75e59dab9df0e641d8da3904e41ba", None),
    ("PowerSeries", "Analysis/Analytic/OfScalars", (85, 89, 92, 95, 98, 106),
     "0870e52e914e455aae4bc023936b3d2ec4f7b9a1d668d5c070a6a1298836c309", "source replay"),
    ("Asymptotics", "Analysis/Asymptotics/Arith", (328, 332, 339, 343, 350, 355, 362),
     "657e8274952e33dbcca7e05e281c3cf0430618d1f509dab40f3a98661a337f91", None),
    ("BoxIntegral", "Analysis/BoxIntegral/Box/Basic", (203, 206, 209, 212, 215, 218, 222),
     "87a834c8689248a2a874980535a9395c6ebaf6224eeb74043508c27384d3dfbd", None),
    ("FunctionalCalculus", "Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Unique", (73, 75, 82, 90, 95, 99, 102),
     "dd0a66ac4699104d214e887abe070e7988a9778fd05127075eeeaf35943d23a4", "target type"),
    ("Derivative", "Analysis/Calculus/Deriv/ZPow", (91, 94, 99, 110, 114, 124, 129, 139),
     "2a8860c4c000a2cb7a4e2bdb3b3ec8b20013d4e5b2dbb7308857e5c6cee52e2a", None),
    ("Derivative", "Analysis/Calculus/FDeriv/Const", (188, 193, 197, 200, 203, 207, 211, 214, 218),
     "c8f775aac875707d5f0de761dee87e89a80514085af385102e20f1839d611118", None),
    ("PowerSeries", "Analysis/Calculus/FormalMultilinearSeries", (285, 287, 289, 292, 296, 300, 303, 306, 309),
     "b27184921f45996b76f5259e11608d775b3e3edaa71c4600b04810699da568b6", "target type"),
    ("Derivative", "Analysis/Calculus/LogDeriv", (71, 74, 77, 82, 88, 93, 97, 103, 116),
     "cc1c99e5d82316b966d690ec151960c793cff022b1ddeb66ec404330c3606902", None),
    ("Complex", "Analysis/Complex/Norm", (208, 213, 217, 221, 224, 236, 241, 246, 248),
     "4aca87ad00b66a4d4c2c1d0b78af39e91ad1c2f54758cd2c3af7c99d1c3e6285", "target type"),
    ("Convex", "Analysis/Convex/Join", (57, 60, 63, 67, 70, 73, 78, 83, 89),
     "d198a82f3c58e6290d5f3a736dca73befa23a795b0d23f54a4f96d0c8cef14f8", None),
    ("InnerProduct", "Analysis/InnerProductSpace/LinearMap", (325, 327, 331, 334, 337, 339, 343, 347),
     "42cfb5531ff6bbe2bb8371194e59615a654fd5633ca1990b5d234c71a5c352bf", "helper type"),
    ("InnerProduct", "Analysis/InnerProductSpace/Rayleigh", (73, 77, 81, 84, 98, 105, 112, 117, 120),
     "8e35f3072ae2549f7df0baba0c66d05f94f834a0377bc6b85983199b7e96effd", "target type"),
    ("Convex", "Analysis/LocallyConvex/BalancedCoreHull", (186, 191, 195, 209, 217, 220),
     "64403b84e449c6fcfacb5f15aa701c0371dfdede641ffdcedc2b10b52702308a", None),
    ("Matrix", "Analysis/Matrix/Spectrum", (182, 189, 193, 197, 202, 206),
     "c7e4c9dbf23bfa0254fd0fb5627a736738844c188ee357f00f72e641cfac7636", "premise"),
    ("Affine", "Analysis/Normed/Affine/AddTorsor", (55, 60, 65, 69, 74, 81, 85, 90, 94),
     "46f7805cf34a8e0eb1a145899c303b748da7b2a8a5dfd89cad3f938ea0190d39", None),
    ("Circle", "Analysis/Normed/Group/AddCircle", (45, 54, 61, 67, 87, 93, 101, 106),
     "801a87fa3bbe1b9fb968b6c7101865dffea8a373851bff4d5c4a1b8b83bc2fe6", "target type"),
    ("MetricSpace", "Analysis/Normed/Group/Pointwise", (176, 180, 184, 188, 192, 195, 199, 202, 205),
     "2d2827ac4c3155be928e26de5301a77d4f1670912c66bf967f9926aa08b7967b", None),
    ("Sqrt", "Analysis/Real/Sqrt", (48, 50, 52, 54, 56, 58, 60, 62, 64),
     "1f19e1d6722b2f51c2cd676d0b28ede856c7915ac815b597cef4b3919040c204", None),
    ("Entropy", "Analysis/SpecialFunctions/BinaryEntropy", (66, 68, 70, 72, 75, 80, 84, 87, 94),
     "1bdb25c5ea6d0c73fd8c83c152bf22d0e6a0a108b8db8e27cd7ec0464b0396e6", "target type"),
    ("Complex", "Analysis/SpecialFunctions/Complex/CircleMap", (86, 90, 93, 96, 101, 106, 109, 113, 117),
     "9a4f504cecf716474be9ec3e7b168dc002bcc5aa2a3624fb4922864403524cf9", None),
    ("Complex", "Analysis/SpecialFunctions/Complex/Log", (129, 131, 133, 135, 137, 143, 146, 157, 160),
     "84822bc45822117431ca9281a7cf057ef9421e938f477e0fb3b67d282d16b3d0", "target type"),
    ("Complex", "Analysis/SpecialFunctions/Pow/Complex", (44, 47, 51, 55, 59, 61, 70, 74, 80),
     "67faf56806fb3b277f7300a4e2f48c86eeaaf078bda7e81ff6d9d2ad4746e715", None),
    ("Trigonometric", "Analysis/SpecialFunctions/Trigonometric/Sinc", (44, 46, 48, 53, 58, 66, 68, 70, 81),
     "a5c8f07a9f6b4f17c15a4fca2892e41702e9ebc62769ddf6a8a1c7da44801575", None),
    ("Complex", "Basic/Complex/BigOperators", (28, 32, 36, 40, 43, 47, 51, 55, 58),
     "63a384dc2b737f7a2cf39266b770a58234f8e0a14c265e771afd64022cfa1571", None),
    ("ExtendedReal", "Basic/ENNReal/Real", (205, 209, 214, 218, 222, 227, 231, 235, 240),
     "304da78589472a36c60bade3367f95d0202527a188b166d41924a7be10bf3571", None),
    ("ExtendedReal", "Basic/NNReal/Basic", (238, 241, 244, 247, 250, 253, 257, 261, 265),
     "c13150902f7b25d2367f82b80cb8a04524eec8379c528a3c34c151dc3ac2a14c", None),
    ("Nontrivial", "Basic/Nontrivial/Defs", (97, 100, 103, 107, 111, 115),
     "5355bd507f433008d09632e35b33596c0d46b5f741a60ac72f98e39832c38d2e", None),
    ("ExtendedReal", "Basic/Real/ENatENNReal", (79, 80, 82, 83, 86, 89, 93, 97, 100),
     "d072f21d0f105c0fa5db41540c4e4403b48130653285dd63751eb424f0c1c3de", None),
    ("SetLike", "Basic/SetLike/Basic", (161, 164, 166, 169, 173, 176, 180, 184, 188),
     "23ca2758d6c48d671123e46d02eec6b9d9b40ff41488bc53101062f7948fd9d4", None),
    ("Sign", "Basic/Sign/Defs", (157, 161, 164, 168, 172, 176, 180, 184, 187),
     "8a94addf00d32542bc8a8c3cc11233697ec86779a1295efcc3ed0212be8e4a9e", None),
    ("Stirling", "Combinatorics/Enumerative/Stirling", (62, 66, 70, 73, 78, 84),
     "f9435fc9b75a46f34c49657e64a0fdceddaad155915dad716d2b85f3d8d33288", None),
    ("Matroid", "Combinatorics/Matroid/Constructions", (142, 144, 147, 149, 152, 156, 159, 162, 167),
     "9e4179cc75600e452fa40ca54a3d232e05fdbe8be5f16d79a4243d86c8c6207d", None),
    ("SimpleGraph", "Combinatorics/SimpleGraph/DeleteEdges", (51, 54, 58, 62, 63, 66, 70, 72, 76),
     "839ea429c23ffbee58297e1f6570a929055a30144680f7550af10154cafc74f2", None),
    ("SimpleGraph", "Combinatorics/SimpleGraph/Walk/Maps", (87, 90, 94, 97, 100, 103, 107, 110, 113),
     "fee665ae46615d72e34b62c2344f94cc822c9591e262dc045b5a74a3e70aecbc", None),
    ("SimpleGraph", "Combinatorics/SimpleGraph/Walk/Traversal", (47, 50, 52, 62, 65, 75, 78, 84, 88),
     "a27ae8b1a0c887a45d3b27f7170d8018dfc134927a1b0d8622d75e77710c54a7", "target type"),
    ("Finsupp", "Data/DFinsupp/NeLocus", (128, 131, 133, 137, 141, 145, 149, 153, 157),
     "bf27a038ef20fda055716574bc11c09baa07b0578595061fee4cb323fce701f3", None),
    ("ExtendedReal", "Data/ENat/Monoid", (256, 260, 263, 268, 272, 275, 279, 282, 285),
     "1d7cf907333bcd2e18fcf8a8399f6252beeeb0bf177dd4d1c4db8f74c9d581d4", None),
    ("ExtendedReal", "Data/ENat/Pow", (47, 50, 52, 58, 64, 66, 72, 76, 79),
     "ef2dcfddefe255ff293ab376011d6b47b89cbb4b570d153d06e713c0255d9249", None),
    ("Fin", "Data/Fin/Rev", (88, 96, 100, 104, 112, 116, 119, 123),
     "491057c96814b4b8dd39d3cffc98643fa736c5097e04ae7dcccb3d8ff547cdd5", None),
    ("FiniteCollections", "Data/Finset/Dedup", (111, 115, 118, 122, 126, 130, 133, 137, 141),
     "c9269f0f665730d613570e0cb9df81f5a14e7cad4ee2d33d71a96d99340e26f8", None),
    ("FiniteCollections", "Data/Finset/Fold", (43, 47, 52, 58, 62, 66, 71, 74, 78),
     "cffa2ffba9d714fd3ac8c704a1609cf34c44d23bed52b1d0a9a63dacdb36a275", None),
    ("FiniteCollections", "Data/Finset/Option", (93, 96, 99, 105, 110, 114, 118, 124, 130),
     "bc488cce2c0ed82a6bc955f2fdfdc5fe69ce3cb96e57d4d9475eb874ee7c765c", None),
    ("FiniteCollections", "Data/Finset/Piecewise", (90, 94, 100, 104, 108, 113, 119, 125),
     "0c89bd8f84584af309a3dd2a6bde698ab77495d5db296720b2edc0d981330fc9", None),
    ("FiniteCollections", "Data/Finset/Preimage", (93, 96, 100, 104, 108, 112, 118, 124, 128),
     "f7b8dc2d3416258e2926b9a8296335aaea3aa1e49b57b38859e868b9b18ace8b", "helper type"),
    ("Indicator", "Data/Finsupp/Indicator", (49, 53, 59, 61, 68, 74, 79, 91),
     "d88a31a966a7d3f1c08f44f2d0da5e9bc86a61b5f1b119706a62e4e7cc60bedb", None),
    ("Finsupp", "Data/Finsupp/Multiset", (53, 56, 60, 65, 68, 79, 89, 99, 110),
     "f86421084122f307fedc2a9a0a0b34b9f59173f4d99ac4ad80b8e12137540dcf", None),
    ("Finsupp", "Data/Finsupp/Option", (131, 137, 142, 147, 154, 160, 167, 175, 187),
     "eec1a1ca9769932f5e97093c1018607f1dcf2336c3edfc6458e9cdfda1d735d8", None),
    ("Fin", "Data/Fintype/Fin", (31, 37, 41, 44, 46, 48, 51, 55),
     "3971e5c5e9d2df10aef622b7815ce2dc5d2b1d0b8ca4d2cc72bbf3f766510022", "target type"),
    ("Pi", "Data/Fintype/Pi", (72, 76, 79, 83, 89, 93, 96, 102),
     "89355800213367aae77c0a3bc56db77b84c22bc3ab3826cea41aeb7a5b06838d", None),
    ("FiniteCollections", "Data/List/NatAntidiagonal", (40, 47, 52, 56, 60, 67, 71, 77),
     "dd03d12fd65ab98d00cdb3deaef060a956778799f0dc638aa9b73f4c4e1a6ddb", None),
    ("FiniteCollections", "Data/List/Sublists", (144, 149, 156, 159, 162, 166, 171, 174),
     "8e2188b6c73c477cf43c8b40768af29ceade53901770247e265442a393132aa7", None),
    ("FiniteCollections", "Data/List/TakeDrop", (42, 45, 48, 52, 56, 60, 64, 67, 71),
     "d9324b7de195247057e29fe5e5342c805303d8d809be5d320bb048340d043141", None),
    ("Matrix", "Data/Matrix/Basis", (68, 72, 77, 84, 90, 95, 100, 106),
     "0b43b83a55e3cac966794518a88331a9ab5153f9200dcca9e1d50fa342705c2e", None),
    ("FiniteCollections", "Data/Multiset/Lattice", (35, 39, 43, 47, 50, 54, 59, 63),
     "c9eab05a6c1cc5e28601f4d20d09f03443e3e794d48f5ed7039e0e9b861e484e", None),
    ("FiniteCollections", "Data/Multiset/NatAntidiagonal", (39, 44, 49, 54, 58, 62, 67, 73),
     "387032914cb652b9e797c3753166008033b70c52c8fe197e6c422eda09ddfb74", None),
    ("FiniteCollections", "Data/Multiset/Range", (30, 34, 38, 41, 45, 48, 51, 54, 57),
     "c5c5bf182fb225ecd04db430357fd97c44cd7b225b4c74a65f4e0590de5856a9", None),
    ("FiniteCollections", "Data/Multiset/Sum", (55, 62, 68, 71, 74, 78, 82, 86, 89),
     "7f9112c8a0b58365d70b218027bf5ad89abf4211862799b631494095d5b16ca4", None),
    ("FiniteCollections", "Data/Multiset/Sym", (47, 50, 54, 56, 60, 64, 68, 72),
     "860f55a2401a1accde587b6e47710ee7f109075a0622938f30cf24db8992cc3f", None),
    ("Rational", "Data/NNRat/Defs", (331, 334, 336, 338, 339, 341, 342, 344, 347),
     "ca7183769c00566f745fb2b9815b2b2bb394c9eba8f9d6c164097fda13d51d03", "cursor"),
    ("Primes", "Data/Nat/PrimeFin", (62, 65, 66, 68, 71, 74, 78, 82, 91),
     "665ca2d1ec032fd799bbb77b3c5dd74c00bd2e5cf5370893a1cb70523d1dbf23", None),
    ("Intervals", "Data/Rat/Cast/Order", (106, 110, 114, 118, 122, 126, 130, 134, 138),
     "bdc7d9dea23cd28c3136a3d9b308851a40812cd3d92f8a240f7c6c361855bd8b", "helper type"),
    ("Rational", "Data/Rat/Lemmas", (92, 98, 102, 106, 110, 113, 116, 119, 121),
     "0653ad9f1ed8785204bbe861636bf8188054bcc278a0ed7726e2b0169d53298e", None),
    ("PointwiseSets", "Data/Set/NAry", (158, 162, 165, 168, 172, 176, 180, 183, 187),
     "51cf50491f4b07990b10d28cd9052a8dba2a30c67a0bbaf294a0cc539d11e269", None),
    ("Set", "Data/Set/Restrict", (39, 42, 45, 49, 54, 57, 62, 68, 75),
     "ec440a440708a90d698bfecab9edf1aebdcdfc4577f673bfaec4103f005256dd", "target type"),
    ("Set", "Data/Set/Sigma", (49, 51, 53, 55, 58, 61, 64, 67, 69),
     "9e3398bda1d1cdb38c3df3f4c9c1d8521f59b75023b80996fcda0f3ecfb97b29", None),
    ("ProductMaps", "Data/Sum/Basic", (79, 84, 89, 94, 99, 103, 108, 112, 117),
     "84db81365ca9f20bcb592cdb3e313760afcc6f77394c60a8a95bc51797394866", None),
    ("ZMod", "Data/ZMod/IntUnitsPower", (72, 74, 76, 80, 84, 87, 90, 93, 96),
     "28af1173bb47b43e879bbc8d87eca8b6b2e195ace7b73661f116b4a77ed2b044", None),
    ("ZMod", "Data/ZMod/ValMinAbs", (113, 116, 127, 137, 142, 151, 156, 161),
     "17de307baf30ca314a0818eeef9635151494e3e65ab6ae3310aa089332e5aa86", None),
    ("Polynomial", "FieldTheory/Minpoly/Basic", (90, 98, 102, 107, 115, 122),
     "1caddf1cdbeed47525217ee5e0678df1033c907b966a61f09dbb50a4445cd381", None),
    ("Frobenius", "FieldTheory/Perfect", (136, 138, 140, 144, 148, 153, 157, 160, 164),
     "9f362c55805798c1f0d6b5f56d232657a3f26203691a7daa54b812de639e0b00", None),
    ("QuotientGroup", "GroupTheory/Abelianization/Defs", (148, 152, 156, 161, 165, 171, 175, 179),
     "3aec9017031a05a77233d53dfe8e3c1f405333260700a443955ed61e23ea7376", None),
    ("QuotientGroup", "GroupTheory/Coset/Defs", (226, 230, 234, 244, 250, 256),
     "dd4c10decb3094e27369f289611a950bdaa259e16e16f783ec504aa78e4fc8eb", None),
    ("GroupAction", "GroupTheory/GroupAction/ConjAct", (88, 92, 96, 100, 104, 108, 112, 116, 120),
     "d24dccbcc4d4d957ca961a78299cb59348ec08397156fa5e9a258799ab111240", None),
    ("GroupAction", "GroupTheory/GroupAction/DomAct/Basic", (130, 133, 136, 139, 142, 145, 148, 151, 154),
     "892956a22e9fed7b7cc51995ec0ff2bf565daccbb81271707764cff7ad868d81", None),
    ("Permutation", "GroupTheory/Perm/List", (162, 166, 183, 197, 214, 218, 228, 237),
     "6e9236128d63c415cc3e280b92778515107a5ebf263e7e46cb6e7f995296ec66", "target type"),
    ("QuotientGroup", "GroupTheory/QuotientGroup/Defs", (253, 257, 262, 267, 272, 277, 283),
     "923101db4b84563d2a88ecc69ec1b871306d05faa9d6575fffba9affd9b4a41e", "premise"),
    ("Subgroup", "GroupTheory/Subgroup/Centralizer", (53, 59, 64, 68, 72, 76, 80, 84, 88),
     "17aa1cd96de91c35e676362e3d9f14905ba299667fa4d43e1dcbfbe57d504211", None),
    ("Hamming", "InformationTheory/Hamming", (45, 51, 55, 59, 68, 74, 80, 85, 91),
     "561cabd96efe927b87b2505790cc3b8911858a46742d5d1871afea953154e387", None),
    ("Affine", "LinearAlgebra/AffineSpace/Basis", (186, 190, 195, 200, 204, 208, 215, 222, 231),
     "c9fed5251f5627666c21fd73bac5d4caa949397ea62eef14bdcb330a6b83860c", None),
    ("Affine", "LinearAlgebra/AffineSpace/Midpoint", (117, 121, 125, 129, 132, 138, 144, 148, 152),
     "983282a252d58062678c026f67ad7ca84f3e7809463eecb0a4b5f209995e53f6", "helper type"),
    ("Basis", "LinearAlgebra/Basis/Prod", (47, 51, 54, 62, 71, 80, 89),
     "073743c5e569034090692ce58705073f1c38eac5bfd2817be23ac3dde54b7144", None),
    ("BilinearForm", "LinearAlgebra/BilinearForm/Hom", (204, 209, 213, 216, 220, 224, 230),
     "b9b59b24e33b8af89b2e21a6951e507fb6c993508737c5cb4df412fae10299b8", "helper type"),
    ("Dimension", "LinearAlgebra/Dimension/Finrank", (64, 67, 70, 74, 78, 83, 88, 95),
     "64aee88f08c6b8f5ff078a7d29f197297f04a29ad25ccb877697f2bdef2bd7cb", None),
    ("DirectSum", "LinearAlgebra/DirectSum/Finsupp", (286, 291, 296, 301, 307, 313, 316),
     "6e6b2dafbc02ab2acb8d29a77c78894834f8b522ded5fa0550d92986e28125b2", "helper type"),
    ("Submodule", "LinearAlgebra/Dual/Defs", (379, 383, 387, 391, 396, 400, 404, 408, 412),
     "f1edde48e1886b559fd5a6703621f75649da873a6a45bf262cdb36b1a7871385", "helper type"),
    ("Dimension", "LinearAlgebra/FiniteDimensional/Lemmas", (53, 61, 66, 72, 84, 89, 108, 121),
     "2b8605db6e6ab3af905c1eeef5e66b3cffe59218ec0a0b7d7569e802d2271b54", None),
    ("Finsupp", "LinearAlgebra/Finsupp/Supported", (127, 131, 134, 155, 159, 163, 167, 171, 179),
     "faf1231abc17f0f9545528d8ce425c2304bf642042c5b22888e9d1082e1dd70e", None),
    ("Matrix", "LinearAlgebra/Matrix/Basis", (73, 78, 88, 96, 100, 104, 107, 114, 121),
     "075f44a22fbd1655f7c6a2f2ba7e652e7b593fade55c801324a2fd44a60a09d3", "target type"),
    ("Matrix", "LinearAlgebra/Matrix/Charpoly/Basic", (57, 62, 67, 71, 76, 80, 85, 90, 93),
     "661852a38c1dcd33c9a48e31c6e2d81e72cd809db362111de9f7efd53a84b6e6", None),
    ("Matrix", "LinearAlgebra/Matrix/DotProduct", (120, 123, 130, 134, 139, 143, 148, 152, 157),
     "55d44666fa3391dfdba0704e500289991f2867f9095cafb418c97644a46db7ff", "helper type"),
    ("Matrix", "LinearAlgebra/Matrix/SemiringInverse", (36, 39, 42, 51, 55, 66, 69, 72, 77),
     "9db6a072f6c52924692a4c8b0ed24b655f89a764dc351842af80eef8f4478124", None),
    ("Matrix", "LinearAlgebra/Matrix/Vec", (44, 46, 48, 50, 53, 56, 59, 63, 66),
     "8883acb6cd8a4e5e579bc64ff83ba858a028bdd7c0d5de2c18f085a051c57398", "helper type"),
    ("Submodule", "LinearAlgebra/Quotient/Basic", (213, 217, 222, 225, 228, 231, 234, 238),
     "687c5a470b9b310af60a131428648f5f27dbd144768c674bf91e10049f9f0df8", "premise"),
    ("Submodule", "LinearAlgebra/TensorProduct/Quotient", (189, 193, 198, 205, 210, 216, 220, 225),
     "5e243f55c5de1c358f6d99a43038c3d00fa853ab713493927578745315e747d8", "source replay"),
    ("Matrix", "LinearAlgebra/Vandermonde", (220, 224, 234, 240, 245, 250, 254, 260),
     "878e93e160c5ecf291475474354881809688767e1a88c1d601b634c69078b30d", None),
    ("Fin", "Logic/Equiv/Fin/Basic", (63, 67, 71, 75, 80, 84, 89, 94, 97),
     "d1ed7bc04afb2ec0856290b175c9142b2a6c3a223c3421b15a4e49a13f825930", None),
    ("Fin", "Logic/Equiv/Fin/Rotate", (64, 68, 79, 82, 88, 92, 96, 102, 107),
     "44b1925813b9f92be20e3801ce71fa1780bc912ced244029ab061f88ab442825", "syntax"),
    ("ProductMaps", "Logic/Function/Defs", (89, 90, 92, 95, 97, 100, 102, 105, 108),
     "cea8a51c5e240749dcaa10de1dc8835089451e3b5b14e3459266a43b1b90a296", None),
    ("Measure", "MeasureTheory/Function/EssSup", (359, 362, 365, 368, 371, 377, 383, 387, 394),
     "d98e7faa87a229ab3efeb22f8ed7ed958743c20ee07263c85c7ee7c256815309", None),
    ("Measure", "MeasureTheory/Group/Action", (98, 103, 107, 111, 115, 119, 123, 127, 131),
     "3ef4f777a7d0699d1527699867d971b2e32665f3ceab88a675d35c96cb7b2e45", "helper type"),
    ("Measure", "MeasureTheory/Integral/Marginal", (186, 194, 197, 209, 219, 225, 232, 239),
     "339cc57002298848d1d20a7e01461e28d8e9c07aab4d6bb3091acb03683cf83c", "helper type"),
    ("Measure", "MeasureTheory/MeasurableSpace/Basic", (100, 104, 108, 111, 115, 119, 121, 125, 128),
     "8cafe2d83ca194225b37f331c01ed08219f58541b6de0aa0d20a6866fa048935", None),
    ("Measure", "MeasureTheory/Measure/Count", (54, 58, 63, 67, 77, 84, 91, 98),
     "702686d5dab0d72c4e3b7eb19c4f3083dfa8e6f79d399e828daf02142f5eafc2", None),
    ("Measure", "MeasureTheory/Measure/GiryMonad", (274, 277, 280, 283, 288, 294, 298, 303, 307),
     "5e91a85375c59ccd8729b765c86465b4d787f613092e0c2a6974bf1e60a396bc", "helper type"),
    ("Measure", "MeasureTheory/Measure/Module", (157, 161, 166, 170, 174, 177, 180, 183, 188),
     "bf18bcac678a723de560919c10843ba63747a99c988cafe952389e3d750fe59b", "helper type"),
    ("Measure", "MeasureTheory/Measure/Sum", (85, 89, 94, 100, 104, 109, 113, 117, 120),
     "239cd5c537d01b2d6f69dccedcffb3a8a66cd295b48752f9dcc5aee1981b61e6", None),
    ("Measure", "MeasureTheory/OuterMeasure/Operations", (290, 294, 300, 304, 308, 311, 314, 317, 321),
     "c01beb3abc962c72043055d1942d9b8c7886156e4a61260600791bc967408a9d", "helper type"),
    ("Primes", "NumberTheory/PrimeCounting", (159, 162, 165, 168, 171, 174, 176, 179, 182),
     "e44284bc0aea4a50dc9926051526b78e748526ea12100af8f1fdf54d748108cc", None),
    ("Irrational", "NumberTheory/Real/Irrational", (433, 436, 439, 442, 445, 448, 451, 454, 457),
     "5ec84377be9b5167ceacd7a70fd32dd1d0f641058e52e4db8f61f7077aef6498", None),
    ("BooleanAlgebra", "Order/BooleanSubalgebra", (48, 49, 50, 51, 52, 53, 55, 58, 59),
     "9eedc0b4c39755698738d132fffc1e62744a67928a7902a686c90e8fbf7686ec", None),
    ("Lattice", "Order/BoundedOrder/Lattice", (58, 59, 61, 62, 64, 67, 71),
     "b8612ef683e7d163a7fd584a330d8735af02597a731434c7edd9d47331e8dd2b", None),
    ("Lattice", "Order/CompleteLattice/Finset", (197, 201, 205, 209, 213, 217, 221, 225, 229),
     "5b065ad8dfc0bd0190c0efaee2774767af1521356d6193c467d8c31704fd91ef", None),
    ("WithTop", "Order/ConditionallyCompleteLattice/WithTop", (60, 64, 68, 72, 76, 83, 88, 97),
     "09d286f8054d5f8ab834edfdf10198a8b338951df7666ba1e54aabbd898fa232", None),
    ("Lattice", "Order/ConditionallyCompletePartialOrder/Basic", (118, 122, 127, 132, 137, 141, 145, 149),
     "a8a73196e26fd2ab376bb1b226c6080fcbe724268a49135fb04977e903f77ab5", None),
    ("Filter", "Order/Filter/AtTopBot/Basic", (321, 327, 332, 336, 340, 343, 346, 351, 356),
     "c4f8c792787d06adca91bfaa6dfe77f985ee6cc43c784b7514d1c57d6cdbefa1", None),
    ("Filter", "Order/Filter/NAry", (125, 129, 132, 134, 140, 144, 146, 150, 154),
     "041ce32c4aec380750132cf599e3d6dcc8fdd1f002d491fc096e3cd74fe91a6e", None),
    ("Filter", "Order/Filter/SmallSets", (138, 143, 147, 150, 155, 159, 163, 166),
     "3a5b6a763b98632559633f53143731621186bcb9bf4483f02a1a0adaec7b3cd3", None),
    ("Fin", "Order/Fin/Basic", (101, 102, 104, 105, 108, 112, 115, 120, 124),
     "d5d0fb68f5df27e1c06a2e50cf18bbef6f7ecec4f98c657b57563f10e1d6af9a", "target type"),
    ("OrderHom", "Order/Hom/Set", (80, 84, 88, 91, 95, 99, 103, 107),
     "0dfac1eb384f1aa41822341b506a63e3601f7677a344534cc2899419587a49f7", None),
    ("Intervals", "Order/Interval/Set/Image", (262, 266, 270, 274, 278, 282, 286, 290, 294),
     "f3a2c58b1cafdffc49d358c3d98484efb8106ee165b1af68e71d64d7f566d92e", None),
    ("Intervals", "Order/Interval/Set/OrdConnectedComponent", (52, 56, 60, 64, 68, 71, 75, 79, 85),
     "36cce7ab17f529acc5cde20329499cd864a63927376e36a65eec563e4ab4432b", None),
    ("Monovary", "Order/Monotone/Monovary", (203, 207, 211, 215, 219, 223, 227, 231),
     "d4421b462e9f7c319886d9255f127eefde9e2c4915436e0fa448145764f2b677", None),
    ("Lattice", "Order/Sublattice", (234, 235, 237, 238, 240, 242, 244, 247, 249),
     "abb427dc5d656260900f7d7e8ab432337e8b1b3b8cb3ecf60d0feb6dbfb1fdeb", "target type"),
    ("Successor", "Order/SuccPred/LinearLocallyFinite", (223, 230, 234, 238, 240, 249, 254, 264, 275),
     "536403d941a447980d23e0bf18ac9ea7f2f65eeebc5809e8eb9a4545d36c039c", None),
    ("UpperLower", "Order/UpperLower/Closure", (120, 124, 129, 132, 136, 139, 143, 147),
     "27d1f8e3bcfa085a3763d429fe7c0a487af48e1e0449509948c27e4a48600682", None),
    ("UpperLower", "Order/UpperLower/CompleteLattice", (122, 126, 129, 132, 135, 139, 143, 146, 149),
     "0f9704a522496f31fa60b3d7827da2de6aa078ea36bf8cb4e23fa81992843eca", None),
    ("Measure", "Probability/ConditionalProbability", (209, 211, 214, 218, 221, 224, 228, 234, 240),
     "aab0b31d490b8b772fb94267a2c23c8a8dd01e2ea981bce57b1b4887e9d4ab9f", None),
    ("ProbabilityKernel", "Probability/Kernel/Composition/Prod", (59, 62, 65, 70, 75, 81, 87, 92, 97),
     "43565107c5202f4bb52da93950b8c1888f1e34da4b8e6b5c0782c43009203b8f", None),
    ("Covariance", "Probability/Moments/Covariance", (80, 84, 88, 96, 102, 107, 112, 123, 128),
     "67be1d67ad3adf03b9dad3e39c08bbd70fec3e2e2bdf44e3659e8592fd001a51", "target type"),
    ("PMF", "Probability/ProbabilityMassFunction/Basic", (146, 153, 158, 163, 168, 171, 175, 189, 194),
     "bcd3dc7baf8aa16eb6190199c2fbfa9139b13008a496d5e84fa5885428ede24e", None),
    ("PMF", "Probability/ProbabilityMassFunction/Constructions", (56, 59, 61, 63, 66, 68, 71, 75, 79),
     "9c628d6d6a60d2292a6ce7da90ca87065f36d20b3d95dfe11efdab0a75fcad0a", None),
    ("PMF", "Probability/ProbabilityMassFunction/Monad", (112, 115, 118, 123, 128, 134, 138, 143),
     "ce07643425fb59005705687949dd36e44d82a2c4df123aa364d40760f3f6b0f3", None),
    ("RingCongruence", "RingTheory/Congruence/Basic", (206, 207, 209, 210, 212, 213, 215, 217),
     "b70bdf7223919b32b6aa1a658303f35cb06b3e518e9fdefdec82a4b27bd674c8", "cursor"),
    ("Ideal", "RingTheory/Ideal/Colon", (80, 83, 87, 91, 95, 100, 104, 108, 112),
     "ee24ed3f7537a701fe0f1c50ae00017e54f81a4b661a7fd5fbc1d2f878413789", None),
    ("Ideal", "RingTheory/Ideal/Span", (229, 235, 239, 243, 250, 254, 258, 262, 266),
     "1eb991860830ecad1da2099869664162ea4f028b885d652ab16276112b6e6afa", None),
    ("Ideal", "RingTheory/Jacobson/Ideal", (70, 74, 78, 82, 90, 92),
     "ef09fc12420eed2d8e4da5230b7ae37ec42a9782436f41e253aa44d33845ffa0", None),
    ("Matrix", "RingTheory/MatrixPolynomialAlgebra", (96, 110, 116, 125, 129, 140, 145, 149, 157),
     "6c07235bfc2e9e95fa642a1281016d52f9331433fe5872c8a71b30efd416b857", None),
    ("MvPolynomial", "RingTheory/MvPolynomial/Symmetric/Defs", (230, 234, 236, 239, 242, 245, 253, 257, 274),
     "b1c53cbdd33c503e1444324fed7716bd11df7d9f8cbc876a6f76779c90dd9dd1", None),
    ("Nilpotent", "RingTheory/Nilpotent/Defs", (103, 109, 113, 120, 124, 129),
     "56f6479cd184fdd29898d4e1e75e4ebbbfb2ee65c85212e6b155a1b230302e47", None),
    ("AlgebraNorm", "RingTheory/Norm/Basic", (87, 92, 109, 114, 117, 123),
     "34af201890b9aeada5ad930c316b554961d65fec2ed6e56a6f0a306ca720c0de", "target type"),
    ("Polynomial", "RingTheory/Polynomial/ScaleRoots", (38, 42, 47, 51, 58, 62, 72, 83, 87),
     "924f7dcf1f27a30c23bae05fefd96a878a2f8f6aa85b5e8aa53cf2706a2c2980", None),
    ("Polynomial", "RingTheory/Polynomial/Subring", (50, 59, 63, 70, 73, 76, 81, 86, 95),
     "51f8d75a74de4e2ef30ed171bd19bb2f943aef467ee305fbf96ca64f15daea89", "premise"),
    ("Factorization", "RingTheory/Radical/Basic", (385, 389, 393, 397, 400, 404, 410),
     "be60d28e8fa21527dcd67097cd12ef1b69c1b1f3afbad305dd45feec37415538", None),
    ("RootsOfUnity", "RingTheory/RootsOfUnity/Basic", (66, 69, 72, 77, 81, 86),
     "8afa7eba5160ddd60c3e02ecad943e3fc43135d4f113b16a1697079ed4a8bed8", None),
    ("Ideal", "RingTheory/Spectrum/Prime/Basic", (220, 224, 227, 231, 234, 238, 242, 246, 251),
     "10502028b8117b7fd3b51d741f95b302025790dbc859bdb5c0145ff09fb19b05", None),
    ("MvPolynomial", "RingTheory/TensorProduct/MvPolynomial", (145, 149, 153, 157, 161, 166),
     "9b804f8d7b7b677bf28714e62bf195dbec98c301933167e48f79c2aff3e921e1", "helper type"),
    ("Factorization", "RingTheory/UniqueFactorizationDomain/Basic", (195, 202, 217, 222, 228, 239, 251, 259, 266),
     "86e294ee86614fe1a68dd452d1ef0de0bfd16e7a818aff27bf006946cb874bcb", None),
    ("Cardinal", "SetTheory/Cardinal/Cofinality/Basic", (67, 70, 74, 77, 91, 94, 99, 102, 106),
     "5a5146f4bd24da00466b16a2eff0388a024a2bed5bd7683b73e241c37824156b", None),
    ("Cardinal", "SetTheory/Cardinal/Cofinality/Ordinal", (72, 75, 78, 81, 85, 89, 93, 96, 101),
     "846b730ae4a2d00cb40f3c27e79473c0fbf466f4b1109465e7b8ba6970e2a65b", "predicate"),
    ("Cardinal", "SetTheory/Cardinal/ENat", (112, 114, 115, 117, 118, 120, 121, 123, 126),
     "3e84467d2e1d9313c7009da56ee99c286c2eb86cff7d6504f387b56ee7a50d29", "predicate"),
    ("Cardinal", "SetTheory/Cardinal/Regular", (125, 129, 135, 140, 145, 154, 160, 165, 172),
     "f2bdd30d974c5370faf3da8d4874fcba72da6e7f06d0603839b449fc35460acf", None),
    ("Cardinal", "SetTheory/Cardinal/ToNat", (34, 37, 40, 43, 46, 47, 49, 53, 58),
     "842aadf1cd2ca79bd7d082564ad3e7d588a4628d13cfd20cff8ad50fc5a8a42c", "predicate"),
    ("Cardinal", "SetTheory/Ordinal/Univ", (116, 119, 122, 127, 133, 137, 140, 144, 148),
     "8fcb86e305f4a8187531dc7cf9ab2409023a1196c78e50a0bc536c5d2ddc2339", None),
    ("NeighborhoodKernel", "Topology/AlexandrovDiscrete", (150, 153, 156, 160, 163, 166, 169, 172, 175),
     "51f3d5633c648dddf48c84d09d83785a430c89b793daeb91bd56f448224e3bed", "helper type"),
    ("Homomorphisms", "Topology/Algebra/Algebra/Equiv", (288, 293, 298, 302, 306, 308, 312, 314, 316),
     "4c7359bdd26745dfb67d182a128f20305ea18773370bf5a3ac42016acdee78b4", None),
    ("Affine", "Topology/Algebra/ContinuousAffineEquiv", (182, 186, 189, 192, 195, 199, 202, 206, 208),
     "c2c28890889a8077eb9e40207da762a4f3edd82dca0a259ea64f3c222fd3491b", None),
    ("LinearMap", "Topology/Algebra/Module/ContinuousLinearMap/PiProd", (149, 153, 157, 161, 165, 169, 174, 178, 179),
     "5e963f64e5feb2548678fc4e17aa5f36e7284daeaffa2f3c9fd3f850075d4202", "target type"),
    ("Homomorphisms", "Topology/Bornology/Hom", (150, 154, 159, 164, 168, 172, 177),
     "301919b0825ada78a80f116657a7f1dfa6b105bd453032af1f2a34cc1103f41d", None),
    ("Homomorphisms", "Topology/ContinuousMap/CocompactMap", (144, 148, 152, 157, 161, 164, 171),
     "c49e2ebf6f0f5f3ee74d67afe81b2acda2fa834aba5824b31b0caea87163cc77", "syntax"),
    ("MetricSpace", "Topology/EMetricSpace/Diam", (64, 69, 73, 76, 79, 82, 84, 89),
     "699ba791a149bdcdc24e9d7d650aa34925e04947d38df7e7c1ef9c9bd195822f", None),
    ("MetricSpace", "Topology/Instances/Nat", (30, 32, 35, 37, 40, 43),
     "20953291fef0cd4199540714b5d03db92553ca1e7756b440b1ba8defa90ec7e1", None),
    ("QuotientMap", "Topology/Maps/OpenQuotient", (41, 44, 48, 52, 56, 61, 64, 68, 72),
     "0a7161457de48d877800fc105b3ee69dd1b1c882dab6abba1bffbef96620c80f", None),
    ("MetricSpace", "Topology/MetricSpace/Pseudo/Lemmas", (66, 70, 73, 76, 79, 82, 88, 94, 100),
     "6710414b6449cf324a98e3a4ee5fa07992178b308bd5f1358030b91095f1cbed", None),
    ("NeighborhoodKernel", "Topology/NhdsKer", (84, 88, 91, 94, 97, 100, 103, 105, 107),
     "9244367e265687ba28b48349fdc6263db672e32202f243dc52931a56a9e20c68", None),
    ("PartialHomeomorphism", "Topology/OpenPartialHomeomorph/Composition", (105, 109, 112, 116, 119, 123, 128, 133),
     "d31929450d0c5aa2148a8bea3e17d4a270f57d584e219cbbd845382ff89a4cd1", None),
    ("Filter", "Topology/Order/LeftRight", (97, 101, 105, 109, 113, 117, 121, 125, 131),
     "72df28c9e021a2b4bee29bceea6bb6abb6759d7f7df9d213d2672325f9f89317", None),
    ("PartialHomeomorphism", "Topology/PartialHomeomorph/Basic", (52, 55, 59, 63, 67, 71, 75, 79, 82),
     "34679f6be4a475b496f51f61ec9d646211ff8a9b759c96550617e2e06020fdeb", None),
    ("UniformSpace", "Topology/UniformSpace/Separation", (269, 272, 275, 279, 285, 289, 294),
     "a44d6ee8da7d3de32b62302937d05bd70775f21a72179354f8edf42d1fb47450", None),
)


if __name__ == "__main__":
    for group, family, cfg in entries():
        print(json.dumps(dict(group=group, family=family, plan=cfg), ensure_ascii=False))
