"""Headers selected before the simplification and rollback comparison.

These were the compiled Mathlib files outside the previous panels with
at least ten eligible headers matching the pattern. Pin the file list
so a different local build cache cannot change the population.
"""
import re

if __package__:
    from . import residual_benchmark as b
else:
    import residual_benchmark as b

MATCH = re.compile(r"\b(?:Nonempty|Subsingleton|IsEmpty)\b")
SOURCES = (
    ("Basic/IsEmpty/Basic", 28,
     "a552245174c0cec5317eb603edd5c62f12a9fa79969c020edbb9c8af8e6971be"),
    ("Algebra/Group/Pointwise/Finset/Basic", 18,
     "e402381a240622bd6462f3f6c2c5976d12ce051f6fe60173a947d88c03803c67"),
    ("SetTheory/Cardinal/Finite", 18,
     "ca313001f10f41f2bca16204a5dacdb99c6cc7d72ecc78caf6f3744f284fea5e"),
    ("Algebra/Group/Pointwise/Set/Basic", 17,
     "d9654a1d2462a8766bbd1fb03eb0b09f48af5789c269804e54ef8f72514964cc"),
    ("Basic/Nonempty", 17,
     "20448a88999d0573ed2544a8f381fe848840fcc8cd17b42a12d7f41ddbd1edc8"),
    ("Data/Finset/Empty", 17,
     "d69f0d9799dcc7f95fc6cb7a18f45f406a13afff219afe2951b258538014e181"),
    ("Data/ENat/Lattice", 15,
     "12b16074526be9e2f942dc9203c040fb1c570c97df205d128624daf1f9c21dfd"),
    ("Order/Interval/Finset/Basic", 13,
     "b8434a87d5872ea06fdfc047486374af92b2f0bef3719b9cd268b5c6d42de246"),
    ("Order/KrullDimension", 12,
     "9e752e494bd28bbfad084a40acc715adc314b72e7007c14d5f1d8b23f258c089"),
    ("Order/ConditionallyCompleteLattice/Basic", 11,
     "0113852a7ad0327e11e8afea6f6bf48f1dd9e63358e9bea38e2110afb6373b68"),
    ("Algebra/Group/Pointwise/Finset/Scalar", 10,
     "beb0d22533d29597e27b943dea67fd61736c8d61dbe6663db9210bb3c7ccc6f3"),
    ("Algebra/Group/Pointwise/Set/Scalar", 10,
     "386637467e8e5b8864965d3e74b93731f99599e22344123f62750fb48a0072ea"),
    ("Data/Finset/Basic", 10,
     "02dde12ae4a26fd7ea95440465144aa18a501ac161fcc443c2ef1f34c2434d36"),
    ("Data/Set/Lattice/Bounded", 10,
     "cc9d9b698a67fb058dc504c1d4703f50aec7bbf17fe37f621f628cdf58dd44c6"),
)


def configs():
    for start, (family, count, pin) in enumerate(SOURCES):
        path = b.sources.MATHLIB / (family + ".lean")
        b.require(b.sha(path) == pin, f"Changed source {family}")
        goals = [g for g in b.sources.eligible(path.read_text().splitlines())
                 if MATCH.search(g["header"])]
        b.require(len(goals) == count, f"Changed selection in {family}")
        yield dict(split="wrappers", family=family, source="Mathlib." + family.replace("/", "."),
                   sha256=pin, cap=200000, suppliedProof="", unfoldKey=None, predicates=[],
                   goals=[dict(g, offset=start+i) for i, g in enumerate(goals)], repeats=4)


PAIR = b.ROOT / "examples" / "ContinuationPair.lean"


def synthetic():
    goals = list(b.sources.eligible(PAIR.read_text().splitlines()))
    b.require([g["target"] for g in goals] == ["mustRestore", "mustRewrite"], "Changed example")
    return dict(split="pair", family="ContinuationPair", source="examples.ContinuationPair",
                sha256=b.sha(PAIR), cap=200000, suppliedProof="", unfoldKey=None, predicates=[],
                goals=[dict(g, offset=i) for i, g in enumerate(goals)], repeats=4)
