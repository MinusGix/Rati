"""Ordinary held-out statements for comparing proof continuations.

    python3 -B examples/residual_confirmation.py

Take sixteen evenly spaced declarations per pinned file. There is no
stratification by notation, residual state or behavior of a proof method.
"""
from hashlib import sha256
import json

if __package__:
    from . import residual_sources as src
else:
    import residual_sources as src

MATHLIB = src.MATHLIB
GOALS = 16

# Split, relative Mathlib module, eligible statement count, SHA-256 of source.
SOURCES = (
    ("confirmation", "Data/List/Duplicate", 19,
     "2a7af7ff7df452bec69f6fea50d626d5eeb81b9a06a86e10e68da990d698d4bf"),
    ("confirmation", "Data/Finset/Filter", 19,
     "5389c4960909fc70a69792801906aa7ed6de59ba4911d1e4499fc05e9629e772"),
    ("confirmation", "Data/Nat/GCD/Basic", 41,
     "c5af53ae1ccd372411e00a41e9db6d64d23f63a50b487bbd55f1f7886ebaf7fa"),
    ("confirmation", "Data/Rat/Defs", 40,
     "a376bd98a2fe458e85a132449ae3becfab34e6325b267166ccd298243d65a662"),
    ("confirmation", "Order/Lex", 16,
     "8cf96eec65b91cf991965c551b157e79e4e46bcfabd6f1eba2bf125cab82187f"),
    ("confirmation", "Order/GaloisConnection/Defs", 17,
     "c9a748f2cfd3b10ad6d1b75ee9f37cbb9c15f76abee9d6913fddd15f8fe75ca5"),
    ("confirmation", "Order/Filter/Cofinite", 19,
     "c922b9f8c04df27a9554d939a71f494cb0f40cc666079a6037f91ea70cb3d2cf"),
    ("confirmation", "Algebra/Ring/NegOnePow", 16,
     "f97facfacc461effe8082c4baa41efedfe879461a4ccfd9717ec903003b39da1"),
    ("confirmation", "Algebra/Group/Fin/Tuple", 16,
     "290090cbdcc98596ae96672ca878aa5ee8fb7d3b0931af394713723bc2d2087f"),
    ("confirmation", "Algebra/Polynomial/Degree/SmallDegree", 23,
     "1dcf0d01022f8a08cf3f84e6cd3471826f0ba1bfd64135c1650c93289214a64c"),
    ("confirmation", "Logic/Equiv/Defs", 53,
     "0ef6a13f9f3c01db9bbdfdc0a4844002e7f092eb4bc7d5e4f6416ad0a63decd0"),
    ("confirmation", "Logic/Equiv/Option", 18,
     "9e04ad49eb7f753a9ea1ca0ae713aa584a632c69590b36a6f4d2fbbcad63482b"),
)


def entries():
    """Yield the fixed confirmation panel in file and declaration order."""
    for number, (split, family, count, digest) in enumerate(SOURCES):
        data = (MATHLIB / f"{family}.lean").read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Source changed: {family}")
        pool = list(src.eligible(data.decode().splitlines()))
        if len(pool) != count or count < GOALS:
            raise ValueError(f"Eligibility changed: {family}")
        sampled = src.spaced(pool, GOALS)
        yield split, family, [dict(g, offset=number + i) for i, g in enumerate(sampled)]


if __name__ == "__main__":
    for spec, (split, family, goals) in zip(SOURCES, entries(), strict=True):
        print(json.dumps(dict(split=split, family=family, source_sha256=spec[3], goals=goals),
                         ensure_ascii=False))
