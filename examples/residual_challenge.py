"""Frozen stress sample for a stopping rule based on order relations.

    python3 -B examples/residual_challenge.py

Select on statement text alone, before simplification. The resulting sample
can include statements without multiple comparisons on the residual goal.
"""
from hashlib import sha256
import json
import re

if __package__:
    from . import residual_sources as src
else:
    import residual_sources as src

MATHLIB = src.MATHLIB
GOALS = 10


def multiple(header):
    """Count whitespace-delimited signs in binders and conclusion, ignoring arrows."""
    return (len(re.findall(r"(?<!\S)[≤≥<>](?!\S)", header)) >= 2
            and not re.search(r'⟨|⟩|//|"|\b(?:Subtype|by|do|have|let)\b', header))


# Split, relative Mathlib module, count after both filters, SHA-256 of source.
SOURCES = (
    ("challenge", "Data/Nat/Cast/Order/Basic", 9,
     "fe74ef9cfe4603e3c21ceac41c1b5a17f2ea2967489037b62087aace87d21fd9"),
    ("challenge", "Data/Fin/SuccPred", 13,
     "9b62e342a8f85aad00f5f8512e4c44ebaf6449fc42f5a2dcc8b3d32df3d0d015"),
    ("challenge", "Data/PNat/Basic", 9,
     "627976a9d10812e55976112d30ac9de0a6c08f46ff872e0d06efc08ffe282871"),
    ("challenge", "Data/ENat/Basic", 12,
     "7049dd373245ac3a440aa78d5305dfca83c8e2aa0a6c1812fcbc5b1f6721ee14"),
    ("challenge", "Order/Defs/LinearOrder", 20,
     "25744c3dd45882124c46baf95367729fa1cf4bc9f7e6bb43ec4d5c99bb5f96e6"),
    ("challenge", "Order/Defs/Lattice", 10,
     "ce1d4b791f0ceebb3f2d89d0e71d31f9dd0a81dfb6e36c5b3afa3e646f538581"),
    ("challenge", "Order/CompleteLattice/Defs", 13,
     "fcf2fc4b80bd9a25ffd267ffbed5838dbb800f9434aa1e462d68e1b13f09193d"),
    ("challenge", "Order/Interval/Set/Basic", 14,
     "4ba9083c0d02c579c14bbbf3451bca15f926f15fe3f595f3c028bfed9e216098"),
    ("challenge", "Order/Lattice/Nat", 16,
     "1e3a5f2ff1efa38926bfafb88d168b1495a5b01c6fd77e83efaf401eff26f6ed"),
    ("challenge", "Algebra/Order/Sub/Unbundled/Basic", 17,
     "6a30ed3b285be6ea5f4005a2fdbbe100cd901131f23a57343490aa6b17e70555"),
    ("challenge", "Algebra/Order/Group/Unbundled/Abs", 11,
     "574421adeb1391adcc9008c7e4a7981b2b444416f5d63ecf3ec48a4454851463"),
    ("challenge", "Algebra/Order/Ring/Unbundled/Rat", 13,
     "6a08ad2019bcf661cf160cb9295a9ab3a89456cc4a95daf570305537447e3cbb"),
    ("challenge", "Algebra/Order/Pi", 12,
     "90e64bdff27b096c204d1fc0c062299976e276fa574c4699ce00d09ac454b92d"),
    ("challenge", "Algebra/Order/SuccPred", 15,
     "b3895c00ffe0ed33f57add293f5dcc210f16b5ede3e9f5be6a8a5c13622275bb"),
)


def entries():
    """Yield up to ten evenly spaced ordinary statements per pinned file."""
    for number, (split, family, count, digest) in enumerate(SOURCES):
        data = (MATHLIB / f"{family}.lean").read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Source changed: {family}")
        pool = [g for g in src.eligible(data.decode().splitlines()) if multiple(g["header"])]
        if len(pool) != count:
            raise ValueError(f"Eligibility changed: {family}")
        sampled = src.spaced(pool, min(GOALS, count))
        yield split, family, [dict(g, offset=number + i) for i, g in enumerate(sampled)]


if __name__ == "__main__":
    for spec, (split, family, goals) in zip(SOURCES, entries(), strict=True):
        print(json.dumps(dict(split=split, family=family, source_sha256=spec[3], goals=goals),
                         ensure_ascii=False))
