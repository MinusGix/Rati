"""Freeze ordinary Lean statement headers for residual proof search.

`python3 -B examples/residual_sources.py` prints one JSON record per file.
The input to a policy is the anonymous header. Names, positions and source
digests identify replay targets only. Never select on the original proof.
"""
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
MATHLIB = ROOT / ".lake/packages/mathlib/Mathlib"
GOALS = 18
STRESS = 6
INTRO = re.compile(r"^(?:@\[.*?\] )?(?:theorem|lemma) (\S+) ")
SIGNATURE = re.compile(r"(?: [({\[].*[)}\]])? : .+")


def eligible(lines):
    for i, line in enumerate(lines):
        m = INTRO.match(line)
        if not m:
            continue
        target = m[1]
        header, boundary, _ = line[m.end() - 1:].partition(" :=")
        if not boundary or not SIGNATURE.fullmatch(header):
            continue
        if (any(s in target for s in ("«", "»", ".{"))
                or any(s in header for s in (": have", ": let", "--", "/-"))):
            continue
        start = i
        while (start and lines[start - 1].startswith("@[") and lines[start - 1].endswith("]")
               and not INTRO.match(lines[start - 1])):
            start -= 1
        if start and lines[start - 1].endswith(("-/", " in", "-/]")):
            continue
        yield dict(line=i + 1, start=start + 1, target=target, header=header)


def stress(goal):
    """Count literal characters, including those in set and interval notation."""
    return goal["header"].count("{") + goal["header"].count("[") >= 2


def spaced(group, k):
    if k == 1:
        return [group[len(group) // 2]]
    return [group[i * (len(group) - 1) // (k - 1)] for i in range(k)]


def select(pool, number):
    """Reserve up to six places for the old gate's stop region, fill unused slots."""
    unusual = [g for g in pool if stress(g)]
    ordinary = [g for g in pool if not stress(g)]
    size = min(GOALS, len(pool))
    k = max(size - len(ordinary), min(STRESS, len(unusual)))
    chosen = spaced(unusual, k) + spaced(ordinary, size - k)
    chosen.sort(key=lambda g: g["line"])
    return [dict(g, offset=number + i) for i, g in enumerate(chosen)]


# Split, relative Mathlib module, eligible statement count, SHA-256 of the source.
SOURCES = (
    ("train", "Data/Set/Subsingleton", 50,
     "77c5821f06f3d1e24fdd737877f3a4cddc7af9fa2f1a29c93e51fb1b9dd09f4b"),
    ("train", "Data/Set/Prod", 119,
     "5b5928c8a16bf024be8e28ef6942865b479ece4b84a2b378f5438936fbeac14c"),
    ("train", "Data/Int/Init", 40,
     "e923dc059318d889d156e128496afc589ccc4318122a3ea9e3de16c32b618dc9"),
    ("train", "Data/Nat/BinaryRec", 16,
     "d8766366141e599a4f90e859fae9285f910b50c0fe3cd3a07c57d666d6f0aae9"),
    ("train", "Order/Compare", 22,
     "2a1b09abbc7d20f75a832fc47d1b6014f606938ad1b3db8c9e2bf545fdaca0d4"),
    ("train", "Order/Max", 26,
     "688409fe65276176aece9a1d3ea60107d45488e16d19a420f9f3b63329792ea8"),
    ("train", "Logic/Function/Basic", 79,
     "2b729a3dad901e1de549e9e092bcc0bfb33f732f8c5f8a01c6501bf22ffd790f"),
    ("train", "Logic/Equiv/Basic", 41,
     "7216d9252373da34b1b5afee778c4a9934bdd3293894d20521f1a51480aff77d"),
    ("train", "Algebra/Ring/Basic", 24,
     "423f137bec8b26543640ed189c09c550f415bc341fcc61b140c67785bd944cb5"),
    ("train", "Algebra/Group/Even", 18,
     "66fb0a9c30f82497d75f0a6cf9f05ea531b2e8fabdc97f5e51693aa67f1936d3"),
    ("val", "Data/Set/Function", 171,
     "69ecd4a0ac48889b296f701e18e9c8c3ee9969337f36c5d2fdc7b35e840002d1"),
    ("val", "Data/Nat/Log", 50,
     "086ae44bb3a6e5a3a38e7ed2d2e85dac9cd0ab27a9d83b676fec9c790460b91d"),
    ("val", "Order/Directed", 19,
     "4131db1c1f2000350266359688812cc4351996d39935eff13040e208011f3b20"),
    ("val", "Order/Interval/Set/LinearOrder", 105,
     "57706e0630842f683bcde812a6127f78a115b40a219b0ca92ca14476f3ab3191"),
    ("val", "Logic/Embedding/Basic", 20,
     "32b4458b11a4be10030fdd4040ffb2feaf1b48808917a7b8701715c50cc1d7eb"),
    ("val", "Algebra/Ring/Parity", 91,
     "195115c3b9c8b4062a6e5af5a2fe186aa7e3ea9b86508c30c862ac2637ede433"),
    ("test", "Data/Set/Semiring", 31,
     "35ee14ae4761f89993f5c9c1226647ca83de0609a6ca2b822eeb0dc5fbd6c334"),
    ("test", "Data/Set/Subset", 25,
     "f17e0071777dc14fab0db9bb5a35dda17178491e0e1c737d5b18761c449dc7bb"),
    ("test", "Data/Int/Interval", 15,
     "dc5dc6da4e8af7d0901ec399d66a9f1a2fa222d6206a95c274be961d6c0b7bf9"),
    ("test", "Data/Nat/Pairing", 16,
     "2c332226ddaef8b73b33637a7879ce232bef56eaf115024d9af25cd733bb8e8e"),
    ("test", "Order/Antichain", 28,
     "2c13d3367da12df5d098caaa336caa82004a064dfef90752dd695c6cc4eafa0d"),
    ("test", "Order/Minimal", 58,
     "e301dc1f9ef77765589f83d81ee0f3df4c0bc823b10a1b03ac62917b85f6c723"),
    ("test", "Order/Interval/Set/Disjoint", 32,
     "d390b90ca89785337bdba7ad85b4b45d047979ce59d750d1fcc05ac8524daafb"),
    ("test", "Logic/Encodable/Basic", 36,
     "938d61280ff48cac5501b4f573523e0ccca0bb7fb986bac4ee175973c9dbbf7b"),
    ("test", "Logic/Equiv/Set", 21,
     "99d4983edf082974a7246b33d403004afda99d5f28916704731765cc0bde08da"),
    ("test", "Algebra/Order/Monoid/Unbundled/Pow", 32,
     "ef426409e797ff385f8dd052ebf8a77dc2364c6e72ced9d3eb16274586abacad"),
    ("test", "Algebra/Group/Conj", 25,
     "f86c3c8d6e2591e891a8220ada4644769ea89a501620965197a1cf6e3442c498"),
    ("test", "Algebra/Order/Ring/Abs", 47,
     "a29e0510dcec3e8bab3d34761626bcbee57c1b003460911d636ba57d41b96608"),
)


def entries():
    """Yield (split, family, goals) in frozen file and declaration order."""
    for i, (split, family, count, digest) in enumerate(SOURCES):
        data = (MATHLIB / f"{family}.lean").read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Source changed: {family}")
        pool = list(eligible(data.decode().splitlines()))
        if family == "Algebra/Ring/Parity":
            # These anonymous signatures coincide, up to whitespace, with
            # earlier A3 examples in Algebra/Ring/Int/Parity.
            pool = [g for g in pool if g["line"] not in {202, 273, 275, 302, 314, 329}]
        if len(pool) != count:
            raise ValueError(f"Eligibility changed: {family}")
        yield split, family, select(pool, i)


if __name__ == "__main__":
    for spec, (split, family, goals) in zip(SOURCES, entries(), strict=True):
        print(json.dumps(dict(split=split, family=family, source_sha256=spec[3], goals=goals),
                         ensure_ascii=False))
