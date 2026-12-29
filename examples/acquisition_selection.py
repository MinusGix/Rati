"""Reproduce the source-only discovery and eligibility checks for acquisition_blocks.

    python3 -B examples/acquisition_selection.py check
    python3 -B examples/acquisition_selection.py discover
    LEAN_NUM_THREADS=1 lake env python3 -B examples/acquisition_selection.py preflight NEW_DIR

The discovery pool depends on which Mathlib modules have been built. The other
commands always use the frozen files, including ineligible proposals. The Lean
runner checks the supplied lemma and every statement from the early snapshot.
It does not try a proof method on any target.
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
    from . import acquisition_blocks as cohort, residual_challenge, residual_confirmation
    from . import residual_sources, residual_wide, residual_wrappers, stop_challenge
else:
    import acquisition_blocks as cohort, residual_challenge, residual_confirmation
    import residual_sources, residual_wide, residual_wrappers, stop_challenge

MATHLIB = cohort.MATHLIB
OBJECTS = MATHLIB.parent / ".lake/build/lib/lean/Mathlib"
TOKEN = re.compile(r"\b[A-Za-z_][A-Za-z_₀-₉0-9']+|[∈∩∪⊔⊓⋃⋂∏∑✶▸∅⊆⋆⁻•⊗⊕↾↿⇑↑↓|*/+^%∣-]")
STOP = set("by iff then else if as True False Prop Type Sort Nat Int Real".split())


def excluded():
    a3 = stop_challenge.bench
    blocks = cohort.residual_blocks
    omit = {f for _, f, *_ in (*residual_challenge.SOURCES, *residual_sources.SOURCES,
                               *residual_confirmation.SOURCES, *residual_wide.SOURCES,
                               *blocks.BLOCKS, *a3.SOURCES, *a3.a2.SOURCES)}
    omit.update(f for f, *_ in (*residual_wrappers.SOURCES, *stop_challenge.SOURCES,
                                 *blocks.reuse_transfer.BLOCKS))
    omit.update(("Data/List/Rotate", "Data/Finset/Card", "Data/Set/Basic",
                 "Data/Finset/Lattice/Basic", "Order/Defs/Lattice", "Data/Finsupp/Order",
                 "Data/DFinsupp/Order"))
    return omit


def score(lines, gs):
    """Prefer repeated lhs tokens, simp declarations and longer runs, before replay."""
    sig = cohort.src.signature(gs[0]["header"], infer=True)
    binders, body = sig.split(":= (", 1)
    if (any(s in body for s in "→∀∃") or not cohort.RELATION.search(body)
            or re.search(r"[({]h\w* +:|Decidable \(", binders)):
        return None
    lhs = cohort.RELATION.split(body, 1)[0]
    tokens = set(TOKEN.findall(lhs)) - STOP
    hits = Counter()
    for g in gs[1:]:
        hits.update(tokens.intersection(TOKEN.findall(g["header"])))
    common = max(hits.values(), default=0)
    if common < 3:
        return None
    intro = " ".join(lines[gs[0]["start"]-1:gs[0]["line"]])
    simp = "simp" in intro.split("theorem")[0].split("lemma")[0]
    return min(common, 6) + simp + min(len(gs) - 6, 2), common


def best(lines):
    """One proposal per file. Ties within the file prefer earlier helpers."""
    runs = [[]]
    for i, line in enumerate(lines, 1):
        if not cohort.INTRO.match(line):
            continue
        try:
            g = cohort.declaration(lines, i)
        except ValueError:
            continue
        if runs[-1] and not cohort.adjacent(lines, runs[-1][-1], g):
            runs.append([])
        runs[-1].append(g)
    picked = None
    for run in runs:
        for i in range(len(run)-5):
            gs = run[i:i+9]
            rank = score(lines, gs)
            if rank is not None and (picked is None or rank > picked[0]):
                picked = (rank, tuple(g["line"] for g in gs))
    return picked


def bucket(family):
    """Give each module directory a first turn. Related directories may share a split group."""
    return "/".join(family.split("/")[:2]) if family.count("/") >= 2 else family.split("/")[0]


def discover():
    omit = excluded()
    choices = []
    for obj in OBJECTS.rglob("*.olean"):
        f = obj.relative_to(OBJECTS).with_suffix("").as_posix()
        path = MATHLIB / (f + ".lean")
        if f in omit or f.split("/")[0] in ("Tactic", "Control") or not path.is_file():
            continue
        data = path.read_bytes()
        lines = data.decode().splitlines()
        if len(lines) > 520:
            continue
        if (picked := best(lines)) is not None:
            (rank, count), numbers = picked
            choices.append((rank, min(count, 6), -len(lines), f, numbers, sha256(data).hexdigest()))
    first, rest, counts = [], [], Counter()
    for row in sorted(choices, reverse=True):
        key = bucket(row[3])
        if counts[key] < 5:
            (first if not counts[key] else rest).append(row)
        counts[key] += 1
    return [(f, numbers, digest) for _, _, _, f, numbers, digest in (first + rest)[:210]]


def check():
    omit = excluded()
    for _, f, numbers, digest, _ in cohort.SCREEN:
        data = (MATHLIB / (f + ".lean")).read_bytes()
        picked = best(data.decode().splitlines())
        if f in omit or sha256(data).hexdigest() != digest or not picked or picked[1] != numbers:
            raise ValueError(f"Selection changed for {f}")


def reason(log):
    text = log.split("uncaught exception: ")[-1]
    for msg, label in (
        ("Helper type mismatch", "helper type"),
        ("Candidate type mismatch", "target type"),
        ("Predicate failed", "predicate"),
        ("Source line ", "source replay"),
        ("Did not find expected command", "cursor"),
        ("Helper requires a proof premise", "premise"),
        ("Invalid action syntax", "syntax"),
    ):
        if text.startswith(msg):
            return label
    raise ValueError(f"Unexpected preflight error: {text[:300]}")


def preflight(out):
    out.mkdir(parents=True, exist_ok=False)
    for _, f, numbers, digest, issue in cohort.SCREEN:
        cfg = cohort.plan(f, numbers, digest)
        path = out / (f.replace("/", ".") + ".json")
        path.write_text(json.dumps(cfg, ensure_ascii=False, indent=2) + "\n")
        cmd = ["lean", "-j1", "--run", "examples/AcquisitionPreflight.lean",
               MATHLIB / (f + ".lean"), path]
        result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                env=dict(os.environ, LEAN_NUM_THREADS="1"), text=True)
        log = result.stdout
        path.with_suffix(".log").write_text(log)
        expected = f"ELIGIBLE {cfg['source']} {len(numbers)-1}"
        if "PANIC" in log or (not result.returncode and expected not in log.splitlines()):
            raise RuntimeError(f"Invalid preflight result for {f}")
        actual = reason(log) if result.returncode else None
        if actual != issue:
            raise ValueError(f"Changed eligibility for {f}: {actual}")
        print(f, actual or "eligible", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check", "discover", "preflight"))
    parser.add_argument("out", nargs="?", type=Path)
    args = parser.parse_args()
    if (args.action == "preflight") != (args.out is not None):
        parser.error("Supply a new log directory only for preflight")
    if args.action == "preflight":
        preflight(args.out)
    elif args.action == "discover":
        selected = discover()
        if set(selected) != {(f, ns, d) for _, f, ns, d, _ in cohort.SCREEN}:
            raise ValueError("Local build cache or selected files differ from the frozen screen")
    else:
        check()


if __name__ == "__main__":
    main()
