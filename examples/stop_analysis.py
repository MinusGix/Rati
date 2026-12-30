"""Audit a frozen A3 experiment, starting from the actual Lean trials.

    python3 examples/stop_analysis.py DATA TEST_DIRECTORY [--json]

All arithmetic on costs uses per-goal medians and raw Lean heartbeats.
The table converts them to configured heartbeats.
"""
import argparse
from dataclasses import dataclass
import json
from math import comb
from pathlib import Path
from statistics import median

if __package__:
    from . import stop_policy as fit
else:
    import stop_policy as fit


@dataclass(frozen=True)
class Attempt:
    accepted: bool
    work: int
    ns: int
    decision: int = 0


@dataclass(frozen=True)
class Paired:
    staged: fit.Goal
    fused: Attempt
    prefix: Attempt
    single: Attempt
    allow: bool


def paired(data, test):
    """Check training provenance and both implementations against the same rule."""
    tree, selection = fit.freeze(data)
    stored = data / "frozen"
    if ((stored / "policy.json").read_bytes() != fit.pack(tree)
            or json.loads((stored / "selection.json").read_text()) != selection):
        raise ValueError("Frozen files do not match development measurements")
    digest = selection["policy_sha256"]
    staged = fit.read_split(test, "test", tree, digest)
    single = fit.trials(test, "test", tree, digest, single=True)
    pairs = []
    for g, (family, line, runs) in zip(staged, single, strict=True):
        if (g.family, g.line) != (family, line):
            raise ValueError("Cannot match source goals")

        def measure(method):
            trials = runs[method]
            return Attempt(trials[0]["status"] == "accepted", *(
                median(r[k] for r in trials) for k in ("heartbeats", "wall_ns", "decision_hb")))

        p = Paired(g, *map(measure, fit.bench.SINGLE), runs["single"][0]["allowed"])
        if (g.fused.accepted != p.fused.accepted or g.always.prefix_ok != p.prefix.accepted
                or (not p.prefix.accepted and g.policy.continued != p.allow)
                or p.single.accepted != (p.fused if p.allow else p.prefix).accepted):
            raise ValueError(f"Contradictory outcomes or decisions at {g.key}")
        pairs.append(p)
    return selection, pairs


def blind(deltas, costly, k):
    """Uniformly skip k opportunities without replacement. No selector cost.

    'costly' marks the opportunities that would lose a proof if skipped.
    The probabilities describe only this finite population.
    """
    n, m = len(deltas), sum(costly)
    if n != len(costly) or not 0 <= k <= n:
        raise ValueError("Invalid sample or skip count")
    return dict(n=n, useful=m, k=k, no_loss=comb(n - m, k) / comb(n, k),
                expected_lost=k * m / n if n else 0,
                expected_saved_hb=k * sum(deltas) / n if n else 0)


def compare(pairs, cutoff):
    """The cutoff is in configured heartbeats. All returned costs are raw."""
    ids = [p.staged.key for p in pairs]
    if not pairs or len(set(ids)) != len(ids):
        raise ValueError("Expected a nonempty list of unique matched goals")
    trials = dict(fused=[p.fused for p in pairs], prefix=[p.prefix for p in pairs],
                  single=[p.single for p in pairs], staged_fused=[p.staged.fused for p in pairs],
                  always=[p.staged.always for p in pairs], policy=[p.staged.policy for p in pairs])
    reference = {i for i, r in zip(ids, trials["fused"], strict=True) if r.accepted}

    def totals(rows, timed=True):
        solved = {i for i, r in zip(ids, rows, strict=True) if r.accepted}
        return dict(accepted=len(solved), lost=sorted(reference - solved),
                    gained=sorted(solved - reference), raw_hb=sum(r.work for r in rows),
                    decision_hb=sum(r.decision for r in rows),
                    ns=sum(r.ns for r in rows) if timed else None)

    arms = {k: totals(v) for k, v in trials.items()}
    # Two offline comparisons. Neither can be read as a measured implementation.
    cap = cutoff * 1000
    arms["cutoff"] = totals([Attempt(p.fused.accepted and p.fused.work <= cap,
                                     min(cap, p.fused.work), 0) for p in pairs], False)
    # Goal identity is known to this oracle. Never lose a fused proof.
    arms["oracle"] = totals([p.fused if (p.fused.work <= p.prefix.work or
                                         (p.fused.accepted and not p.prefix.accepted))
                             else p.prefix for p in pairs], False)
    misses = [p for p in pairs if not p.prefix.accepted]
    stopped = [p for p in misses if not p.allow]
    rescues = [p.staged.key for p in misses if p.fused.accepted]

    def deltas(pool):
        return [p.fused.work - p.prefix.work for p in pool]

    return dict(goals=len(ids), arms=arms, accepted=sorted(reference), rescues=rescues,
                stopped=[p.staged.key for p in stopped],
                suppressed=[p.staged.key for p in pairs if not p.allow],
                staged_grind_avoided_hb=sum(p.staged.always.grind for p in stopped),
                matched_prefix_failures=blind(deltas(misses), [p.fused.accepted for p in misses],
                                              len(stopped)),
                matched_all=blind(deltas(pairs), [p.fused.accepted and not p.prefix.accepted
                                                  for p in pairs],
                                  sum(not p.allow for p in pairs)),
                restart_hb=arms["always"]["raw_hb"] - arms["staged_fused"]["raw_hb"],
                staged_saved_hb=arms["always"]["raw_hb"] - arms["policy"]["raw_hb"],
                single_saved_hb=arms["fused"]["raw_hb"] - arms["single"]["raw_hb"])


def analyze(data, test):
    selection, pairs = paired(data, test)
    cutoff = selection["fused_cutoff"]
    files = {}
    for f in sorted({p.staged.family for p in pairs}):
        files[f] = compare([p for p in pairs if p.staged.family == f], cutoff)
    return dict(policy_sha256=selection["policy_sha256"], cutoff=cutoff,
                total=compare(pairs, cutoff), files=files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("test", type=Path)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    result = analyze(args.data, args.test)
    if args.json:
        print(json.dumps(result, indent=2))
        return
    total = result["total"]
    print("method        accepted   lost   gained     work    decision      ms")
    for m, r in total["arms"].items():
        ms = "-" if r["ns"] is None else f'{r["ns"]/1e6:.1f}'
        print(f'{m:<14}{r["accepted"]:8}{len(r["lost"]):7}{len(r["gained"]):9}'
              f'{r["raw_hb"]/1000:10.2f}{r["decision_hb"]/1000:10.2f}{ms:>8}')
    print("Grind rescues", total["rescues"])
    print("Stopped after prefix", total["stopped"])
    for label in ("matched_prefix_failures", "matched_all"):
        r = total[label]
        print(f'Skip {r["k"]} of {r["n"]} uniformly, chance of no loss {r["no_loss"]:.2%}, '
              f'expected gross saving {r["expected_saved_hb"]/1000:.2f}')


if __name__ == "__main__":
    main()
