"""Post-hoc controlled experiment on the first mixed order record.

    python3 -B examples/join_hints.py run NEW_DIRECTORY
    python3 -B examples/join_hints.py verify DIRECTORY

Never give Lean the original helper proof. Its body is constructed from a
fixed fallback and the three order hints. Each later goal sees the pre-lemma
snapshot with or without precisely that extra theorem.
"""
import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess

if __package__:
    from . import residual_benchmark as b, reuse_transfer
else:
    import residual_benchmark as b
    import reuse_transfer

FAMILY = "Order/Defs/Lattice"
SHA = "ce1d4b791f0ceebb3f2d89d0e71d31f9dd0a81dfb6e36c5b3afa3e646f538581"
LINES = (117, 122, 126, 130, 134, 146, 153, 157, 161, 167, 173, 180, 184, 187,
         190, 194, 198, 202, 206, 210, 214)
HINTS = ("le_sup_left", "le_sup_right", "sup_le")
WIDTH = 8


def plan():
    p = reuse_transfer.plan(FAMILY, "sup_le", LINES, SHA)
    p["suppliedProof"] = " by first | rfl | (solve | simp) | grind [" + ", ".join(HINTS) + "]"
    p["repeats"] = WIDTH
    del p["routes"]
    return p


def run(out, panel="original"):
    out.mkdir(parents=True, exist_ok=False)
    (out / "panel").write_text(panel + "\n")
    config = out / "plan.json"
    config.write_text(b.dump(plan()))
    source = b.sources.MATHLIB / (FAMILY + ".lean")
    raw = subprocess.check_output(
        ["lake", "env", "lean", "-j1", "--run", "examples/JoinHints.lean", source, config.resolve(), panel],
        env=dict(os.environ, LEAN_NUM_THREADS="1"), text=True, cwd=b.ROOT)
    with (out / "trials.jsonl").open("x") as f:
        for line in raw.splitlines():
            if line.startswith("C1 "):
                f.write(b.dump(json.loads(line[3:])))


def decoded(p, trials):
    rows = iter(trials)

    def group(pos):
        charges = [[] for _ in range(WIDTH)]
        phase = "subset" if pos == 0 else "later"
        for rep in range(WIDTH):
            for col in range(WIDTH):
                row = next(rows)
                mask = (pos + rep + col) % WIDTH
                b.require((row["line"], row["phase"], row["repeat"], row["position"], row["mask"])
                          == (LINES[pos], phase, rep, col, mask), "Incorrect hint schedule")
                b.require(not row["bill"]["used"] or (pos != 0 and mask & 1), "Helper leakage")
                charges[mask].append(row["bill"])
        return charges

    subsets = group(0)
    setup = []
    for rep in range(WIDTH):
        row = next(rows)
        b.require((row["line"], row["phase"], row["repeat"]) == (LINES[0], "setup", rep),
                  "Missing helper construction")
        setup.append(row["bill"])
    later = [group(i) for i in range(1, len(p["goals"]))]
    b.require(next(rows, None) is None, "Extra hint trials")
    b.require(b.summary(setup)["ok"] and b.summary(subsets[7])["ok"], "Helper construction failed")
    return subsets, setup, later


def compare(prefix, setup, extra):
    """Price the purchase only at matched or improved proof coverage."""
    def advantages(fee):
        gains = [r["gross"] - fee if not r["lost"] else None for r in prefix]
        mean = str(Fraction(sum(gains), len(gains))) if None not in gains else None
        return dict(gains=gains, uniform_horizon=mean,
                    profitable=[i+1 for i, x in enumerate(gains) if x is not None and x > 0])
    return dict(prefix=prefix, supplied=advantages(setup), searched=advantages(setup+extra))


def analyze(p, trials):
    subsets, setup, later = decoded(p, trials)
    probes = [b.summary(data) for data in subsets]
    fixed = b.summary(setup)
    extra = sum(r["hb"] for r in probes[:7])
    routes = {}
    for mask in range(WIDTH):
        items = [b.summary(group[mask]) for group in later]
        charge = fixed["hb"] if mask & 1 else 0
        paid = sum(r["hb"] for r in items) + charge
        routes[str(mask)] = dict(
            accepted=[n for n, r in zip(LINES[1:], items, strict=True) if r["ok"]],
            used=[n for n, r in zip(LINES[1:], items, strict=True) if r["used"]],
            hb=paid, with_search=paid + (extra if mask & 1 else 0),
            ns=sum(r["ns"] for r in items)+(fixed["ns"] if mask & 1 else 0),
            search_ns=sum(r["ns"] for r in probes[:7]) if mask & 1 else 0, items=items)
    comparisons = {}
    for before in range(0, WIDTH, 2):
        a, c = routes[str(before)], routes[str(before+1)]
        prefix, lost, added, gross = [], 0, 0, 0
        for direct, assisted in zip(a["items"], c["items"], strict=True):
            lost += direct["ok"] and not assisted["ok"]
            added += assisted["ok"] and not direct["ok"]
            gross += direct["hb"] - assisted["hb"]
            prefix.append(dict(lost=lost, added=added, gross=gross))
        # The 8 runs share a single file and are not independent blocks.
        by_repeat = [sum(g[before][i]["heartbeats"] - g[before+1][i]["heartbeats"] for g in later)
                     - setup[i]["heartbeats"] - sum(g[i]["heartbeats"] for g in subsets[:7])
                     for i in range(WIDTH)]
        comparisons[str(before)] = dict(compare(prefix, fixed["hb"], extra),
                                        searched_by_repeat=by_repeat)
    return dict(subsets=probes, setup=fixed, extra=extra, routes=routes, comparisons=comparisons)


def verify(out, create=False):
    p = plan()
    b.require((out / "plan.json").read_text() == b.dump(p), "Changed join plan")
    panel = (out / "panel").read_text().strip()
    b.require(panel in ("original", "followup"), "Unknown panel")
    log = out / "trials.jsonl"
    result = analyze(p, [json.loads(s) for s in log.read_text().splitlines()])
    if panel == "followup":
        checked = subprocess.check_output(
            ["lake", "env", "lean", "-j1", "--run", "examples/JoinReceipts.lean", log.resolve()],
            text=True, cwd=b.ROOT)
        pair = result["comparisons"]["4"]
        b.require(json.loads(checked) == dict(
            nominated=pair["supplied"]["gains"], searched=pair["searched"]["gains"],
            setup=result["setup"]["hb"], extra=result["extra"], uses=len(result["routes"]["5"]["used"])),
            "Lean and Python disagree on the join ledger")
    result.update(panel=panel, sha256=b.sha(log))
    summary = out / "summary.json"
    if create:
        with summary.open("x") as f:
            f.write(b.dump(result))
    b.require(summary.read_text() == b.dump(result), "Changed join result")
    print(panel, "helper subsets", [i for i, r in enumerate(result["subsets"]) if r["ok"]],
          "setup", result["setup"]["hb"], "search", result["extra"])
    for mask, r in result["routes"].items():
        print(mask, len(r["accepted"]), "proofs,", len(r["used"]), "uses,",
              r["hb"], "raw,", r["with_search"], "including search")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run", "verify"))
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    for panel in ("original", "followup"):
        out = args.out / panel
        if args.action == "run":
            run(out, panel)
        verify(out, create=args.action == "run")


if __name__ == "__main__":
    main()
