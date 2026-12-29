"""Matched blinding of generated bounds. Build examples.BoundPurchase first.

    python3 -B examples/bound_mechanism.py run OUT1 OUT2
    python3 -B examples/bound_mechanism.py verify OUT1 OUT2

All and Blinded use exactly the same paid opening and copy its whole
charge, including failed attempts. Only All supplies fresh names to simp.
Pass pays the same discovery scan and has no added declarations. Alternate
the two opening orders. Rotate all three proof routes through every position
per request and reverse those cycles on repetition. No later target modifies
the state seen by other targets. Costs are raw Lean heartbeats.
"""
import argparse
import json
import os
from pathlib import Path
from statistics import median
import subprocess

if __package__:
    from . import bound_purchase as bp
else:
    import bound_purchase as bp

b, panel = bp.b, bp.panel
ARMS = ("pass", "all", "blinded")
RUNNER = "examples/BoundMechanism.lean"


def files(key, items, reverse):
    inputs, (mod, line, last) = panel.files(key, items)
    inputs["config.json"] = b.dump(dict(mod=mod, line=line, last=last, reverse=reverse))
    return inputs


def collect(out, key, items, reverse):
    folder = out / key
    data = files(key, items, reverse)
    if (folder / "trials.jsonl").exists():
        return
    folder.mkdir(parents=True, exist_ok=False)
    for name, content in data.items():
        (folder / name).write_text(content)
    p = subprocess.run(["lake", "env", "lean", "-j1", RUNNER], cwd=b.ROOT,
                       env=dict(os.environ, LEAN_NUM_THREADS="1",
                                RATI_BOUND_MECHANISM_DIR=str(folder.resolve())),
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    rows = [json.loads(s[3:]) for s in p.stdout.splitlines() if s.startswith("C1 ")]
    if p.returncode or not rows or rows[-1].get("phase") != "checked":
        (folder / "error.log").write_text(p.stdout)
        raise RuntimeError(f"{folder}: {p.stdout[-1200:]}")
    (folder / "trials.jsonl").write_text("".join(map(b.dump, rows)))
    print("Measured", folder, len(rows), flush=True)


def decode(info, items, rows, reverse):
    """One measured opening is billed to both views of the paid state."""
    n = len(items)
    b.require(n and n == len(info["lines"]) and len(rows) == 6 + 9*n + 1
              and rows[-1] == dict(phase="checked", names=[k for k, _ in items]),
              "Incomplete source check")
    it = iter(rows)
    slots = [[[] for _ in ARMS] for _ in range(3)]
    for rep in range(3):
        for pos in range(2):
            arm = (rep + pos + int(reverse)) % 2
            r = next(it)
            b.require((r["phase"], r["rep"], r["position"], r["arm"]) ==
                      ("open", rep, pos, arm), "Wrong opening order")
            slots[rep][arm].append(r)
        slots[rep][2].append(slots[rep][1][0])
    for i in range(1, n+1):
        for rep in range(3):
            for pos in range(3):
                arm = (i + rep + (2-pos if reverse else pos)) % 3
                r = next(it)
                b.require((r["phase"], r["index"], r["rep"], r["position"], r["arm"]) ==
                          ("step", i, rep, pos, arm), "Wrong proof order")
                slots[rep][arm].append(r)

    old = set(bp.earlier(info)) - {None}

    def read(arm, seq):
        opening, *steps = seq
        paid = opening["helpers"]
        hidden = arm == 2
        normalized = [opening]
        fresh_refs, old_refs, unlisted = [], [], []
        for line, r in zip(info["lines"], steps, strict=True):
            b.require(r["helpers"] == ([] if hidden else paid), "Wrong visible helpers")
            # Record references independently of the selector. Even a name
            # never supplied to simp could in principle occur in the proof.
            refs = set(r["used"])
            b.require(len(refs) == len(r["used"]) and refs <= old | set(paid)
                      and (not refs or r["status"] == "accepted"), "Invalid dependency")
            explicit = {f"ratiMined{i}" for i in r["selected"]} if not hidden else set()
            if new := sorted(refs & set(paid)):
                fresh_refs.append([line, new])
                if other := sorted(set(new) - explicit):
                    unlisted.append([line, other])
            if before := sorted(refs & old):
                old_refs.append([line, before])
            # Feed the original buyer's charge and status checker the actual
            # purchase history, after checking the two distinct views above.
            normalized.append(dict(r, helpers=paid, used=[]))
        flags, cost = bp.account(info, normalized, int(arm != 0), None, None)
        flags.update(used=fresh_refs, old=old_refs, unlisted=unlisted,
                     accepted=[info["lines"][j-1] for j in flags["accepted"]])
        return flags, dict(cost, opening=opening["work"])

    result = {}
    for arm, label in enumerate(ARMS):
        copies = [read(arm, seq[arm]) for seq in slots]
        flags = copies[0][0]
        b.require(all(f == flags for f, _ in copies), "Outcome or dependency drift")
        if arm:
            b.require(all(flags[k] == result["pass"][k] for k in ("rules", "selected")),
                      "Different hint selection")
        bills = [c for _, c in copies]
        result[label] = dict(flags, trials=bills, **{k: median(c[k] for c in bills) for k in bills[0]})
    return result


def read_block(out, key, items, reverse, info):
    folder = out / key
    expected = files(key, items, reverse)
    log = folder / "trials.jsonl"
    b.require(set(folder.iterdir()) == {log, *(folder / name for name in expected)}
              and all((folder / name).read_text() == text for name, text in expected.items()),
              f"Changed input for {key}")
    rows = [json.loads(s) for s in log.read_text().splitlines()]
    return dict(family=info["family"], lines=info["lines"], digest=b.sha(log),
                arms=decode(info, items, rows, reverse))


def summarize(blocks):
    """Differences of whole-block medians. Positive numbers are savings.

    The paired range sums per-block min/max differences across rotations.
    It describes run order sensitivity, without a sampling interpretation.
    """
    totals = {}
    for label in ARMS:
        arms = [block["arms"][label] for block in blocks.values()]
        totals[label] = {k: sum(a[k] for a in arms) for k in
                         ("opening", "setup", "failed", "search", "work")}
        totals[label].update({k: sum(len(a[k]) for a in arms)
                              for k in ("accepted", "used", "old", "unlisted")})

    def contrast(before, after):
        def goals(label):
            return {(k, line) for k, block in blocks.items() for line in block["arms"][label]["accepted"]}
        data = dict(added=sorted(goals(after)-goals(before)), lost=sorted(goals(before)-goals(after)))
        for metric in ("search", "work"):
            pairs = []
            for block in blocks.values():
                arms = block["arms"]
                pairs.append([a[metric]-c[metric] for a, c in zip(
                    arms[before]["trials"], arms[after]["trials"], strict=True)])
            data[metric] = dict(saved=totals[before][metric]-totals[after][metric],
                                low=sum(map(min, pairs)), high=sum(map(max, pairs)))
        return data

    return dict(totals=totals, paid_state=contrast("pass", "blinded"),
                explicit_names=contrast("blinded", "all"), combined=contrast("pass", "all"))


def report(out, reverse, create):
    meta = panel.metadata()
    blocks = {k: read_block(out, k, items, reverse, meta[k]) for k, items in panel.streams()}
    code = ("ProofBenchCore.lean", "SourceReuseCore.lean", "StopTree.lean", "PurchasePolicy.lean",
            "OrderHints.lean", "MinedBoundsCore.lean", "BoundRetrieval.lean", "BoundPurchase.lean",
            "BoundMechanism.lean", "bound_mechanism.py", "bound_purchase.py", "transfer_streams.py")
    data = dict(summary=summarize(blocks), blocks=blocks, reverse=reverse, **bp.ex.environment(code))
    path = out / "results.json"
    bp.ex.persist(path, data, create and not path.exists())
    print(out, b.dump(data["summary"]), flush=True)
    return {k: {a: {f: r[f] for f in ("selected", "rules", "accepted", "status", "used", "old",
                                        "unlisted", "tried", "bought")}
                for a, r in block["arms"].items()} for k, block in blocks.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run", "verify"))
    parser.add_argument("first", type=Path)
    parser.add_argument("second", type=Path)
    args = parser.parse_args()
    outputs = []
    for reverse, out in ((False, args.first), (True, args.second)):
        if args.action == "run":
            for key, items in panel.streams():
                collect(out, key, items, reverse)
        outputs.append(report(out, reverse, args.action == "run"))
    b.require(outputs[0] == outputs[1], "Repeats disagree on proof outcomes or dependencies")
    print("Both runs agree on status, solved statements, attempts and tracked references.")


if __name__ == "__main__":
    main()
