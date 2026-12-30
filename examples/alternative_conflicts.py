"""Retrospective signal conflicts in the definition and purchase replay.

    python3 -B examples/alternative_conflicts.py write REPLAY
    python3 -B examples/alternative_conflicts.py verify REPLAY

All values are raw heartbeats over Direct at the original price, including
the two activation fees and omitting dispatch. The features were chosen
after inspecting conflicts. No deployed policy changes. Certificate numbers
are zero-based indices in conflict-cases.json.
"""
import argparse
import csv
from dataclasses import replace
import json
from pathlib import Path
from typing import NamedTuple

if __package__:
    from . import alternative_replay as replay
else:
    import alternative_replay as replay

trial, ap, b = replay.study.trial, replay.ap, replay.b
PANELS = (*replay.study.PRIOR, "third")
SPLITS = dict(coarse=1, early=2, equivalence=2, both=4, literal=2, prefix=2)
TARGET = 6


class Block(NamedTuple):
    file: ap.File
    headers: tuple
    access: tuple


def access(q, passed):
    """Exclusive access among the three commands after excluding free Pass proofs."""
    if q.solved[0] or passed:
        return "free"
    if q.solved[1] and q.solved[2]:
        return "both"
    return "expand" if q.solved[1] else "buy" if q.solved[2] else "neither"


def load(folder):
    """Align the replay to source order, including requests with no successful command."""
    policies = json.loads((folder / "policy.json").read_bytes())
    trial.validate(policies)
    b.require(policies, "Missing frozen policies")
    original = policies[ap.LIVE.index("joint")]
    dev = trial.previous.development()
    cases = {name: [c for c in dev if c["split"] == name] for name in ("train", "val")}
    cases.update((name, trial.prior_cases(name)) for name in trial.PANELS)
    cases["third"] = trial.fresh.cases()
    data = {}
    path = folder / "requests.csv"
    with path.open(newline="", encoding="utf-8") as ledger, path.open(newline="", encoding="utf-8") as extra:
        status = csv.DictReader(extra)
        for name, files in zip(PANELS, replay.panels(ledger), strict=True):
            data[name] = []
            for f, case in zip(files, cases[name], strict=True):
                b.require(f.family == case["family"], "Unexpected source file")
                offer, *goals = case["plan"]["goals"]
                modes = []
                for j, (q, g) in enumerate(zip(f.requests, goals, strict=True), 1):
                    row = next(status)
                    mode = access(q, replay.bit(row["proved_pass"]))
                    action = original[q.label]
                    b.require(q.line == g["line"] and
                              q.label == ap.act.signal(2, offer["header"], g["header"], j) and
                              mode == row["beyond_direct_pass"] and
                              row["joint"] == ap.FIXED[action] and
                              replay.bit(row["joint_proved"]) == q.solved[action],
                              "Original signal, access or decision changed")
                    modes.append(mode)
                data[name].append(Block(f, tuple(g["header"] for g in goals), tuple(modes)))
        b.require(next(status, None) is None, "Extra requests")
    return data, original


def conflicts(block):
    qs = block.file.requests
    return [dict(label=x.label, expand=x.line, buy=y.line)
            for x, a in zip(qs, block.access, strict=True) if a == "expand"
            for y, c in zip(qs, block.access, strict=True) if c == "buy" and x.label == y.label]


def feature(kind, j, header):
    """Low bit is early, high bit is equivalence in the existing two-bit split."""
    if kind == "literal":
        return int("∉" in header)
    if kind == "prefix":
        return int("∉" in ap.act.lhs(header))
    early, iff = int(j <= 2), int("↔" in header)
    return dict(coarse=0, early=early, equivalence=iff, both=early+2*iff)[kind]


def score(blocks, choices):
    """Charge each resource once on the full file, regardless of request order."""
    solved = set()
    net = lookup = setup = 0
    for block, actions in zip(blocks, choices, strict=True):
        f = block.file
        lookup += f.lookup if 1 in actions else 0
        setup += f.setup if 2 in actions else 0
        for q, a in zip(f.requests, actions, strict=True):
            net += q.gain(a)
            if q.solved[a]:
                solved.add((f.family, q.line))
    return dict(net=net-lookup-setup, lookup=lookup, setup=setup, proofs=solved)


def contrast(actual, base):
    return dict(net=actual["net"]-base["net"],
                added=sorted(actual["proofs"]-base["proofs"]),
                lost=sorted(base["proofs"]-actual["proofs"]))


def result(actual, direct):
    return dict(contrast(actual, direct), solved=len(actual["proofs"]),
                lookup=actual["lookup"], setup=actual["setup"])


def hindsight(block, fits):
    """Fit one file at a time. Compact occupied labels in numeric order.

    This preserves the tie order and leaves unused slots at Direct in the
    16-column checker. Giving each request its own label removes sharing of
    decisions while preserving sharing of activation charges.
    """
    f = block.file
    direct = score([block], [[0]*len(f.requests)])
    rules = {}
    for kind in (*SPLITS, "unrestricted"):
        labels = [j-1 if kind == "unrestricted" else q.label + ap.WIDTH*feature(kind, j, h)
                  for j, (q, h) in enumerate(zip(f.requests, block.headers, strict=True), 1)]
        keys = sorted(set(labels))
        b.require(len(keys) <= ap.WIDTH, "Too many labels on one file")
        reqs = tuple(replace(q, label=keys.index(k)) for q, k in zip(f.requests, labels, strict=True))
        fits.append(ap.fit([replace(f, requests=reqs)]))
        opt = fits[-1]["joint"]
        actions = [opt["actions"][q.label] for q in reqs]
        actual = score([block], [actions])
        b.require(actual["net"] == opt["value"], "File-specific charge mismatch")
        rules[kind] = dict(result(actual, direct), certificate=len(fits)-1, labels=labels,
                           actions=[ap.FIXED[a] for a in actions])
    return rules


def conditional(blocks, original, kind):
    """Reduce to decisions on signal 6. Other labels contribute a constant.

    Files without signal 6 have no variable part. An activation elsewhere
    in a file makes that same resource free in the variable part only.
    """
    variable = []
    for f, headers, _ in blocks:
        fixed = {original[q.label] for q in f.requests if q.label != TARGET}
        reqs = tuple(replace(q, label=feature(kind, j, h))
                     for j, (q, h) in enumerate(zip(f.requests, headers, strict=True), 1)
                     if q.label == TARGET)
        if reqs:
            variable.append(replace(f, requests=reqs, lookup=0 if 1 in fixed else f.lookup,
                                    setup=0 if 2 in fixed else f.setup))
    return variable


def apply_rule(blocks, original, kind, actions):
    choices = []
    for f, headers, _ in blocks:
        choices.append([actions[feature(kind, j, h)] if q.label == TARGET else original[q.label]
                        for j, (q, h) in enumerate(zip(f.requests, headers, strict=True), 1)])
    return score(blocks, choices)


def references(blocks, original):
    direct = score(blocks, [[0]*len(f.requests) for f, _, _ in blocks])
    base = apply_rule(blocks, original, "coarse", [original[TARGET]])
    replayed = ap.simulate([b.file for b in blocks], original)
    b.require(all(base[k] == replayed[k] for k in ("net", "setup", "lookup")),
              "Reconstructed Joint bill changed")
    constant = apply_rule(blocks, original, "coarse", [0])
    return direct, base, constant


def refine(data, original, kind, refs, fits):
    """Train on all training files. Lookup disallows Buy only at signal 6."""
    fit = ap.fit(conditional(data["train"], original, kind))
    fits.append(fit)
    plans = {key: fit[key]["actions"][:SPLITS[kind]] for key in ("joint", "lookup")}
    if kind == "coarse":
        b.require(plans["joint"] == [original[TARGET]], "Original fit changed")
    panels = {}
    for name, blocks in data.items():
        direct, base, constant = refs[name]
        variable = conditional(blocks, original, kind)
        scores = {}
        for key, actions in plans.items():
            actual = apply_rule(blocks, original, kind, actions)
            extra = ap.simulate(variable, fit[key]["actions"])["net"] if variable else 0
            b.require(actual["net"] == constant["net"]+extra and
                      (name != "train" or extra == fit[key]["value"]), "Conditional charge mismatch")
            scores[key] = actual
        items = {key: dict(result(s, direct), vs_original=contrast(s, base))
                 for key, s in scores.items()}
        counts = [0]*SPLITS[kind]
        for f in variable:
            for q in f.requests:
                counts[q.label] += 1
        panels[name] = dict(items, counts=counts,
                            joint_vs_lookup=contrast(scores["joint"], scores["lookup"]))
    return dict(certificate=len(fits)-1, panels=panels,
                actions={k: [ap.FIXED[a] for a in plan] for k, plan in plans.items()})


def analyze(data, original):
    fits = [ap.fit([block.file for block in data["train"]])]
    b.require(fits[0]["joint"]["actions"] == original, "Cannot reconstruct the frozen Joint fit")
    collisions = []
    for name, blocks in data.items():
        for block in blocks:
            pairs = conflicts(block)
            if pairs:
                f = block.file
                rows = [dict(line=q.line, label=q.label, header=h, access=mode)
                        for q, h, mode in zip(f.requests, block.headers, block.access, strict=True)]
                rules = hindsight(block, fits)
                positions = {q.line: j for j, q in enumerate(f.requests)}
                for pair in pairs:
                    x, y = positions[pair["expand"]], positions[pair["buy"]]
                    pair["separated"] = [k for k, r in rules.items() if r["labels"][x] != r["labels"][y]]
                    pair["solved_both"] = [k for k, r in rules.items()
                                           if r["actions"][x] == "expand" and r["actions"][y] == "buy"]
                collisions.append(dict(panel=name, family=f.family, pairs=pairs, requests=rows, rules=rules))
    refs = {name: references(blocks, original) for name, blocks in data.items()}
    panels = {}
    for name, blocks in data.items():
        direct, base, constant = refs[name]
        panels[name] = dict(files=len(blocks), requests=sum(len(b.file.requests) for b in blocks),
                            variable_files=len(conditional(blocks, original, "coarse")),
                            original=result(base, direct), constant=result(constant, direct))
    rules = {k: refine(data, original, k, refs, fits) for k in SPLITS}
    return dict(price_raw=ap.PRICE, target=TARGET, original=original, original_certificate=0,
                panels=panels, conflicts=collisions, refinements=rules), fits


def run(root, create):
    folder = root / "alternative"
    data, original = load(folder)
    report, fits = analyze(data, original)
    report["requests_sha256"] = b.sha(folder / "requests.csv")
    path = folder / "conflict-cases.json"
    trial.ex.persist(path, fits, create)
    trial.certify(path)
    trial.ex.persist(folder / "conflicts.json", report, create)
    print(len(fits), "checked fits,", len(report["conflicts"]), "conflicting files,",
          sum(len(x["pairs"]) for x in report["conflicts"]), "pairs")
    print("Training refinements at signal 6. Net changes in configured heartbeats before dispatch")
    for name, item in report["refinements"].items():
        gains = [item["panels"][k]["joint"]["vs_original"]["net"]/1000 for k in PANELS]
        print(name, item["actions"]["joint"], dict(zip(PANELS, gains, strict=True)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("mode", choices=("write", "verify"))
    parser.add_argument("root", type=Path)
    args = parser.parse_args()
    run(args.root, args.mode == "write")
