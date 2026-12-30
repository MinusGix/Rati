"""Train, price and score the main choices using one request CSV.

    python3 -B examples/alternative_replay.py REPLAY/alternative/requests.csv

This short replay uses component medians. The CSV supplies signals,
incidence, outcomes and costs. It cannot recheck source types, prove
the goals or measure live routing. The full study verifies those logs.
"""
import argparse
import csv
from fractions import Fraction
from itertools import groupby
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import robust_pure as pure
else:
    import robust_pure as pure


ap, rb, b, study = pure.ap, pure.rb, pure.b, pure.study


def bit(text):
    b.require(text in ("0", "1"), "Expected a binary outcome")
    return text == "1"


def files(rows):
    """Recover the per-file bills independently of the fitted action columns."""
    result = []
    for family, group in groupby(rows, key=lambda row: row["family"]):
        items = list(group)
        terms = {(r["hint"], int(r["lookup_if_paid"]), int(r["setup_if_paid"])) for r in items}
        b.require(family and len(terms) == 1, "Changing offer or setup charge within file")
        hint, lookup, setup = terms.pop()
        requests = []
        for j, r in enumerate(items, 1):
            solved = tuple(bit(r["proved_"+k]) for k in ap.FIXED)
            work = tuple(int(r["work_"+k]) for k in ap.FIXED)
            q = ap.Request(int(r["line"]), int(r["label"]), solved, work, bit(r["cites_helper"]))
            b.require(int(r["request"]) == j and q.line > 0 and (hint or solved[0] == solved[1])
                      and q.gain(1) == int(r["gain_expand"]) and q.gain(2) == int(r["gain_buy"]),
                      "Invalid request or price")
            requests.append(q)
        result.append(ap.File(family, hint or None, lookup, setup, tuple(requests)))
    ap.panel(result)  # Check costs, labels, citations and distinct file names.
    return result


def panels(stream):
    seen = set()
    data = groupby(csv.DictReader(stream), key=lambda r: r["panel"])
    for name, (key, rows) in zip((*study.PRIOR, "third"), data, strict=True):
        b.require(name == key, "Missing panel or unexpected panel order")
        sample = files(rows)
        names = {f.family for f in sample}
        b.require(seen.isdisjoint(names), "File repeated across panels")
        seen.update(names)
        yield sample


def refit(source):
    it = panels(source)
    training = next(it)
    fit = ap.fit(training)
    earlier = [training]+[next(it) for _ in study.PRIOR[1:]]
    suite = rb.suite([ap.panel(blocks) for blocks in earlier])
    masked = pure.lookup(suite)
    proofs = {m: {k: pure.optimum(suite, m, k) for k in ("gain", "regret")} for m in rb.MENUS}
    # Hold out the last panel until all choices above have been made.
    held, = it
    print("Third panel:", len(held), "files,", sum(len(f.requests) for f in held), "requests")
    print("At 1,000 per proof, before dispatch. Totals in configured heartbeats")
    print("Rule                       Added      Lost     Net vs Direct")
    results = {}
    for name in ap.TRAINED:
        pure_rule = dict(actions=[fit[name]["actions"]], mass=[1])
        choices = {"original": pure_rule}
        if name in rb.MENUS:
            g = suite[name]
            choices["pooled"] = dict(actions=[g["pooled"]["actions"]], mass=[1])
            choices.update(gain=g["gain"], regret=g["regret"])
        for kind, choice in choices.items():
            score = study.expected(held, choice)
            results[name, kind] = score
            added, lost, net = [float(Fraction(score[k])) for k in ("added", "lost", "net")]
            print(f"{name:10} {kind:10} {added:10.3f} {lost:9.3f} {net/1000:+17.3f}")
    return fit, suite, masked, proofs, results


def verify(saved, result):
    def read(name):
        return json.loads((saved / (name+".json")).read_bytes())
    fit, suite, masked, proofs, scores = result
    b.require([fit] == read("alternative/fit") and suite == read("robust/fit")[-1]
              and masked == read("robust/lookup")[2] and proofs == read("robust/pure")[2],
              "Refits disagree with saved certificates")
    reference = read("robust/results")["scores"]
    for (name, kind), score in scores.items():
        if name in rb.MENUS:
            b.require(score == reference[name][kind]["third"], "Changed expectations")
        else:
            base = read("alternative/results")["panels"]["third"]["simulation"][name]
            b.require(all(Fraction(v) == base[k] for k, v in score.items() if k != "files"),
                      "Lookup replay changed")
    print("Refits and held-out scores match the full replay")


def certify(result):
    fit, suite, masked, proofs, _ = result
    with TemporaryDirectory() as folder:
        root = Path(folder)
        for name, entry in (("fit", fit), ("original", suite), ("lookup", masked), ("pure", proofs)):
            study.ex.persist(root / (name+".json"), [entry], True)
        study.trial.certify(root / "fit.json")
        study.verify_cases(root / "original.json")
        study.verify_cases(root / "lookup.json")
        pure.check([root / "original.json"], root / "pure.json")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("requests", type=Path)
    parser.add_argument("--match", type=Path, help="Check against a full replay directory")
    parser.add_argument("--lean", action="store_true", help="Check the optima with the built Lean examples")
    args = parser.parse_args()
    with args.requests.open(newline="", encoding="utf-8") as stream:
        result = refit(stream)
    if args.match:
        verify(args.match, result)
    if args.lean:
        certify(result)


if __name__ == "__main__":
    main()
