"""Reconstruct the two numerical ledgers in ActivationQuotes.lean from development receipts.

This is a diagnostic on a completed development panel. The check does not
read any files from the held-out test groups or feed the models used there.
"""
import argparse
from fractions import Fraction
from pathlib import Path

if __package__:
    from . import activation_policy as ap
else:
    import activation_policy as ap

ex, b = ap.ex, ap.b


def ledger(blocks):
    table = ap.panel(blocks, 2)
    left, right, union = (ap.value(table, ids) for ids in ([6], [7, 15], [6, 7, 15]))
    overlap = sum(c for c, ids in zip(table["cost"], table["seen"], strict=True)
                  if 6 in ids and (7 in ids or 15 in ids))
    b.require(union == left+right+overlap, "Inconsistent attribution")
    return [len(blocks), left, right, union, overlap]


def report(root, exact=True):
    blocks = [ap.extract(root, case) for part in ("anchors", "dev") for case in ex.phase_cases(part)]
    fit = ap.fit(blocks)
    code = (b.ROOT / "examples/ActivationQuotes.lean").read_text()
    result = {}
    for split, name in [("train", "train"), ("val", "validation")]:
        values = ledger([r for r in blocks if r.split == split])
        n, a, c, ac, shared = values
        if exact:
            definition = f"def {name} : Ledger := ⟨" + ", ".join(map(str, values)) + "⟩"
            b.require(definition in code, f"Drift from the archived {name} example")
        gap = Fraction(shared, 500000*n)
        result[name] = dict(count=n, left=a, right=c, union=ac, shared=shared,
                            increment=ac-c, naive_error=str(gap), positive_loss=str(1024*gap**2))
    result["model"] = fit["model"]
    result["diagnostic"] = (fit["model"]["scope"] == 2 and fit["model"]["shared"] == [6, 7, 15]
                            and result["train"]["left"] < 0 < result["train"]["increment"]
                            and result["validation"]["increment"] < 0
                            and Fraction(1, 2) < Fraction(result["train"]["positive_loss"]) <= 1)
    if exact:
        b.require(result["diagnostic"], "Changes the decisions in the checked example")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--remeasured", action="store_true",
                        help="Report a new measurement without requiring identical raw counts")
    args = parser.parse_args()
    print(b.dump(report(args.root, exact=not args.remeasured)), end="")


if __name__ == "__main__":
    main()
