"""An exact portfolio and a closest common distribution for a panel of quotes.

Run without arguments for the Lean example, or supply a measurement
directory (replay1 or replay2) to recompute from raw development trials.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import re
from typing import NamedTuple

if __package__:
    from . import activation_quotes, activation_robust as games
else:
    import activation_quotes
    import activation_robust as games


class Witness(NamedTuple):
    distance: F
    weights: tuple
    portfolio: tuple


def validate(rows, quote):
    if not rows or not quote or any(len(row) != len(quote) for row in rows):
        raise ValueError("Expected a nonempty rectangular list and aligned quotes")
    if any(type(x) not in (int, F) for row in (*rows, quote) for x in row):
        raise ValueError("Use exact rational prices")


def check(rows, quote, witness):
    """Check both bounds by direct substitution, without solving a game."""
    validate(rows, quote)
    d, w, h = witness
    if any(type(x) not in (int, F) for x in (d, *w, *h)):
        raise ValueError("Use an exact rational certificate")
    if len(w) != len(rows) or not games.probability(w):
        raise ValueError("Invalid world weights")
    if d < 0 or len(h) != len(quote) or sum(map(abs, h)) > 1:
        raise ValueError("Invalid distance or gross exposure")
    projection = [games.dot(w, column) for column in zip(*rows, strict=True)]
    if any(abs(a-b) > d for a, b in zip(quote, projection, strict=True)):
        raise ValueError("Mixture misses at least one quote")
    if any(games.dot(h, quote)-games.dot(h, row) < d for row in rows):
        raise ValueError("Portfolio fails in at least one world")
    return projection


def solve(rows, quote):
    """Columns are the two possible unit trades on each claim."""
    validate(rows, quote)
    matrix = [[s*(x-y) for x, y in zip(quote, row, strict=True) for s in (1, -1)]
              for row in rows]
    d, w, mass = games.restricted_game(matrix)
    h = tuple(a-b for a, b in zip(mass[::2], mass[1::2], strict=True))
    result = Witness(d, tuple(w), h)
    check(rows, quote, result)
    return result


def ledger(name):
    text = Path(__file__).with_name("ActivationQuotes.lean").read_text()
    line = re.search(r"def " + name + r" : Ledger := ⟨([-0-9, ]+)⟩", text)
    if not line:
        raise ValueError(f"Missing Lean ledger {name}")
    return dict(zip(("count", "left", "right", "union", "shared"),
                    map(int, line[1].split(",")), strict=True))


def prices(row):
    scale = 500000 * row["count"]
    return [F(1, 2), *(F(1, 2) + F(row[k], scale) for k in ("left", "right", "union")),
            F(row["shared"], scale)]


def gap(q):
    skip, left, right, union, shared = q
    return left+right+shared-union-skip


def demo(root=None):
    data = (activation_quotes.report(root, exact=False) if root else
            {name: ledger(name) for name in ("train", "validation")})
    a, b = [prices(data[name]) for name in ("train", "validation")]
    if gap(a) or gap(b):
        raise ValueError("Unbalanced ledger")
    q = [a[0], a[1], b[2], a[1]+b[2]+a[4]-a[0], a[4]]
    witness = solve([a, b], q)
    corrected = check([a, b], q, witness)
    return dict(claims=["skip", "left", "right", "union", "shared"],
                worlds=["train", "validation"], rows=[a, b], hybrid=q,
                accounting_error=gap(q),
                in_range=all(min(x, y) <= z <= max(x, y)
                             for x, y, z in zip(a, b, q, strict=True)),
                **witness._asdict(), corrected=corrected,
                switch=q[2] < q[3] and corrected[3] < corrected[2])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path)
    print(json.dumps(demo(parser.parse_args().root), default=str, sort_keys=True))
