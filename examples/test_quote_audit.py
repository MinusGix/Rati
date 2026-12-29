"""Exact checks of the portfolio audit, including invalid certificates."""
from fractions import Fraction as F
from itertools import product
import os
from pathlib import Path
import unittest

if __package__:
    from . import quote_audit as audit
else:
    import quote_audit as audit


class Quotes(unittest.TestCase):
    def test_example(self):
        result = audit.demo()
        self.assertTrue(result["switch"] and result["in_range"])
        self.assertEqual(result["accounting_error"], 0)
        self.assertEqual(result["distance"], F(4835048234943441, 131473346471000000))
        p = F(46753341, 150169442)
        self.assertEqual(result["weights"], (p, 1-p))
        self.assertEqual(result["portfolio"], (0, 1-p, -p, 0, 0))

    def test_diagonal(self):
        for x, y in product((F(i, 4) for i in range(-1, 6)), repeat=2):
            quote = [x, y]
            rows = [[0, 0], [1, 1], [1, 1]]
            r = audit.solve(rows, quote)
            target = min(1, max(0, (x+y)/2))
            self.assertEqual(r.distance, max(abs(x-target), abs(y-target)))
            self.assertEqual(audit.check(rows, quote, r), [target, target])

    def test_degenerate(self):
        for x in (0, 1, -2):
            for y in (0, 1, -2):
                self.assertEqual(audit.solve([[x]], [y]).distance, abs(x-y))

    def test_both_bounds(self):
        rows, q = [[0, 0], [1, 1]], [0, 1]
        w = audit.solve(rows, q)
        for change in (dict(distance=0), dict(distance=1), dict(weights=(1, 0)),
                       dict(weights=(1, 1)), dict(weights=()), dict(weights=(-1, 2)),
                       dict(portfolio=(-1, 1)), dict(portfolio=(0, 0)), dict(distance=0.5)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                audit.check(rows, q, w._replace(**change))

    def test_bad_inputs(self):
        for rows, q in (([], [0]), ([[]], []), ([[0], []], [0]), ([[0.0]], [0])):
            with self.assertRaises(ValueError):
                audit.solve(rows, q)

    @unittest.skipUnless(os.getenv("PURCHASE_RESULTS"), "no acquisition measurements")
    def test_replay(self):
        result = audit.demo(Path(os.environ["PURCHASE_RESULTS"]))
        self.assertTrue(result["switch"] and result["in_range"])
        self.assertEqual(result["accounting_error"], 0)
        self.assertGreater(result["distance"], 0)


if __name__ == "__main__":
    unittest.main()
