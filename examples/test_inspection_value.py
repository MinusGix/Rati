"""Exact comparison with all binary postprocessing rules and profiled priors."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import unittest

if __package__:
    from . import inspection_value as iv
else:
    import inspection_value as iv


def offer(g, b, cost, i=0):
    return dict(family=str(i), yes=b, signal=0, gain=g, inspection=cost, added=0, lost=0)


def fraction(q):
    return Q(q["num"], q["den"])


class InspectionValue(unittest.TestCase):
    def test_asymmetric_costs(self):
        cell = iv.cell(0, [offer(10, False, 3), offer(-5, True, 1)])
        self.assertEqual((cell["opposed"], cell["separated"], cell["affordable"]), (1, 1, 1))
        self.assertEqual(fraction(cell["best"]), Q(5, 3))
        self.assertFalse(cell["witness"]["buy_on"])
        self.assertEqual(fraction(cell["witness"]["positive_mass"]), Q(1, 3))
        self.assertEqual(fraction(cell["witness"]["noise_below"]), Q(1, 4))

    def test_exact_tie_and_no_bit(self):
        for rows in ([offer(9, True, 3), offer(-3, False, 2)],
                     [offer(1, False, 0), offer(-1, False, 0)],
                     [offer(1, False, 0), offer(0, True, 0)]):
            self.assertIsNone(iv.cell(0, rows)["witness"])
        self.assertEqual(iv.choose([offer(0, False, 0)])["optional"][0], "decline")
        self.assertEqual(iv.choose([offer(1, True, 0)])["optional"][0], "buy")

    def test_upper_and_lower_certificates(self):
        rng = Random(559)
        for _ in range(100):
            rows = [offer(rng.randint(-10, 10), bool(rng.randrange(2)), rng.randrange(5), i)
                    for i in range(8)]
            cell = iv.cell(0, rows)
            bound = fraction(cell["best"])
            for bit in (False, True):
                p = fraction(cell["coins"][int(bit)])
                for x in rows:
                    self.assertLessEqual((int(x["yes"] == bit)-p)*x["gain"]-x["inspection"], bound)
            # Expected advantage over the best constant at every two-file
            # prior peaks at an endpoint or the change of constant winner.
            best = 0
            for x, y in product(rows, repeat=2):
                if x["gain"] <= 0 or y["gain"] >= 0:
                    continue
                p = Q(-y["gain"], x["gain"]-y["gain"])
                for a, b in product((False, True), repeat=2):
                    delta = sum(mass*(int((a, b)[z["yes"]])*z["gain"]-z["inspection"])
                                for mass, z in [(p, x), (1-p, y)])
                    best = max(best, delta)
            self.assertEqual(best, bound)
            iv.study(rows, iv.choose(rows))

    def test_same_pooled_observation_different_prior(self):
        rows = [offer(10, True, 1, 1), offer(-10, False, 1, 2), offer(-10, True, 1, 3)]
        s = iv.study(rows, iv.choose(rows))
        self.assertEqual(s["affordable"], 1)
        self.assertEqual(s["empirical"]["gain"], 0)
        self.assertEqual(fraction(s["cells"][0]["best"]), 4)


if __name__ == "__main__":
    unittest.main()
