"""Exact sensitivity of a forecast at fixed design and penalty."""
from fractions import Fraction as Q
from itertools import product
import json
import os
from pathlib import Path
import unittest

if __package__:
    from . import acquisition_influence as a
else:
    import acquisition_influence as a


class InfluenceTests(unittest.TestCase):
    def test_dense_slope_and_zero_boundary(self):
        # Coordinates 0 and 2, penalize the slope at the training sum of
        # squared deviations. A forecast at 5 sees weights -1/2, 3/2.
        basis = a.responses([(1, 0), (1, 2)], (1, 1))
        h = a.weights(basis, (1, 5))
        self.assertEqual(h, [Q(-1, 2), Q(3, 2)])
        forecast = a.explain(h, ["first", "second"], [1, 3])
        self.assertEqual(forecast["prediction"], "4")
        self.assertEqual(forecast["amplification"], "2")
        self.assertEqual(forecast["negative"], "1/2")
        self.assertEqual(forecast["distance"], "2")
        self.assertTrue(forecast["outside_span"])
        self.assertEqual(forecast["maximum"]["family"], "second")
        corners = [a.v.product(h, x) for x in product((-1, 3), (1, 5))]
        self.assertEqual((min(corners), max(corners)), (0, 8))
        self.assertEqual(a.v.product(h, [1, 0]), Q(-1, 2))
        at_zero = a.explain(h, ["first", "second"], [3, 1])
        self.assertEqual(at_zero["distance"], "0")

    def test_pooled_formula_including_unseen_class(self):
        rows = [(1, 1, 0, 0)]*3 + [(1, 0, 1, 0)]
        for strength in a.v.STRENGTHS:
            units = a.responses(rows, strength)
            for x in (*rows, (1, 0, 0, 1)):
                h = a.weights(units, x)
                self.assertEqual(h, a.pooled(rows, strength, x))
                self.assertEqual(sum(h), 1)
                self.assertEqual(sum(map(abs, h)), 1)
                self.assertGreater(min(h), 0)
                self.assertEqual(h[:3], [h[0]]*3)

    def test_missing_feature_and_incorrect_basis(self):
        with self.assertRaises(ValueError):
            a.pooled([(1, 0, 1)], (1, 10), (1, 1, 1))
        basis = a.responses([(1, 0)], (1, 1))
        with self.assertRaises(ValueError):
            a.weights(basis, (0, 0))
        with self.assertRaises(ValueError):
            a.explain([Q(1), Q(1)], ["a", "b"], [1, 2])

    def test_reprice_a_fixed_design(self):
        p = a.repriced(1_000_000, -50, Q(-1, 4), 2)
        self.assertTrue(p["turns_off"])
        self.assertEqual(p["forecast_5000"], "0")
        self.assertEqual(p["target_5000"], 7_999_950)
        self.assertFalse(a.repriced(0, 3, Q(-1), 0)["turns_off"])

    def test_constant(self):
        h = a.weights(a.responses([(1,)]*4, (1, 1)), (1,))
        self.assertEqual(h, [Q(1, 4)]*4)
        report = a.explain(h, list("abcd"), [-1, -2, -3, 0])
        self.assertEqual(report["distance"], "3/2")
        self.assertFalse(report["outside_span"])


@unittest.skipUnless(os.environ.get("PURCHASE_RESULTS"), "Set PURCHASE_RESULTS to a completed study")
class InfluenceReceiptTests(unittest.TestCase):
    def test_weighted_forecast_equals_deployed_label(self):
        root = Path(os.environ["PURCHASE_RESULTS"])
        index = str(int(root.name.removeprefix("replay")))
        report = json.loads((root.parent / "influence.json").read_bytes())[index]
        fitted = json.loads((root / "value/results.json").read_bytes())
        for ref, record in report.items():
            for panel, blocks in record["panels"].items():
                rows = {z["family"]: z for z in fitted[panel]["entries"] if z["reference"] == ref}
                self.assertEqual(set(rows), set(blocks))
                for name, info in blocks.items():
                    self.assertEqual(rows[name]["selected"], info["prediction"])
                    self.assertEqual(Q(info["amplification"]), 1+2*Q(info["negative"]))
                    self.assertEqual(Q(info["forecast_5000"]), Q(rows[name]["selected"]) +
                                     Q(info["slope"])*4_000_000)
                    self.assertEqual(info["target_5000"], rows[name]["target"] +
                                     rows[name]["extra"]*4_000_000 if rows[name]["action"] == "buy"
                                     else rows[name]["target"] + info["count"]*4_000_000)


if __name__ == "__main__":
    unittest.main()
