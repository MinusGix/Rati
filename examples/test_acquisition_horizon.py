"""Independent exhaustive checks for the first-action distinction."""
from fractions import Fraction as Q
from itertools import product
import json
import os
from pathlib import Path
import unittest

if __package__:
    from . import acquisition_horizon as h
else:
    import acquisition_horizon as h


class HorizonTests(unittest.TestCase):
    def test_all_action_suffixes(self):
        # Compare two actions now. After the first decision, enumerate every
        # possible skip, delayed purchase and activation on the known horizon.
        for gross in product((-3, 0, 2, 5), repeat=4):
            for setup in (0, 1, 3, 8):
                fixed, flexible = h.advantages(setup, gross)
                for j in range(1, len(gross)+1):
                    with_first, without = [], []
                    for policy in product((False, True), repeat=j):
                        raw = sum(g for g, take in zip(gross, policy) if take)
                        value = raw - setup*any(policy)
                        (with_first if policy[0] else without).append(value)
                    self.assertEqual(flexible[j-1], max(with_first)-max(without))
                    self.assertEqual(fixed[j-1], sum(gross[:j])-setup)

    def test_minimax_and_lottery(self):
        for lo in range(-5, 6):
            for hi in range(lo, 6):
                prob, optimum = h.minimax(lo, hi)
                for buy in [prob, *(Q(n, 8) for n in range(9))]:
                    losses = [max(0, g)-buy*g for g in range(lo, hi+1)]
                    self.assertGreaterEqual(max(losses), optimum)
                    if buy == prob:
                        self.assertEqual(max(losses), optimum)
                    if lo < 0 < hi:
                        self.assertEqual(prob*losses[0]+(1-prob)*losses[-1], optimum)
        with self.assertRaises(ValueError):
            h.minimax(1, -1)

    def test_information_can_matter_with_delayed_purchase(self):
        for gross, expected in (([3, -10], (True, False)), ([1, 1, 2], (True, True)),
                                ([-1, 10], (True, False)), ([0, 10], (True, False))):
            result = h.analyze(2, gross, [(2, gross)], [])
            self.assertEqual(tuple(Q(result[k]["regret"]) > 0 for k in ("fixed", "flexible")),
                             expected)
        # A profitable use discovered later cannot make a strictly negative
        # first application desirable if purchase can wait.
        fixed, flexible = h.advantages(2, [-1, 10])
        self.assertEqual((fixed, flexible), ([-3, 7], [-3, -1]))

    def test_complete_rotation_pairs(self):
        tests = []
        result = h.analyze(6, [2, 8], [(5, [3, 9]), (4, [0, 8])], tests)
        self.assertEqual(len(tests), 3)
        self.assertEqual(result["flexible"]["switches"], 1)
        self.assertEqual(result["flexible"]["min_regret"], "0")
        self.assertEqual(result["flexible"]["buy_probability"], "1/3")
        self.assertEqual(tests[0], dict(setup=6, gross=[2, 8], low=-4, high=2))
        for args in ((-1, [2]), (1, []), (1, [False])):
            with self.assertRaises(ValueError):
                h.advantages(*args)

    @unittest.skipUnless(os.environ.get("PURCHASE_RESULTS"), "Set PURCHASE_RESULTS to full run")
    def test_agreement_with_archived_ledgers(self):
        root = Path(os.environ["PURCHASE_RESULTS"])
        report = json.loads((root.parent / "horizon-1.json").read_bytes())
        certs, records = [], {}
        for panel in ("anchors", "dev", *h.trial.PANELS):
            records.update(h.panel(root, panel, certs))
        self.assertEqual(records, report["files"])
        self.assertEqual(len(records), 120+57+71+33)
        self.assertEqual(certs, json.loads((root.parent / "horizon-cases-1.json").read_bytes()))


if __name__ == "__main__":
    unittest.main()
