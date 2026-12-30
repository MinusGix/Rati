"""Audit integer draws, metered costs and risk estimates."""
from fractions import Fraction as F
import json
import os
from pathlib import Path
import unittest

if __package__:
    from . import lottery_experiment as lx
else:
    import lottery_experiment as lx


def ticket(values, branch, fee=1):
    return dict(candidates=values, index=branch, work=fee)


class LotteryTests(unittest.TestCase):
    def test_acceptance_and_rejection(self):
        # For total three and five bytes, only the all-ones word rejects.
        last = (1 << 40)-1
        rows = [ticket([last-1], 1), ticket([last, last, 3], 0), ticket([1], 1)]
        lx.verify_draws([1, 2], rows, 3)
        for bad in [ticket([last], 1), ticket([1, 2], 1), ticket([last+1], 1),
                    ticket([1], 0), ticket([-1], 1), ticket([0], 0, 0),
                    ticket([], 0), ticket([3], 2)]:
            with self.subTest(draw=bad), self.assertRaises(ValueError):
                lx.verify_draws([1, 2], [bad], 1)
        with self.assertRaises(ValueError):
            lx.verify_draws([1, 2], rows, 2)

    def test_large_boundary(self):
        weight = 2**100+3
        weights = [weight, 1, weight]
        lx.verify_draws(weights, [ticket([weight-1], 0), ticket([weight], 1),
                                  ticket([weight+1], 2)], 3)

    def test_draw_billed_once_per_file(self):
        def bill(net):
            return dict(net=net, low=net-1, high=net+1, setup=int(net > 0))

        bills = [[bill(10), bill(0)], [bill(3), bill(-7)]]
        plan = dict(indices=[0, 1], weights=[1, 3])
        receipts = [ticket([0], 0, 2), ticket([1], 1, 1)]
        score = lx.evaluate(bills, plan, receipts)
        self.assertEqual(score["draw"], 3)
        self.assertEqual(score["realized"], dict(net=0, low=-2, high=2, setup=1))
        self.assertEqual(F(score["average"]["net"]), -5)
        self.assertEqual(F(score["risk"]["win"]), F(1, 16))
        self.assertEqual(F(score["risk"]["tie"]), F(6, 16))
        self.assertEqual(F(score["risk"]["loss"]), F(9, 16))
        # Multiple distinct original tables can map to one stripped table.
        score = lx.evaluate(bills, dict(indices=[0, 0], weights=[1, 3]), receipts)
        self.assertEqual(F(score["average"]["net"]), 10)
        self.assertEqual(F(score["risk"]["win"]), 1)

    def test_small_rotation_differences(self):
        # A trillion private combinations collapse to 41 totals.
        from math import comb
        signs = lx.pure.signs([[-1, 1]]*40, [1, 1])
        self.assertEqual(F(signs["tie"]), F(comb(40, 20), 2**40))
        self.assertEqual(signs["loss"], signs["win"])

    @unittest.skipUnless(os.environ.get("PURCHASE_RESULTS"), "Set PURCHASE_RESULTS to full run")
    def test_archived_draws(self):
        root = Path(os.environ["PURCHASE_RESULTS"])
        _, plans, draws = lx.lock(root)
        report = json.loads((root/"lottery/results.json").read_bytes())
        for key, plan in plans.items():
            order = json.loads((root/"lottery/lock.json").read_bytes())["names"]
            bills = [report["files"][f]["bills"] for f in order]
            value = lx.evaluate(bills, plan, draws[plan["source"]])
            self.assertEqual(value, report["scores"][key])
            self.assertEqual(sum(F(value["risk"][k]) for k in ("win", "loss", "tie")), 1)
