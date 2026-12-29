"""Price work at every horizon and check receipt timing independently of a live run."""
from fractions import Fraction
import unittest

if __package__:
    from . import continuation_benchmark as cont, join_hints as join, residual_review as review
    from . import reuse_control as control, reuse_horizon as horizon
else:
    import continuation_benchmark as cont
    import join_hints as join
    import residual_review as review
    import reuse_control as control
    import reuse_horizon as horizon


def example(name, costs):
    return dict(label=name, bills={a: dict(ok=x is not None, hb=x if x is not None else 10, ns=1)
                                   for a, x in zip(cont.ROUTES, costs, strict=True)})


class ContinuationTests(unittest.TestCase):
    def test_late_even_when_nothing_lost(self):
        rows = [example("left", [5, None, 15, 6]), example("right", [None, 6, 7, 16]),
                example("both", [4, 8, 8, 4]), example("neither", [None]*4)]
        result = cont.analyze(rows)
        self.assertEqual(result["union"], 3)
        self.assertEqual(result["arms"]["rewrite_first"]["lost"], [])
        self.assertEqual(result["arms"]["rewritten"]["lost"], ["left"])
        out = review.order_room(rows)
        self.assertEqual(out["slack"], dict(rewrite_first=10, original_first=10))
        self.assertEqual(out["identity_slack"], 1)
        self.assertEqual(out["room"], 9)
        rows[0]["bills"]["rewrite_first"]["ok"] = False
        with self.assertRaisesRegex(ValueError, "Lost union"):
            review.order_room(rows)

    def test_horizon_is_not_monotone(self):
        prefixes = [dict(gross=d, lost=0) for d in (2, 8, 3, 10)]
        v = join.compare(prefixes, 3, 5)
        self.assertEqual(v["supplied"]["profitable"], [2, 4])
        self.assertEqual(v["searched"]["profitable"], [4])
        self.assertEqual(Fraction(v["searched"]["uniform_horizon"]), Fraction(-9, 4))
        prefixes[2]["lost"] = 1
        self.assertIsNone(join.compare(prefixes, 0, 0)["supplied"]["uniform_horizon"])

    def test_source_plan_has_no_reference_derivation(self):
        p = join.plan()
        self.assertEqual([g["line"] for g in p["goals"]], list(join.LINES))
        self.assertEqual(len(p["goals"]), 21)
        self.assertEqual(p["suppliedProof"],
                         " by first | rfl | (solve | simp) | grind [le_sup_left, le_sup_right, sup_le]")
        lines = (join.b.sources.MATHLIB / (join.FAMILY + ".lean")).read_text().splitlines()
        self.assertEqual([i for i in range(117, 217) if lines[i-1].startswith("theorem ")],
                         list(join.LINES))

    def test_horizon_thresholds(self):
        # Large saving on the second target, followed by a costly third one.
        gross = [1, 8, 4, 6]
        top, bottom = [horizon.threshold(gross, 5, flag) for flag in (True, False)]
        self.assertEqual((top["left"], top["right"], top["mean"]), (1, 2, "11/7"))
        self.assertEqual((bottom["left"], bottom["right"], bottom["mean"]), (3, 4, "7/2"))
        with self.assertRaises(ValueError):
            horizon.threshold(gross, 7, False)

    def test_same_mean_different_buy(self):
        gross = [2, 6, 8, 6, 7]
        sure = horizon.schedule(gross, 7, [3])
        either = horizon.schedule(gross, 7, [1, 5])
        self.assertEqual(sure["mean"], either["mean"])
        self.assertEqual((sure["best_wait"], either["best_wait"]), (0, 5))
        self.assertEqual(either["gains"][0], "-5/2")
        self.assertEqual(either["gains"][1], "-1")

    def test_paid_suffix_only_if_a_goal_arrives(self):
        def item(i, ok, cost):
            return dict(id=i, bills=dict(unfold=dict(hb=12, ok=not ok),
                                         helper=dict(hb=cost, ok=ok)))
        a, b, c = item("a", False, 13), item("b", True, 4), item("c", False, 13)
        files = [dict(setup=dict(hb=3), rows=[a, b]), dict(setup=dict(hb=7), rows=[c])]
        now, wait, never = control.waits(files, "unfold")
        self.assertEqual((now["buys"], now["saved"], now["lost"]), (2, -4, ["a", "c"]))
        self.assertEqual(wait, dict(buys=1, saved=5, lost=[], added=["b"]))
        self.assertEqual(never, dict(buys=0, saved=0, lost=[], added=[]))

    def test_rejects_unpaid_dependencies_and_bad_rotation(self):
        cfg = dict(family="file", split="train", plan=dict(
            goals=[dict(line=1), dict(line=2, offset=1)]))
        bill = dict(heartbeats=100, wall_ns=1, status="accepted", used=False)
        records = [dict(phase="setup", repeat=k, line=1, bill=bill) for k in range(3)]
        for k in range(3):
            for pos in range(3):
                a = control.ARMS[(k + 1 + pos) % 3]
                records.append(dict(phase="trial", repeat=k, position=pos, line=2, arm=a,
                                    observation=None, bill=dict(bill, used=a == "helper")))
        totals = control.totals([control.decode(cfg, records)])
        self.assertEqual(totals["arms"]["helper"]["used"], ["file:2"])
        self.assertEqual(totals["arms"]["free"]["saved"], -100)
        records[3]["bill"]["used"] = True
        with self.assertRaisesRegex(ValueError, "invalid outcome"):
            control.decode(cfg, records)
        records[3]["arm"] = "helper"
        with self.assertRaisesRegex(ValueError, "action order"):
            control.decode(cfg, records)

    def test_mixed_fine_groups(self):
        rows = [dict(id=str(i), features=x, bills={"full": {"ok": bool(i % 2)}})
                for i, x in enumerate(([1, 2], [1, 2], None, [1, 3]))]
        self.assertEqual(review.collisions(rows),
                         [dict(features=[1, 2], outcomes={"0": False, "1": True})])
