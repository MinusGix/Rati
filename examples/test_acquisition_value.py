"""Exact prediction, label isolation and billed decisions for learned lemma values."""
from dataclasses import replace
from fractions import Fraction as Q
import json
import os
from pathlib import Path
import unittest

if __package__:
    from . import value_report as report, value_demo
else:
    import value_report as report
    import value_demo

trial, v = report.trial, report.v
RECEIPTS = os.environ.get("PURCHASE_RESULTS")


class ForecastTests(unittest.TestCase):
    def test_multi_target_and_scale(self):
        # H = [[2,2],[2,4+2]] on x=0,2. Shrink the two slopes by half
        # while keeping the fitted values centered at their respective means.
        x = [(1, 0, 3), (1, 2, 3)]
        self.assertEqual(v.penalty(x, (1, 1)), (2, [0, 4, 2]))
        a, b = v.solve([[2, 2], [2, 6]], [[4, -8], [8, -16]])
        self.assertEqual(a, dict(numerator=[1, 1], denominator=1))
        self.assertEqual(b, dict(numerator=[-2, -2], denominator=1))
        models = list(v.solve([[2, 1], [1, 2]], [[1], [-1]]))
        self.assertEqual(models[0], dict(numerator=[1, -1], denominator=1))
        vals, = list(v.solve([[2, 1], [1, 2]], [[1], [0]]))
        self.assertEqual(vals, dict(numerator=[2, -1], denominator=3))
        with self.assertRaises(ValueError):
            list(v.solve([[1, 1], [1, 1]], [[2], [3]]))

    def test_scopes_and_sign(self):
        x = v.observe("A ∧ B", "C ∨ D")
        y = v.observe("A ∧ B", "A ∨ (B ∧ C)")
        self.assertEqual(tuple(map(len, x)), v.WIDTHS)
        self.assertEqual(x[:2], y[:2])
        self.assertNotEqual(x[2], y[2])
        self.assertEqual(sum(x[3][1:]), 1)
        a = dict(scope=0, denominator=10**300, numerator=[-1])
        self.assertLess(v.predict(a, x), 0)
        v.valid([a, a])
        for bad in (dict(a, scope=True), dict(a, denominator=-1),
                    dict(a, scope=2), dict(a, numerator=[1.0])):
            with self.assertRaises(ValueError):
                v.valid([a, bad])

    def test_leakage_and_fixed_tie_order(self):
        a = v.Observation("x", "g", "train", v.observe("aa", "bb"), (1, -6))
        c = v.Observation("y", "h", "val", v.observe("cc", "bb ∧ cc"), (-8, 5))
        for d in (replace(c, split="test"), replace(c, group="g"), replace(c, family="x")):
            with self.assertRaises(ValueError):
                v.fit([a, d])
        fit, models, certs = v.fit([a, c])
        self.assertEqual(len(certs), 32)
        self.assertEqual(fit["selected"], [0, 0])
        self.assertEqual(fit["alternative"], [1, 1])
        self.assertEqual([v.predict(m, c.inputs) for m in models], list(a.gains))
        self.assertEqual(fit["candidates"][0]["squared"], ["81", "121"])
        for item in fit["candidates"]:
            self.assertEqual([v.predict(m, c.inputs) for m in item["models"]], list(a.gains))

    def test_estimates_use_common_reference(self):
        row = v.Observation("q", "held", "test", v.observe("aa", "bb"), (5, -1))
        model = dict(scope=0, numerator=[-1], denominator=3)
        fit = dict(selected=[0, 0], alternative=[0, 0], candidates=[dict(models=[model, model])])
        tr = dict(model=v.policy.encode(1),
                  cells={"0": dict(sums=[5, 0, -2, 9], members=["x", "y"])})
        policy = {key: tr for key in report.TREES}
        a, b = [report.estimates(row, j, fit, policy) for j in range(2)]
        self.assertEqual((a["tree"], b["tree"]), (Q(-7, 2), -1))
        self.assertEqual(a["selected"], Q(-1, 3))

    def test_threshold_regret_and_groups(self):
        # One sign error can cost more than three.
        y, groups = [100, -2, -1, 0], ["a", "b", "b", "c"]
        a = report.scores(y, [0, -1, -1, 0], groups)
        c = report.scores(y, [100, 1, 1, 1], groups)
        self.assertGreater(a["correct"], c["correct"])
        self.assertEqual(a["regret"], 100)
        self.assertEqual(c["regret"], 3)
        self.assertEqual((a["replay"], c["replay"]), (0, 97))
        self.assertEqual(report.deletion(dict(constant=a, selected=c)),
                         dict(a="-13", b="9999", c="9988"))


class ThresholdTests(unittest.TestCase):
    def test_extra_charges_and_subsidies(self):
        prices = report.value_thresholds
        for y in range(-3, 4):
            for k in range(-10, 11):
                p = Q(k, 3)
                total, positive = prices.area(y, p)
                self.assertEqual(total, (p-y)**2)
                # Direct midpoint sum over the whole support on a uniform grid.
                area = sum(prices.regret(y, p, Q(2*j+1, 6)) for j in range(12))
                self.assertEqual(positive, 2*area/3)
        self.assertEqual(prices.area(-10, -1), (81, 0))
        self.assertEqual(prices.area(-10, 1), (121, 21))

    def test_breakpoint_direction(self):
        prices = report.value_thresholds
        r = prices.fee_range([2], [4], [1])
        self.assertEqual(r["now"], 0)
        self.assertEqual(r["supremum"], dict(net="1", fee="1", side="at"))
        self.assertEqual(r["infimum"], dict(net="-2", fee="4", side="below"))
        t = prices.fee_range([3, -1], [-2, 0], [-4, 0])
        self.assertEqual(t["infimum"]["net"], t["supremum"]["net"])

    def test_shared_threshold_can_hide_a_strict_loss(self):
        # Crossing 1/3 drops one offer from each decision at once.
        # The net difference is -8 immediately below it, zero at it.
        fees = report.value_thresholds.fee_range([-3, 5, 10], [Q(1, 3), -2, 1], [0, Q(1, 3), 1])
        self.assertEqual(fees["now"], -8)
        self.assertEqual(fees["infimum"], dict(net="-8", fee="0", side="at"))
        self.assertEqual(fees["supremum"], dict(net="0", fee="1/3", side="at"))

    def test_development_only(self):
        source = value_demo.LEDGER.read_text()
        rows = value_demo.data(source)
        self.assertEqual([sum(x.split == s for x in rows) for s in ("train", "val")], [103, 17])
        fit, _, _ = v.fit(rows)
        self.assertEqual(fit["selected"], [9, 14])
        with self.assertRaises(ValueError):
            value_demo.data(source.replace(",train,", ",test,", 1))


class LiveTests(unittest.TestCase):
    def test_signed_gate_charged_exactly_once(self):
        goals = [dict(header=t) for t in ("aa", "bb", "cc")]

        def row(action, label):
            paid = action == 2
            return dict(primary=dict(status="failure", work=10, used=False, message="miss"),
                        action=action, fee=int(label is not None), work=14, paid=paid,
                        setup=2 if paid and label is not None else 0, label=label)

        for z, actions in ((1, (2, 2, 1)), (0, (0, 1, 0)), (-10**90, (0, 1, 0))):
            models = [dict(scope=0, numerator=[z], denominator=10**150)]*2
            for k, action in zip(trial.ARMS, actions, strict=True):
                original = [row(action, z), row(action, None)]
                flags, bill = trial.account(models, k, goals, original)
                self.assertEqual(flags["action"], action)
                self.assertEqual(bill["setup"], 2 if action == 2 else 0)
                self.assertEqual(bill["fee"], 1)
                for i, field, bad in ((0, "label", z+1), (0, "fee", 0), (0, "label", float(z)),
                                      (1, "label", z), (1, "setup", 2), (1, "work", 0)):
                    altered = [dict(x) for x in original]
                    altered[i][field] = bad
                    with self.assertRaises(ValueError):
                        trial.account(models, k, goals, altered)


@unittest.skipUnless(RECEIPTS, "Set PURCHASE_RESULTS to the completed deployment")
class ReceiptTests(unittest.TestCase):
    def test_signed_value_receipts(self):
        root = Path(RECEIPTS)
        out = root / "value"
        models = json.loads((out / "policy.json").read_bytes())
        trees = json.loads((root / "policy.json").read_bytes())
        result = json.loads((out / "results.json").read_bytes())
        for panel, source in zip(trial.PANELS, (root, root / "prospective", out), strict=True):
            cases = trial.cases(panel)
            raw = trial.p.load(source / "test", cases, trees)
            live = trial.load(out / panel, cases, models, raw)
            observations = list(v.observations(raw, cases))
            for j, ref in enumerate(v.REFERENCES):
                y = [r.gains[j] for r in observations]
                a = [r["arms"][trial.ARMS[j]] for r in live]
                pred = [Q(r["labels"][0], models[j]["denominator"]) for r in a]
                q = result[panel]["prediction"][ref]
                self.assertEqual(sum((p-t)**2 for p, t in zip(pred, y, strict=True)),
                                 Q(q["metrics"]["selected"]["squared"])*len(y))
                delta = sum(v.policy.utility(r)-v.policy.utility(c["arms"][ref])
                            for r, c in zip(a, raw, strict=True))
                self.assertEqual(delta, q["measured"]["net"])


if __name__ == "__main__":
    unittest.main()
