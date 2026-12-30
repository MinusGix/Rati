"""Use SOURCE_RESULTS and COMBINED_RESULTS for the two measurement protocols."""
from copy import deepcopy
import json
import os
from pathlib import Path
from statistics import median
import unittest

if __package__:
    from . import source_reuse as s
else:
    import source_reuse as s


class SourceBlockTests(unittest.TestCase):
    def test_same_block(self):
        plan = s.manifest(combined=True)
        self.assertEqual(plan.pop("routes"), list(s.ROUTES))
        self.assertEqual(plan["repeats"], 6)
        plan["repeats"] = s.REPEATS
        self.assertEqual(plan, s.manifest())

    def test_signatures(self):
        p = s.manifest()
        self.assertEqual(len(p["goals"]), 13)
        self.assertEqual(p["goals"][0]["target"], "rotate_eq_rotate'")
        self.assertTrue(p["goals"][2]["header"].startswith(" : ∀"))
        for goal, pred in zip(p["goals"], p["predicates"], strict=True):
            self.assertNotIn(":=", goal["header"])
            self.assertEqual(pred, s.signature(goal["header"]))


@unittest.skipUnless(os.getenv("SOURCE_RESULTS"), "Set SOURCE_RESULTS to a completed run")
class SourceReceiptTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(os.environ["SOURCE_RESULTS"]) / "source.jsonl"
        cls.rows = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]
        s.validate(cls.rows)

    def test_reject_missing_setup_or_omitted_charge(self):
        with self.assertRaises(ValueError):
            s.validate(self.rows[1:])
        rows = deepcopy(self.rows)
        trial = next(r for r in rows[s.REPEATS:] if r["extra"]["status"] == "failure")
        trial["heartbeats"] = trial["fallback"]["heartbeats"]
        with self.assertRaisesRegex(ValueError, "charge"):
            s.validate(rows)

    def test_reject_false_attribution(self):
        rows = deepcopy(self.rows)
        next(r for r in rows if r.get("used"))["used"] = False
        with self.assertRaisesRegex(ValueError, "attribution"):
            s.validate(rows)

    def test_break_even_and_union(self):
        primary, post = s.summary(self.rows), s.options(self.rows)
        price = post["setup"]
        self.assertGreater(price, 0)
        for other in ("direct", "unfold"):
            tie = post[f"purchase_tie_setup_vs_{other}"]
            self.assertEqual(primary["purchase"]["heartbeats"] - price + tie,
                             primary[other]["heartbeats"])
        receipts = {(r["line"], r["repeat"], r["arm"]): r for r in self.rows[s.REPEATS:]}
        for first, second in (("purchase", "unfold"), ("unfold", "purchase")):
            total = price
            for line in s.LINES[1:]:
                costs = []
                for rep in range(s.REPEATS):
                    # Replay both stages explicitly. At most one fallback.
                    a, b = (receipts[line, rep, arm] for arm in (first, second))
                    cost = a["extra"]["heartbeats"]
                    if a["extra"]["status"] != "accepted":
                        cost += b["extra"]["heartbeats"]
                        if b["extra"]["status"] != "accepted":
                            cost += b["fallback"]["heartbeats"]
                    costs.append(cost)
                total += median(costs)
            result = post[f"{first}_then_{second}"]
            self.assertEqual(result["heartbeats"], total)
            self.assertEqual(set(result["solved"]),
                             set(primary[first]["solved"]) | set(primary[second]["solved"]))


@unittest.skipUnless(os.getenv("COMBINED_RESULTS"), "Set COMBINED_RESULTS to a --combined run")
class CombinedTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(os.environ["COMBINED_RESULTS"]) / "source.jsonl"
        cls.rows = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]

    def test_balanced_and_charged(self):
        report = s.combined_summary(self.rows)
        n = len(s.ROUTES)
        for arm in s.ROUTES:
            setup = median(r["bill"]["heartbeats"] for r in self.rows[:n]) if "purchase" in arm else 0
            total = setup
            for line in s.LINES[1:]:
                trials = [r for r in self.rows[n:] if r["arm"] == arm and r["line"] == line]
                self.assertEqual(sorted(r["position"] for r in trials), list(range(n)))
                total += median(r["bill"]["heartbeats"] for r in trials)
            self.assertEqual(report[arm]["heartbeats"], total)

    def test_combined_outcomes(self):
        report = s.combined_summary(self.rows)
        # Compare against the earlier, separately measured solved sets.
        helper, unfold = {109, 120, 146, 150, 154}, {132, 150, 154}
        self.assertFalse(report["direct"]["solved"])
        self.assertEqual(set(report["purchase_direct"]["solved"]), helper)
        self.assertEqual(set(report["unfold_direct"]["solved"]), unfold)
        for arm in s.ROUTES[3:]:
            self.assertEqual(set(report[arm]["solved"]), helper | unfold)
            actual = set(report[arm]["used"])
            self.assertEqual(actual, helper - unfold if arm.startswith("unfold") else helper)
        rows = deepcopy(self.rows)
        trial = next(r for r in rows if r["line"] == 150 and r["arm"] == "unfold_then_purchase")
        trial["bill"]["used"] = True
        with self.assertRaisesRegex(ValueError, "dependency"):
            s.combined_summary(rows)
        trial["bill"].update(status="failure", used=False)
        with self.assertRaisesRegex(ValueError, "solution"):
            s.combined_summary(rows)


if __name__ == "__main__":
    unittest.main()
