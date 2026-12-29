"""Run with C1_RESULTS pointing at a completed reuse_benchmark.py run."""
from copy import deepcopy
import json
import os
from pathlib import Path
from statistics import median
import unittest

if __package__:
    from . import reuse_analysis as analysis
    from . import reuse_benchmark as bench
else:
    import reuse_analysis as analysis
    import reuse_benchmark as bench


class WorkloadTests(unittest.TestCase):
    def test_reversal(self):
        # Recover setup on the first hit, pay for a miss and recover again.
        r = analysis.ledger(8, [12, 3, 9], [4, 7, 2])
        self.assertEqual(r["prefix"], [0, -4, 3])
        self.assertEqual((r["first"], r["sustained"], r["saved"]), (1, 3, 3))
        self.assertIsNone(analysis.ledger(9, [10], [3])["first"])
        with self.assertRaises(ValueError):
            analysis.ledger(9, [1], [])

    def test_price(self):
        self.assertEqual(analysis.threshold(6, -4), "2/5")
        self.assertEqual(analysis.threshold(2, 0), "0")
        self.assertIsNone(analysis.threshold(9, 4))

    def test_offers_and_targets_are_distinct(self):
        offers = bench.offers()
        questions = [g for b in bench.blocks() for g in b["goals"]]
        self.assertEqual([o["degree"] for o in offers], [4, 5])
        self.assertEqual(len({g["query"] for g in questions + offers}), 34)
        for g in questions:
            lhs, rhs = g["query"].split(" = ")
            detected = [n for n in (4, 5) if f") ^ {n}" in lhs]
            self.assertEqual(detected, [g["degree"]] if g["degree"] in (4, 5) else [])
            self.assertTrue(rhs)

    def test_distinct_reuse_regimes(self):
        def profile(block):
            return [sum(g["degree"] == degree for g in block["goals"]) for degree in (4, 5)]
        dense4, dense5, sparse, unused = bench.blocks()
        self.assertEqual(list(map(profile, bench.blocks())), [[8, 0], [0, 8], [1, 1], [0, 0]])
        for block in (dense4, dense5):
            self.assertEqual([i for i, g in enumerate(block["goals"]) if g["reversed_rhs"]], [3, 7])
        self.assertEqual(sparse["goals"][0]["degree"], 2)
        self.assertTrue(all(g["degree"] < 4 for g in unused["goals"]))


@unittest.skipUnless(os.getenv("C1_RESULTS"), "Set C1_RESULTS to a completed run directory")
class ReceiptTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(os.environ["C1_RESULTS"]) / "c1.jsonl"
        cls.rows = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]
        bench.validate(cls.rows)

    def test_announcement(self):
        result = analysis.analyze(self.rows, "heartbeats")
        m = result["hidden"]
        best = max(m["totals"][a] for a in analysis.FIXED)
        self.assertEqual(m["announced"], m["premium"] + best)
        self.assertGreaterEqual(m["announced"], m["first_target"])
        self.assertGreaterEqual(m["premium"], 0)
        for block in result["blocks"].values():
            for r in block.values():
                self.assertEqual(block["direct"]["total"] - r["total"], r["saved"])

    def test_information_and_policy_are_separate(self):
        result = analysis.analyze(self.rows, "heartbeats")
        groups = result["blocks"]
        first = analysis.degree_hint(groups, list(groups), random_target=False)
        random = analysis.degree_hint(groups, list(groups), random_target=True)
        self.assertEqual(first["choose"]["2"], "four")
        self.assertEqual(first["total"], result["hidden"]["announced"])
        self.assertEqual(random["choose"]["2"], "direct")
        self.assertGreater(first["total"] * 8, random["total"])
        # An uncertain hint retains all fixed options.
        self.assertGreaterEqual(random["total"], max(
            8 * result["hidden"]["totals"][a] for a in analysis.FIXED))

    def test_missing_or_reordered_receipts(self):
        with self.assertRaises(ValueError):
            bench.validate(self.rows[:-1])
        with self.assertRaises(ValueError):
            bench.validate(self.rows[1:] + self.rows[:1])

    def test_paired_fallback_cost(self):
        # A paid declaration in the fallback environment can change this
        # cost even when the proof has no dependency on the declaration.
        costs = {}
        for row in self.rows:
            if row["phase"] == "goal" and not row["used"]:
                key = row["block"], row["index"], row["arm"]
                costs.setdefault(key, []).append(row["fallback"]["heartbeats"])
        for (block, i, arm), values in costs.items():
            self.assertEqual(len(values), bench.REPEATS)
            self.assertEqual(median(values), median(costs[block, i, "direct"]), (block, i, arm))

    def test_reject_unpaid_rewrite_failure(self):
        rows = deepcopy(self.rows)
        row = next(r for r in rows if r.get("rewrite", {}).get("status") == "failure")
        row["heartbeats"] -= row["rewrite"]["heartbeats"]
        with self.assertRaisesRegex(ValueError, "Charge mismatch"):
            bench.validate(rows)

    def test_reject_cross_block_cache(self):
        rows = deepcopy(self.rows)
        row = next(r for r in rows if r.get("block") == "unused" and r["arm"] == "lazy")
        row["slot"] = 4
        with self.assertRaisesRegex(ValueError, "slot"):
            bench.validate(rows)

    def test_reject_forged_use(self):
        rows = deepcopy(self.rows)
        row = next(r for r in rows if r.get("used"))
        row["used"] = False
        with self.assertRaisesRegex(ValueError, "Unexpected proof path"):
            bench.validate(rows)


if __name__ == "__main__":
    unittest.main()
