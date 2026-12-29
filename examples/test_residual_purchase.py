"""Counterfactual C1 ledgers, price boundaries and train-only selection."""
import json
import unittest

if __package__:
    from . import residual_purchase as buy
else:
    import residual_purchase as buy


def goal(line, unbought, full, direct=(False, 50)):
    return dict(line=line, unbought=unbought, full=full, direct=direct)


def block(name, setup, *goals):
    return dict(family=name, setup=setup, goals=list(goals))


class PurchaseTests(unittest.TestCase):
    def test_ragged_files_and_failed_bills(self):
        a = block("a", 6, goal(10, (False, 8), (True, 3)))
        b = block("b", 7, goal(10, (True, 8), (False, 3)), goal(11, (False, 8), (True, 3)),
                  goal(15, (False, 8), (True, 3)))
        out = buy.analyze([a, b])
        self.assertEqual(out, json.loads(json.dumps(out)))
        self.assertEqual(out["never_wait"], 3)
        now, later = (out["actions"][k] for k in ("wait_0", "wait_1"))
        self.assertEqual(now["total_raw_hb"], 25)
        self.assertEqual(now["vs_never"], dict(extra=2, extra_raw_hb=-7, tie_raw_hb="-7/2",
            gained=[["a", 10], ["b", 11], ["b", 15]], lost=[["b", 10]]))
        self.assertEqual(later["buys"], 1)
        self.assertEqual(later["expected_setup_raw_hb"], "7/2")
        self.assertEqual(later["expected_proofs"], "3/2")
        self.assertEqual(later["expected_raw_hb"], "29/2")
        self.assertEqual(out["grid"]["0"]["vs_best_free"]["wait_1"],
                         dict(advantage_per_file="3/2", setup_ceiling_per_file="5",
                              discovery_per_buy="3"))
        self.assertEqual(out["grid"]["209"]["vs_best_free"]["wait_1"]["discovery_per_buy"],
                         "418003")

    def test_optimal_wait_and_only_effective_crossings(self):
        b = block("train", 5, goal(1, (True, 3), (False, 15)),
                  goal(2, (False, 3), (True, 6)), goal(3, (False, 3), (True, 6)))
        out = buy.analyze([b])
        self.assertEqual(out["frontier"], [
            dict(price_raw_hb="0", at="never", above="never"),
            dict(price_raw_hb="11/2", at="never", above="wait_1")])
        self.assertEqual(out["grid"]["500"]["best"], "wait_1")
        # No purchase is triggered if the only test file ends before goal two.
        test = block("test", 9, goal(3, (False, 5), (True, 1)))
        row = buy.transfer([b], [test])["500"]
        self.assertEqual((row["policy"], row["buys"], row["solved"]), ("wait_1", 0, 0))
        self.assertIsNone(row["discovery_per_buy"])

    def test_exact_grid_tie_and_train_only_choice(self):
        train = block("train", 209_000, goal(1, (False, 1), (True, 1)))
        test = block("test", 10, goal(1, (False, 5), (False, 8), (True, 1)),
                     goal(2, (True, 7), (False, 2)))
        rows = buy.transfer([train], [test])
        self.assertEqual(list(rows), ["0", "100", "209", "500", "1000", "5000"])
        self.assertEqual(rows["209"]["policy"], "never")
        self.assertEqual(rows["209"]["buys"], 0)
        r = rows["500"]
        self.assertEqual((r["policy"], r["comparator"]), ("wait_0", "never"))
        self.assertEqual(r["vs_comparator"]["lost"], [["test", 2]])
        self.assertEqual(r["discovery_per_buy"], "-500008")
        self.assertEqual(r["setup_ceiling_per_file"], "-499998")

    def test_direct_and_conservative_ties(self):
        g = goal(2, (False, 8), (True, 8), (True, 3))
        b = block("train", 1, g)
        self.assertTrue(all(r["best"] == "direct" for r in buy.analyze([b])["grid"].values()))
        same = goal(1, (False, 5), (False, 5))
        out = buy.analyze([block("tie", 0, same, goal(2, (False, 4), (True, 4)))])
        self.assertEqual(out["grid"]["0"]["best"], "never")
        self.assertEqual(out["grid"]["100"]["best"], "wait_1")
        self.assertIsNone(out["actions"]["direct"]["vs_never"]["tie_raw_hb"])

    def test_reject_invalid_or_shared_observations(self):
        g = goal(1, (False, 1), (True, 2))
        b = block("f", 10, g)
        for blocks in ([], [b, b], [block("f", 0, g, g)], [block("f", -1, g)],
                       [block("f", 0, dict(g, full=(1, 0)))]):
            with self.assertRaises(ValueError):
                buy.analyze(blocks)
        with self.assertRaises(ValueError):
            buy.transfer([b], [b])


if __name__ == "__main__":
    unittest.main()
