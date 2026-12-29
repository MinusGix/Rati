"""Protocol checks for the staged proof harness. No tactic runs required."""
import unittest

if __package__:
    from . import stop_benchmark as bench
else:
    import stop_benchmark as bench


class StopBenchmarkTests(unittest.TestCase):
    def test_tree(self):
        bench.validate_tree(bench.ALWAYS)
        bench.validate_tree(bench.CONTROL)
        x = bench.features_of(" : False", 12)
        self.assertFalse(bench.decision(bench.CONTROL, x))
        self.assertTrue(bench.decision(bench.CONTROL, dict(x, eq=1)))
        stop, go = [0, 0, 0, 0], [0, 0, 1, 1]
        for invalid in ([], [go, stop], [[22, 0, 1, 2], go, stop],
                        [[4, 0, 0, 1], go], [[0, 0, 1, 3], go],
                        [[1, 0, 0, 0]], [[0, False, 1, 1]], [[0, -1, 1, 2], go, stop],
                        [[1, 0, 1, 2], [0, 0, 2, 3], go, stop]):
            with self.subTest(tree=invalid), self.assertRaises(ValueError):
                bench.validate_tree(invalid)

    def test_features(self):
        s = " {P : Prop} (α : Type) : ∀ a, a ≤ 2 → P ∨ ¬P"
        x = bench.features_of(s, 1000)
        self.assertEqual(tuple(x), bench.FEATURES)
        self.assertEqual((x["length"], x["binders"], x["upper"], x["open"]), (len(s), 1, 5, 1))
        self.assertEqual((x["arrows"], x["forall"], x["or"], x["not"]), (1, 1, 1, 1))
        self.assertEqual(x["prefix_hb"], 1000)

    def test_splits(self):
        seen = {row[1] for row in bench.a2.SOURCES}
        statements = set()
        counts = {"train": 0, "val": 0, "test": 0}
        for entry in bench.manifest():
            self.assertNotIn(entry["family"], seen)
            seen.add(entry["family"])
            counts[entry["split"]] += len(entry["goals"])
            last = 0
            for goal in entry["goals"]:
                self.assertLess(last, goal["start"])
                self.assertLessEqual(goal["start"], goal["line"])
                last = goal["line"]
                key = "".join(goal["header"].split())
                self.assertNotIn(key, statements)
                statements.add(key)
        self.assertEqual(counts, {"train": 120, "val": 75, "test": 150})


if __name__ == "__main__":
    unittest.main()
