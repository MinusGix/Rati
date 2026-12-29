"""Tests independent of local timings and installed Mathlib sources."""
from itertools import product
from unittest import TestCase
import unittest

if __package__:
    from . import stop_policy as a
else:
    import stop_policy as a


def point(f, x, y, success, cost=1):
    return a.Example(f, (x, y) + (0,) * (len(a.INPUTS)-2), success, cost)


class TrainingTests(TestCase):
    def test_exact_optimum(self):
        # Exhaust every two-level tree with two Boolean features and two actions.
        # Missing a successful grind is infeasible, even if skipping it saves work.
        leaves = [True, False]
        depths = leaves + [(i, 0, x, y) for i, x, y in product(range(2), leaves, leaves)]
        trees = depths + [(i, 0, x, y) for i, x, y in product(range(2), depths, depths)]
        for bits in range(16):
            pts = [point(str(k), k//2, k%2, bool(bits & (1 << k)), 1 << k)
                   for k in range(4)]
            fit = a.estimate(a.fit(pts, 2, 1, 1), pts)
            feasible = [a.estimate(a.encode(t), pts) for t in trees]
            self.assertEqual(fit["lost"], 0)
            self.assertEqual(fit["avoided_hb"],
                             max(x["avoided_hb"] for x in feasible if x["lost"] == 0))

    def test_weighted_and_minimum_support(self):
        pts = [point("a", 0, 0, False, 12), point("b", 1, 0, True)]
        pts += [point("c", 2, 0, False), point("d", 2, 0, False)]
        self.assertEqual(a.estimate(a.fit(pts, 1, 1, 1), pts)["avoided_hb"], 12)
        self.assertEqual(a.estimate(a.fit(pts, 1, 1, 2), pts)["avoided_hb"], 2)
        self.assertEqual(a.estimate(a.fit(pts, 1, 3, 1), pts)["avoided_hb"], 0)

    def test_validation_and_boundary(self):
        def rows(split):
            return [point(split + str(i % 4), i, 0, i < 7 or i >= 21) for i in range(30)]
        train = rows("fit")
        val = rows("val")
        candidates, index = a.train(train, val)
        tree = candidates[index]["nodes"]
        self.assertFalse(a.predict(tree, val[20].x))
        self.assertTrue(a.predict(tree, val[21].x))
        self.assertEqual(a.estimate(tree, val)["skipped"], 14)
        self.assertEqual(a.train(train[::-1], val), (candidates, index))
        with self.assertRaisesRegex(ValueError, "overlap"):
            a.train(train, train)

    def test_disallowed_measurement(self):
        tree = a.encode((len(a.INPUTS), 10000, True, False))
        with self.assertRaises(ValueError):
            a.check_tree(tree)
        for tree in ([], [[0, 0, 1, 2]], [[0, 1, 0, 0]], [[0, 0, 0, 0], [0, 0, 1, 1]]):
            with self.assertRaises(ValueError):
                a.check_tree(tree)

    def test_replay_needs_observed_labels(self):
        def row(m):
            policy = m == "policy"
            return dict(status="stopped" if policy else "accepted",
                        prefix_status="failure", prefix_hb=9, decision_hb=int(policy),
                        heartbeats=20, wall_ns=100, grind_hb=0 if policy else 8,
                        continued=not policy, features=dict.fromkeys(a.INPUTS, 0))
        runs = {m: [row(m) for _ in range(3)] for m in ("fused", "always", "policy")}
        g = a.aggregate("a", 5, runs, a.encode(False))
        self.assertTrue(g.point().success)
        self.assertFalse(g.policy.accepted)
        with self.assertRaisesRegex(ValueError, "disagree"):
            a.aggregate("a", 5, runs, a.encode(True))
        runs["always"][0]["status"] = "failure"
        with self.assertRaisesRegex(ValueError, "Unstable"):
            a.aggregate("a", 5, runs, a.encode(False))


if __name__ == "__main__":
    unittest.main()
