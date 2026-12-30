"""Check the optimizing search against a brute-force finite class."""
from itertools import product
import json
import unittest

if __package__:
    from . import residual_benchmark as b, residual_policy as model, stop_policy
else:
    import residual_benchmark as b
    import residual_policy as model
    import stop_policy


def point(i, coarse, fine, rescue, delta, fee=2):
    return model.Point(str(i), str(i % 3), (coarse,) + (0,) * 9 + (fine,) + (0,) * 11,
                       rescue, delta, fee)


def all_rules(features):
    leaves = [True, False]
    small = leaves + [(j, 0, a, c) for j, a, c in product(features, leaves, leaves)]
    return small + [(j, 0, a, c) for j, a, c in product(features, small, small)]


def value(rule, points, mode):
    gain = reads = 0
    for p in points:
        node, paid = rule, False
        while isinstance(node, tuple):
            j, threshold, low, high = node
            paid |= j >= b.CHEAP
            node = low if p.x[j] <= threshold else high
        if not node and p.rescue:
            return None
        if not node:
            gain += p.delta
        if mode == "rich" or paid:
            gain -= p.fee
            reads += 1
    if mode == "budgeted" and 2*reads >= len(points):
        return None
    return gain


class OptimizationTests(unittest.TestCase):
    def test_brute_force_two_levels(self):
        for mode in (*b.RESIDUAL, "budgeted"):
            rules = all_rules([0] if mode == "cheap" else [0, 10])
            for bits in range(32):
                pts = [point(k, int(k > 1), k % 2, bool(bits & (1 << k)), cost, k+1)
                       for k, cost in enumerate([16, -5, -7, 13, 4])]
                optimum = max(v for t in rules if (v := value(t, pts, mode)) is not None)
                fit = model.score(pts, mode, model.fit(pts, mode, 2, 1, 1))
                self.assertFalse(fit["lost"])
                self.assertEqual(fit["net"], optimum, (mode, bits))

    def test_negative_savings_need_a_split_without_rescues(self):
        pts = [point(0, 0, 0, False, 20), point(1, 1, 0, False, -40)]
        self.assertEqual(model.score(pts, "cheap", model.fit(pts, "cheap", 1, 1, 1))["net"], 20)
        self.assertEqual(model.fit(pts, "cheap", 1, 1, 2), stop_policy.encode(True))

    def test_fee_charged_once_and_only_when_needed(self):
        nodes = stop_policy.encode((0, 0, True, (10, 0, False, (10, 1, True, False))))
        pts = [point(0, 0, 1, True, 20, 100), point(1, 1, 0, False, 25, 4),
               point(2, 1, 1, True, 30, 5)]
        result = model.score(pts, "selective", nodes)
        self.assertEqual((result["inspected"], result["net"]), (2, 16))
        self.assertEqual(model.score(pts, "rich", nodes)["net"], -84)
        self.assertEqual(b.decide(nodes, pts[0].x[:b.CHEAP]), (True, False))

    def test_no_test_or_shared_families(self):
        for split in ("test", "challenge"):
            with self.assertRaisesRegex(ValueError, "Unexpected split"):
                model.train([dict(split=split)])
        with self.assertRaisesRegex(ValueError, "overlap"):
            model.train([dict(split=split, family="one") for split in ("train", "val")])
        with self.assertRaises(ValueError):
            model.fit([], "rich", 2, 1, 1)

    def test_locked_trees_and_actions(self):
        pin = b.ROOT / "examples/residual_policy.json"
        self.assertEqual(b.sha(pin), "d3482a8a64262cacf0e79b8eb4adb2dae64cc616851f98f3ceea2c964150fb81")
        frozen = json.loads(pin.read_text())
        self.assertEqual(frozen["primary"], "rich")
        for name, tree in frozen["trees"].items():
            model.stop_benchmark.validate_tree(tree)
            self.assertIn(name, model.MODES)
        trees = frozen["trees"]
        self.assertEqual(trees["rich"], trees["selective"])
        self.assertEqual(b.decide(trees["rich"], (0,) * 18 + (1,)), (True, True))
        self.assertEqual(b.decide(trees["rich"], (0,) * 18 + (2,)), (False, True))
        self.assertEqual(model.STATEMENT[:-1], model.stop_benchmark.FEATURES[:-1])
        self.assertEqual(len(model.FEATURES), b.SIZE)
        with self.assertRaises(ValueError):
            list(b.configs("dev", trees))
        with self.assertRaises(ValueError):
            list(b.configs("test", dict(trees, cheap=trees["rich"])))
