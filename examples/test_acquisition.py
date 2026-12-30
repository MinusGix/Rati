"""Run from the checkout with python3 -m unittest discover -s examples -p test_acquisition.py."""
from fractions import Fraction as Q
import json
import unittest
from unittest.mock import patch

if __package__:
    from . import acquisition as ac
else:
    import acquisition as ac


class AcquisitionTests(unittest.TestCase):
    def test_all_subsets(self):
        # Reconstruct the version space for all 512 subsets without using
        # the buyer's span or Bellman recursion. A different world translates
        # each space and can only flip the deterministic predictions.
        for case in ("uniform", "repeat", "skew"):
            setup = ac.CASES[case]
            buyer = ac.Planner(setup)
            scale = 64 * sum(setup.weights)
            cheapest = [scale // 4] * 10
            for subset in range(1 << len(setup.menu)):
                worlds = (1 << len(ac.WORLDS)) - 1
                for j, q in enumerate(setup.menu):
                    if subset >> j & 1:
                        worlds &= ~ac.positive(q)  # Hidden world zero.
                loss = 0
                for x, weight in enumerate(setup.weights):
                    yes = (worlds & ac.positive(x | ac.ANCHOR)).bit_count()
                    if yes:
                        self.assertEqual(2 * yes, worlds.bit_count())
                        loss += 16 * weight
                self.assertEqual(buyer.stop(subset), loss)
                paid = subset.bit_count()
                for cap in range(paid, 10):
                    cheapest[cap] = min(cheapest[cap], loss + paid * (scale // 64))
            for cap, expected in enumerate(cheapest):
                self.assertEqual(buyer.solve(0, cap)[0], expected)

    def test_threshold_and_repeated_directions(self):
        for cap in (8, 9):
            s = ac.scores(ac.CASES["uniform"], cap)
            self.assertEqual(s["abstain"], ac.Score(0, Q(1, 4)))
            self.assertEqual(s["greedy"], s["abstain"])
            self.assertEqual(s["bundle"], ac.Score(cap, Q(1, 8) if cap == 8 else 0))
            self.assertEqual(s["plan"], s["abstain" if cap == 8 else "bundle"])
            self.assertEqual(s["plan"].gain, 0 if cap == 8 else Q(7, 64))
        s = ac.scores(ac.CASES["repeat"], 9)
        self.assertEqual(s["bundle"].gain, Q(-71, 512))
        self.assertEqual(s["plan"], s["abstain"])
        self.assertEqual(ac.scores(ac.CASES["skew"], 8)["plan"].gain, Q(97, 1024))

    def test_exact_mixture_thresholds(self):
        # Compare the Bellman recursion with both Lean endpoint formulae,
        # including the ties and a point on either side of each switch.
        for cap, threshold in ((8, Q(5, 21)), (9, Q(71, 127))):
            for a in (0, threshold - Q(1, 1000), threshold, threshold + Q(1, 1000), 1):
                a = Q(a)
                weights = tuple(a.denominator - a.numerator
                                + ac.ANCHOR * a.numerator * (x == 1) for x in ac.VECTORS)
                buyer = ac.Planner(ac.Setup(weights=weights))
                cost, _ = buyer.solve(0, cap)
                gain = Q(1, 4) - Q(cost, 64 * sum(weights))
                focus = (127 * a - 15) / 512
                bundle = a / 8 if cap == 8 else Q(7, 64)
                self.assertEqual(gain, max(bundle, focus))
                self.assertEqual(gain == bundle, a <= threshold)
                self.assertEqual(gain == focus, a >= threshold)

    def test_known_target(self):
        # For coordinate probes, learning x needs the anchor plus its set bits.
        for x in ac.VECTORS:
            buyer = ac.Planner(ac.CASES["early"], x)
            required = 1 + x.bit_count()
            for cap in (8, 9):
                self.assertEqual(buyer.solve(0, cap)[0], required if required <= cap else 16)
        self.assertEqual(ac.scores(ac.CASES["early"], 8)["plan"], ac.Score(Q(1271, 256), Q(1, 1024)))
        self.assertEqual(ac.scores(ac.CASES["early"], 9)["plan"], ac.Score(5, 0))

    def test_permute_symbols(self):
        def rename(mask):
            return (mask & ac.ANCHOR) | int(f"{mask % ac.ANCHOR:08b}"[::-1], 2)

        setup = ac.CASES["skew"]
        swapped = ac.Setup(tuple(map(rename, setup.menu)),
                           tuple(setup.weights[rename(x)] for x in ac.VECTORS))
        world = ac.ANCHOR | ac.RULE
        original = ac.play(ac.Planner(setup), "plan", 8, world, 173)
        renamed = ac.play(ac.Planner(swapped), "plan", 8, rename(world), rename(173))
        for event in original:
            if event["announced"] is not None:
                event["announced"] = rename(event["announced"])
            event["quote"]["query"] = rename(event["quote"]["query"])
        self.assertEqual(original, renamed)

    def test_causal_prefix_and_positive_control(self):
        # The two worlds agree until the last paid answer, then disagree
        # both there and on the held-out target.
        a, b = ac.trace(world=0), ac.trace(world=128)
        self.assertEqual(a["events"][:-2], b["events"][:-2])
        ac.check_prefix(a, b)
        ac.check_prefix(a, ac.trace(world=0, target=42))
        for log in (a, b):
            # Deliberately leak tomorrow's target label into today's quote.
            log["events"][0]["quote"]["published"] = str(log["events"][-1]["release"]["bit"])
        with self.assertRaisesRegex(ValueError, "unreleased"):
            ac.check_prefix(a, b)

    def test_replay_and_verifier(self):
        log = json.loads(json.dumps(ac.trace()))
        ac.verify(log)
        self.assertEqual([e["choice"]["worlds"] for e in log["events"]],
                         [512, 256, 128, 64, 32, 16, 8, 4, 2, 1])
        self.assertEqual([e["announced"] for e in log["events"]], [None] * 9 + [173])
        for event in log["events"]:
            self.assertEqual(event["release"]["tick"], event["choice"]["tick"] + 1)
        log["events"][1]["release"]["tick"] -= 1
        with self.assertRaisesRegex(ValueError, "Replay"):
            ac.verify(log)
        with patch.object(ac, "evaluate", return_value=0):
            with self.assertRaisesRegex(ValueError, "teacher"):
                ac.trace(world=ac.ANCHOR)


if __name__ == "__main__":
    unittest.main()
