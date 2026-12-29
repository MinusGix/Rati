"""Check the purchase and stopping lotteries against all signed-use plans."""
from fractions import Fraction as Q
from itertools import accumulate, product
import json
import os
from pathlib import Path
import unittest

if __package__:
    from . import acquisition_online as game
else:
    import acquisition_online as game


class OnlineTests(unittest.TestCase):
    def test_every_activation_subset(self):
        # Independently allow every assignment, even paid use at a loss.
        for seq in product((-2, 0, 1, 4), repeat=4):
            for c in (0, 1, 3, 7):
                v, w = game.solve(c, seq)
                returns = []
                for choices in product((False, True), repeat=4):
                    increments = [x if take else 0 for x, take in zip(seq, choices)]
                    returns.append([z-c*any(choices[:j]) for j, z in
                                    enumerate(accumulate(increments), 1)])
                best = list(map(max, zip(*returns)))
                losses = [[u-r for u, r in zip(best, a)] for a in returns]
                self.assertEqual(min(map(max, losses)), v["pure"])
                self.assertEqual(min(sum(r*p for r, p in zip(z, w["mass"])) for z in losses),
                                 w["risk"])
                for t in range(4):
                    gain = sum(max(0, g)*p for g, p in zip(seq[:t+1], w["cdf"]))
                    self.assertLessEqual(best[t]*w["scale"]-gain+c*w["cdf"][t], w["risk"])

    def test_adaptive_stop_is_stronger(self):
        info, w = game.solve(3, [1]*6)
        self.assertEqual([info[k] for k in ("first", "online", "pure")], ["2/3", "8/9", 2])
        self.assertEqual(w["cdf"], [4, 6, 9, 9, 9, 9])
        self.assertEqual(w["mass"], [3, 2, 0, 0, 0, 4])
        self.assertEqual(w["scale"], 9)
        hidden, other = game.solve(3, [-1, 1, 1, 4])
        self.assertEqual(hidden["first"], "0")
        self.assertEqual(hidden["online"], "8/9")
        self.assertEqual(other["cdf"][0], 0)

    def test_common_bound_required(self):
        with self.assertRaises(ValueError):
            game.evaluate(3, [2, 2], [Q(1), Q(1)], [Q(0), Q(1)])
        for bad in ((-3, [1]), (1, [1.1]), (2, []), (False, [2])):
            with self.assertRaises(ValueError):
                game.solve(*bad)

    @unittest.skipUnless(os.environ.get("PURCHASE_RESULTS"), "Set PURCHASE_RESULTS to full run")
    def test_saved_median_traces(self):
        root = Path(os.environ["PURCHASE_RESULTS"]).parent
        data = json.loads((root / "online-1.json").read_bytes())
        certs = json.loads((root / "online-cases-1.json").read_bytes())
        self.assertEqual(game.summarize(data["files"]), data["summary"])
        seen = set()
        for info in data["files"].values():
            for name in game.METHODS:
                row = info[name]
                seen.update(row["cases"])
                w = certs[row["cases"][0]]
                z = Q(w["risk"], w["scale"])
                self.assertEqual(Q(row["online"]), z)
                self.assertLessEqual(Q(row["first"]), z)
                self.assertLessEqual(z, row["pure"])
        self.assertEqual(seen, set(range(len(certs))))


if __name__ == "__main__":
    unittest.main()
