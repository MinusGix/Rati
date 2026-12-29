"""Small finite checks plus optional audits of the measured A3 replay."""
from itertools import combinations
import json
import os
from pathlib import Path
from statistics import mean
import tempfile
import unittest

if __package__:
    from . import stop_analysis as a
    from . import stop_challenge as stress
else:
    import stop_analysis as a
    import stop_challenge as stress


class AnalysisTests(unittest.TestCase):
    def test_blind_against_enumeration(self):
        deltas = [10, -2, 12, 5]
        costly = [True, False, False, True]
        for k in range(5):
            s = a.blind(deltas, costly, k)
            sets = list(combinations(range(4), k))
            losses = [sum(costly[i] for i in ix) for ix in sets]
            self.assertEqual(s["expected_lost"], mean(losses))
            self.assertEqual(s["no_loss"], losses.count(0) / len(sets))
            self.assertEqual(s["expected_saved_hb"], mean(sum(deltas[i] for i in ix) for ix in sets))
        self.assertEqual(a.blind([], [], 0)["no_loss"], 1)
        with self.assertRaises(ValueError):
            a.blind([], [], 1)

    def test_coverage_sets_and_cutoff(self):
        def pair(i, short, full, cost):
            fused = a.Attempt(full, cost, 110)
            prefix = a.Attempt(short, 700, 50)
            always = a.fit.Run(full, cost, 110, short, 50, 0, cost - 50, not short)
            staged = a.fit.Goal("source", i, always, always, always, ())
            return a.Paired(staged, fused, prefix, prefix, False)

        pairs = [pair(1, False, True, 1001), pair(2, True, False, 1000),
                 pair(3, True, True, 101), pair(4, False, True, 1000)]
        arms = a.compare(pairs, 1)["arms"]
        self.assertEqual(arms["single"]["lost"], ["source:1", "source:4"])
        self.assertEqual(arms["single"]["gained"], ["source:2"])
        self.assertEqual(arms["cutoff"]["lost"], ["source:1"])
        self.assertEqual(arms["cutoff"]["raw_hb"], 3101)
        self.assertEqual(arms["oracle"]["raw_hb"], 2802)
        self.assertFalse(arms["oracle"]["lost"])
        with self.assertRaises(ValueError):
            a.compare(pairs * 2, 1)

    def test_stress_sample_is_new_and_locked(self):
        entries = list(stress.manifest())
        self.assertEqual(sum(len(e["goals"]) for e in entries), 45)
        b = a.fit.bench
        known = {s[1] for s in b.SOURCES + b.a2.SOURCES}
        old = {"".join(g["header"].split()) for e in b.manifest() for g in e["goals"]}
        path = Path(stress.__file__).with_name("stop_policy.json")
        self.assertEqual(a.fit.digest(path), stress.POLICY)
        tree = json.loads(path.read_bytes())
        for entry in entries:
            self.assertNotIn(entry["family"], known)
            for goal in entry["goals"]:
                self.assertNotIn("".join(goal["header"].split()), old)
                self.assertFalse(b.decision(tree, b.features_of(goal["header"], 0)))


@unittest.skipUnless(os.getenv("A3_RESULTS"), "Set A3_RESULTS to an A3 directory with test1")
class ReplayTests(unittest.TestCase):
    def test_measured_and_tampered(self):
        data = Path(os.environ["A3_RESULTS"])
        directory = data / "test1"
        result = a.analyze(data, directory)
        self.assertEqual(result["policy_sha256"], stress.POLICY)
        self.assertEqual(result["total"]["goals"], 150)
        # Alter the decision or remove the charge from a different copy.
        with tempfile.TemporaryDirectory() as tmp:
            dst = Path(tmp)
            name = "single_test.jsonl"
            ctrl = "single_test_controls.jsonl"
            (dst / ctrl).write_bytes((directory / ctrl).read_bytes())
            rows = [json.loads(s) for s in (directory / name).read_text().splitlines()]
            r = next(r for r in rows if r["method"] == "single")
            tree = json.loads((data / "frozen" / "policy.json").read_bytes())
            for k, change in [("allowed", not r["allowed"]), ("decision_hb", 0),
                              ("policy_sha256", "stale"), ("source_sha256", "altered")]:
                old, r[k] = r[k], change
                (dst / name).write_text("".join(json.dumps(q) + "\n" for q in rows))
                with self.assertRaises(ValueError):
                    list(a.fit.trials(dst, "test", tree, stress.POLICY, single=True))
                r[k] = old


if __name__ == "__main__":
    unittest.main()
