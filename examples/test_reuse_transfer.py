"""Check the held-out C1 plans and contrasts. Use TRANSFER_RESULTS to audit receipts."""
import json
import os
from pathlib import Path
import unittest

if __package__:
    from . import reuse_transfer as t, stop_challenge as stress
else:
    import reuse_transfer as t
    import stop_challenge as stress


class TransferTests(unittest.TestCase):
    def test_separate_files_and_fixed_targets(self):
        seen = {b[1] for b in stress.bench.SOURCES + stress.bench.a2.SOURCES}
        seen.update(b[0] for b in stress.SOURCES)
        seen.add("Data/List/Rotate")
        for b in t.BLOCKS:
            self.assertNotIn(b[0], seen)
            seen.add(b[0])
            plan = t.plan(*b)
            self.assertEqual(len(plan["goals"]), 9)
            self.assertEqual(len(plan["routes"]), plan["repeats"])
            self.assertEqual(tuple(g["line"] for g in plan["goals"]), b[2])
            self.assertTrue(all(":=" not in g["header"] for g in plan["goals"]))
            self.assertTrue(all(p.endswith(" : Prop)") for p in plan["predicates"]))

    def test_gains_and_losses(self):
        a = {"solved": [4, 7], "heartbeats": 20}
        b = {"solved": [4, 8], "heartbeats": 13}
        self.assertEqual(t.compare(a, b), dict(lost=[7], gained=[8], saved=7))

    def test_price_and_retention(self):
        reports = {k: dict(solved=[1], heartbeats=7) for k in t.src.ROUTES}
        reports["purchase_then_unfold"] = dict(solved=[1, 2], heartbeats=12)
        r = t.totals({"sample": {"contrasts": t.comparisons(reports)}})
        self.assertEqual(r["buy"]["tie_raw_hb"], 5)
        self.assertEqual(r["stop"]["tie_raw_hb"], 5)
        self.assertFalse(r["stop"]["robust"])
        self.assertTrue(r["buy_alone"]["robust"])

    @unittest.skipUnless(os.getenv("TRANSFER_RESULTS"), "Set TRANSFER_RESULTS to the four blocks")
    def test_receipts(self):
        folder = Path(os.environ["TRANSFER_RESULTS"])
        results = t.replay(folder)
        for _, key, lines, _ in t.BLOCKS:
            arm = results[key]["routes"]
            for name, r in arm.items():
                self.assertTrue(set(r["used"]) <= set(r["solved"]) <= set(lines[1:]))
                self.assertEqual(r["setup"] > 0, "purchase" in name)
            if key in ("Finset.powerset", "Finset.range"):
                # These depend on the helper via a private simp theorem.
                self.assertEqual(len(arm["purchase_direct"]["used"]), 2)
            data = (folder / key / "source.jsonl").read_text().splitlines()
            raw = [json.loads(s) for s in data]
            self.assertEqual(len(raw), 6 + 8 * 6 * 6)
            with self.assertRaises(ValueError):
                t.src.combined_summary(raw[1:], lines)


if __name__ == "__main__":
    unittest.main()
