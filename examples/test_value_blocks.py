"""Source-only checks for the numerical forecast reserve."""
from collections import Counter
from hashlib import sha256
import unittest

if __package__:
    from . import value_blocks as panel
else:
    import value_blocks as panel


class ReserveTests(unittest.TestCase):
    def test_remaining_winners(self):
        panel.check()
        earlier = panel.first.SCREEN
        all_files = [f for f, *_ in (*earlier, *panel.SCREEN)]
        self.assertEqual((len(earlier), len(panel.SCREEN)), (110, 46))
        self.assertEqual(len({panel.first.selection.bucket(f) for f in all_files}), 156)
        self.assertEqual(all_files, sorted(all_files,
                         key=lambda f: sha256(("prospective-v1/" + f).encode()).digest()))
        self.assertEqual(sum(len(ns)-1 for _, ns, _ in panel.proposals()), 120)

    def test_eligibility(self):
        rows = panel.cases()
        self.assertEqual([r["family"] for r in rows],
                         [f for f, _, _, reason in panel.SCREEN if reason is None])
        self.assertEqual(Counter(reason for *_, reason in panel.SCREEN if reason), EXCLUDED)
        self.assertEqual(panel.ex.digest(rows), CASES)
        self.assertEqual(Counter(len(r["plan"]["goals"])-1 for r in rows), HORIZONS)
        for r in rows:
            self.assertEqual(set(r), {"family", "group", "split", "prior", "plan"})
            self.assertEqual(r["group"], r["family"].split("/")[0])
            self.assertEqual((r["split"], r["prior"]), ("test", False))
            gs = r["plan"]["goals"]
            self.assertTrue(panel.first.suitable(gs[0]["header"]))
            self.assertEqual([g["offset"] for g in gs], list(range(len(gs))))
            self.assertTrue(all(a["line"] < b["start"] for a, b in zip(gs, gs[1:])))

    def test_no_repeated_declaration(self):
        audit = panel.audit(panel.screen_rows(panel.SCREEN))
        self.assertEqual(audit["files"], 46)
        for previous in audit["statements"].values():
            self.assertFalse(any(previous.values()))
        for key, impact in audit["imports"].items():
            if key.endswith("_to_reserve") or key == "within_reserve":
                self.assertEqual(impact["raw_pairs"], 0)
        self.assertFalse(any(audit["features"]["dev"].values()))


EXCLUDED = {
    "helper type": 9,
    "target type": 1,
    "helper relation": 1,
    "predicate": 1,
    "cursor": 1
}
HORIZONS = {1: 12, 2: 9, 3: 3, 4: 2, 5: 4, 6: 1, 7: 2}
CASES = "9376c5b6f2f5693ea091350b8c646fc595ba132df681b68e60c53c7209b0396c"


if __name__ == "__main__":
    unittest.main()
