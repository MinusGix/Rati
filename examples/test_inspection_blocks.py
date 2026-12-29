"""Source-only tests for the second-ranked first-offer sample."""
from collections import Counter
import unittest
from unittest.mock import patch

if __package__:
    from . import inspection_blocks as panel
else:
    import inspection_blocks as panel


class InspectionTests(unittest.TestCase):
    def test_second_rank_uses_its_own_order(self):
        # First files arrive in the order A, B. Second files arrive B, A.
        # A third nomination from B must not be substituted.
        names = ["Data/A/X", "Data/B/X", "Data/B/Y", "Data/B/Z", "Data/A/Y", "Data/C/X"]
        with patch.object(panel, "order", names.index):
            a, b = panel.ranks([(f,) for f in reversed(names)])
        self.assertEqual(a, [(names[0],), (names[1],), (names[5],)])
        self.assertEqual(b, [(names[2],), (names[4],)])

    def test_pinned_owners(self):
        panel.check()
        old = (*panel.first.SCREEN, *panel.value.SCREEN)
        winners = {panel.bucket(f): (f, issue) for f, _, _, issue in old}
        self.assertEqual(len(winners), 156)
        files = [f for f, *_ in panel.SCREEN]
        self.assertEqual(len(files), 70)
        self.assertEqual(len(set(map(panel.bucket, files))), 70)
        self.assertEqual(files, sorted(files, key=panel.order))
        self.assertTrue(set(files).isdisjoint(f for f, *_ in old))
        self.assertEqual(sum(winners[panel.bucket(f)][1] is None for f in files), 40)
        self.assertEqual(sum(len(ns)-1 for _, ns, _ in panel.proposals()), 254)

    def test_schroder_command_starts(self):
        family = "Combinatorics/Enumerative/Schroder"
        ns, pin = next((ns, d) for f, ns, d in panel.proposals() if f == family)
        self.assertEqual(ns, (59, 60, 61, 63))
        raw = panel.headers(family, ns)
        self.assertEqual([g["start"] for g in raw], [59, 59, 59, 63])
        cfg = panel.plan(family, ns, pin)
        self.assertEqual(cfg["goals"], [dict(g, start=g["line"]) for g in raw])
        self.assertEqual(cfg["suppliedProof"], " by simp [largeSchroder]")
        inputs, _ = panel.ex.p.files(cfg, ())
        self.assertNotIn("theorem largeSchroder_zero", inputs["prefix.lean"])
        self.assertNotIn("largeSchroder_one", inputs["proof.txt"])

    def test_all_inputs(self):
        groups = Counter()
        inputs = []
        for f, ns, pin in panel.proposals():
            plan = panel.plan(f, ns, pin)
            inputs.append(plan)
            goals = plan["goals"]
            self.assertEqual(tuple(g["line"] for g in goals), ns)
            self.assertEqual([g["offset"] for g in goals], list(range(len(ns))))
            self.assertTrue(all(a["line"] < b["start"] for a, b in zip(goals, goals[1:])))
            self.assertEqual([g["header"] for g in goals],
                             [g["header"] for g in panel.headers(f, ns)])
            groups[f.split("/")[0]] += 1
        self.assertEqual(len(groups), 16)
        self.assertEqual(panel.ex.digest(inputs),
                         "21aad0d321cd5f5114a42d2f104f5fcc0e4a426b3490fb62c71d979b3fa06c0b")

    def test_eligibility(self):
        rows = panel.cases()
        self.assertEqual([r["family"] for r in rows],
                         [f for f, _, _, reason in panel.SCREEN if reason is None])
        self.assertEqual(panel.ex.digest(rows), CASES)
        self.assertEqual(Counter(reason for *_, reason in panel.SCREEN if reason), EXCLUDED)
        self.assertEqual(Counter(len(r["plan"]["goals"])-1 for r in rows), HORIZONS)
        for r in rows:
            self.assertEqual(set(r), {"family", "group", "split", "prior", "plan"})
            self.assertEqual(r["group"], r["family"].split("/")[0])
            self.assertEqual((r["split"], r["prior"]), ("test", False))

    def test_reject_unresolved_and_changed_eligibility(self):
        (*first, issue), *rest = panel.SCREEN
        for status in ("pending", "unresolved", ""):
            with patch.object(panel, "SCREEN", ((*first, status), *rest)):
                for run in (panel.check, panel.cases):
                    with self.assertRaisesRegex(ValueError, "Unresolved eligibility"):
                        run()
        changed = None if issue else "helper type"
        with patch.object(panel, "SCREEN", ((*first, changed), *rest)):
            with self.assertRaisesRegex(ValueError, "Changed inspection eligibility"):
                panel.check()

    def test_no_repeated_declaration(self):
        audit = panel.audit(panel.screen_rows())
        self.assertEqual(audit["files"], 70)
        for previous in audit["statements"].values():
            self.assertFalse(any(previous.values()))
        for key, impact in audit["imports"].items():
            if key.endswith("_to_inspection") or key == "within_inspection":
                self.assertEqual(impact["raw_pairs"], 0)
        self.assertFalse(any(audit["features"]["dev"].values()))


EXCLUDED = {
    "helper type": 9,
    "predicate": 1,
    "premise": 3,
    "target type": 7
}
HORIZONS = {1: 16, 2: 7, 3: 9, 4: 3, 5: 2, 6: 1, 7: 1, 8: 11}
CASES = "407db6c2d562e88f2e8b5675fefa437dad409b42a39ddd6f200e7fc5211933c3"


if __name__ == "__main__":
    unittest.main()
