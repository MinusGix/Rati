"""CPU-only checks for the third-ranked nomination screen."""
from collections import Counter
import unittest
from unittest.mock import patch

if __package__:
    from . import alternative_blocks as panel
else:
    import alternative_blocks as panel


class AlternativeTests(unittest.TestCase):
    def test_third_occurrence_order(self):
        # B precedes A at rank three, despite A owning both earlier leads.
        # C lacks a third nomination, and the fourth from A cannot fill it.
        names = ["Data/A/1", "Data/A/2", "Data/B/1", "Data/C/1", "Data/B/2",
                 "Data/B/3", "Data/A/3", "Data/C/2", "Data/A/4"]
        with patch.object(panel, "order", names.index):
            a, b, c = panel.ranks([(f,) for f in reversed(names)])
        self.assertEqual(a, [(names[0],), (names[2],), (names[3],)])
        self.assertEqual(b, [(names[1],), (names[4],), (names[7],)])
        self.assertEqual(c, [(names[5],), (names[6],)])

    def test_sources(self):
        panel.check()
        a = (*panel.first.SCREEN, *panel.value.SCREEN)
        b = panel.inspection.SCREEN
        c = panel.proposals()
        self.assertEqual((len(a), len(b), len(c)), (156, 70, 49))
        self.assertEqual(len({r[0] for r in (*a, *b, *c)}), 275)
        keys = [{panel.bucket(r[0]) for r in rows} for rows in (a, b, c)]
        self.assertTrue(keys[2] < keys[1] < keys[0])
        self.assertEqual(len(keys[2]), 49)
        self.assertEqual(c, sorted(c, key=lambda r: panel.order(r[0])))
        self.assertEqual(sum(len(ns)-1 for _, ns, _ in c), 132)

    def test_every_input(self):
        inputs = []
        for f, ns, d in panel.proposals():
            cfg = panel.plan(f, ns, d)
            self.assertEqual(cfg["goals"], panel.inspection.headers(f, ns))
            goals = cfg["goals"]
            self.assertEqual([g["offset"] for g in goals], list(range(len(ns))))
            self.assertTrue(all(a["line"] < b["start"] for a, b in zip(goals, goals[1:])))
            panel.ex.p.files(cfg, ())
            inputs.append(cfg)
        self.assertEqual(panel.ex.digest(inputs),
                         "6c34bc4b43a6e5d3998b244f4caf330c4c5879d0e1121df9075635119f1a9293")

    def test_screen_audit(self):
        audit = panel.audit(panel.screen_rows())
        self.assertEqual((audit["files"], audit["requests"], len(audit["groups"])), (49, 132, 14))
        flags = Counter((r["eligible"], r["second_eligible"]) for r in audit["buckets"].values())
        self.assertEqual(flags, {(True, True): 19, (False, True): 15, (True, False): 7,
                                 (False, False): 8})
        for key in ("first_screen", "value_screen", "inspection_screen"):
            self.assertEqual(audit["imports"]["alternative_to_" + key]["raw_pairs"], 0)
        for key, impact in audit["imports"].items():
            if key.endswith("_to_alternative") or key == "within_alternative":
                self.assertEqual(impact["raw_pairs"], 0)
        for prior in (*audit["statements"].values(), *audit["features"].values()):
            self.assertFalse(any(prior.values()))

    def test_unresolved_classification_rejected_even_if_pinned(self):
        for issue in ("pending", "unresolved", "", "miss"):
            fake = ((*panel.SCREEN[0][:3], issue),)
            with patch.object(panel, "SCREEN", fake), patch.object(panel, "ELIGIBILITY_DIGEST",
                                                                    panel.pin(fake)):
                with self.assertRaisesRegex(ValueError, "Unresolved eligibility"):
                    panel.cases()

    def test_changed_classification_rejected(self):
        (family, ns, pin, issue), *rest = panel.SCREEN
        changed = "helper type" if issue is None else None
        with patch.object(panel, "SCREEN", ((family, ns, pin, changed), *rest)):
            with self.assertRaisesRegex(ValueError, "Changed alternative eligibility"):
                panel.cases()

    def test_pinned_cases(self):
        rows = panel.cases()
        self.assertEqual([r["family"] for r in rows],
                         [f for f, _, _, issue in panel.SCREEN if issue is None])
        self.assertEqual(panel.ex.digest(rows), CASES)
        self.assertEqual(Counter(issue for *_, issue in panel.SCREEN if issue), EXCLUDED)
        self.assertEqual(Counter(len(r["plan"]["goals"])-1 for r in rows), HORIZONS)
        for r in rows:
            self.assertEqual(set(r), {"family", "group", "split", "prior", "plan"})
            self.assertEqual(r["group"], r["family"].split("/")[0])
            self.assertEqual((r["split"], r["prior"]), ("test", False))

    def test_extra_worker_rejected(self):
        with self.assertRaisesRegex(ValueError, "one worker"):
            next(panel.scan(None, jobs=2))


EXCLUDED = {
    "helper type": 9,
    "premise": 3,
    "target type": 3,
    "source replay": 1,
    "syntax": 1
}
HORIZONS = {1: 15, 2: 8, 3: 2, 4: 1, 6: 2, 7: 1, 8: 3}
CASES = "dc65342269e1bac251bc16fef80e0facf0b29d02e82d4809f3d878068fcfc0f1"


if __name__ == "__main__":
    unittest.main()
