"""Test the prefix-only offer rule and the pinned preflight screen without running Lean."""
from collections import Counter
from hashlib import sha256
import json
import unittest

if __package__:
    from . import prospective_blocks as panel
else:
    import prospective_blocks as panel


class OfferTests(unittest.TestCase):
    def test_fixed_before_requests(self):
        offer = "lemma first : foo x = x := rfl"
        self.assertEqual(panel.select([offer]), (1,))
        for later in ("foo x = x", "unrelated y = z"):
            lines = [offer] + [f"@[simp] theorem next{i} : {later} := by simp" for i in range(12)]
            self.assertEqual(panel.select(lines), tuple(range(1, 10)))
            self.assertEqual(panel.select(lines[:2]), (1, 2))
            self.assertEqual(panel.select(["@[simp] " + offer, *lines[1:]]), tuple(range(1, 10)))

    def test_no_substitution_after_first(self):
        lines = ["theorem early : p → q := by assumption",
                 "lemma second (h : p) : x = x := rfl",
                 "theorem ready : left x ↔ right x := by simp",
                 "def intervening := true",
                 "lemma late : after x = x := rfl",
                 "lemma later : after x = x := rfl"]
        self.assertEqual(panel.select(lines), (3,))
        self.assertEqual(panel.select(lines[4:]), (1, 2))
        lines[3] = "theorem unsupported : p := by let z := 1; trivial"
        self.assertEqual(panel.select(lines), (3, 4, 5, 6))
        lines[3] = "theorem unsupported : let y := 1; y = 1 := rfl"
        self.assertEqual(panel.select(lines), (3,))

    def test_no_prior_or_imported_files(self):
        panel.check()
        families = [f for f, *_ in panel.SCREEN]
        self.assertEqual(len(families), 110)
        self.assertEqual(len({panel.selection.bucket(f) for f in families}), 110)
        self.assertEqual(families, sorted(families,
                         key=lambda f: sha256(("prospective-v1/" + f).encode()).digest()))

    def test_whole_screen(self):
        rows = panel.cases()
        self.assertEqual([r["family"] for r in rows],
                         [f for f, _, _, issue in panel.SCREEN if issue is None])
        for row in rows:
            self.assertEqual(set(row), {"family", "group", "split", "prior", "plan"})
            self.assertEqual((row["split"], row["prior"]), ("test", False))
            self.assertEqual(row["group"], row["family"].split("/")[0])
            plan = row["plan"]
            goals = plan["goals"]
            self.assertTrue(2 <= len(goals) <= 9)
            self.assertTrue(panel.suitable(goals[0]["header"]))
            self.assertEqual([g["offset"] for g in goals], list(range(len(goals))))
            self.assertTrue(all(a["line"] < b["start"] for a, b in zip(goals, goals[1:])))
            self.assertEqual(len(plan["predicates"]), len(goals))
        counts = Counter(len(r["plan"]["goals"]) - 1 for r in rows)
        self.assertEqual(dict(counts), EXPECTED)
        data = json.dumps(rows, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
        self.assertEqual(sha256(data.encode()).hexdigest(), FINGERPRINT)


EXPECTED = {1: 27, 2: 11, 3: 9, 4: 7, 5: 3, 6: 1, 7: 1, 8: 12}
FINGERPRINT = "65fb897dd7aaefc6ebbfda68721f9b040e2e675f507c2cd15a547d5f9cb530d6"


if __name__ == "__main__":
    unittest.main()
