"""Audit the block manifest without running proofs on the targets."""
from collections import Counter
from hashlib import sha256
import json
import unittest

if __package__:
    from . import acquisition_blocks as blocks, acquisition_selection as selection
else:
    import acquisition_blocks as blocks, acquisition_selection as selection


class AcquisitionBlocksTests(unittest.TestCase):
    def test_anchors(self):
        original = list(blocks.residual_blocks.entries())
        anchors = list(blocks.anchors())
        self.assertEqual(len(anchors), 21)
        self.assertEqual({f for _, f, _ in anchors}, set(blocks.ANCHOR_GROUPS))
        for (_, f, old), (group, path, cfg) in zip(original, anchors, strict=True):
            self.assertEqual((f, blocks.ANCHOR_GROUPS[f]), (path, group))
            for key in ("source", "sha256", "goals", "predicates", "suppliedProof", "cap"):
                self.assertEqual(cfg[key], old[key])

    def test_frozen_queue(self):
        families = [f for _, f, *_ in blocks.SCREEN]
        self.assertEqual(len(set(families)), 210)
        self.assertEqual(len(families), 210)
        self.assertFalse(set(families) & selection.excluded())
        self.assertLessEqual(max(Counter(map(selection.bucket, families)).values()), 5)
        self.assertEqual({f for _, f, _, _, issue in blocks.SCREEN if not issue},
                         {f for _, f, _ in blocks.entries()})
        selection.check()

    def test_early_source_and_exact_supply(self):
        for _, f, p in blocks.entries():
            gs = p["goals"]
            self.assertTrue(6 <= len(gs) <= 9)
            self.assertEqual(len(p["predicates"]), len(gs))
            self.assertIsNone(p["unfoldKey"])
            src = (blocks.MATHLIB / f"{f}.lean").read_text().splitlines()
            self.assertIsNotNone(selection.score(src, gs))
            prior = 0
            for i, g in enumerate(gs):
                self.assertEqual(set(g), {"line", "start", "offset", "header", "target"})
                self.assertEqual(g["offset"], i)
                self.assertTrue(prior < g["start"] <= g["line"])
                command = "\n".join(src[g["line"] - 1:g["line"] + 4])
                heading = blocks.INTRO.match(command)
                self.assertEqual(heading[1], g["target"])
                self.assertTrue(command[heading.end()-1:].startswith(g["header"] + " :="))
                self.assertNotIn(":=", g["header"])
                self.assertEqual(p["predicates"][i], blocks.src.signature(g["header"], infer=True))
                prior = g["line"]
            given = "\n".join(src[gs[0]["line"]-1:gs[1]["start"]-1]).rstrip()
            intro = blocks.INTRO.match(given)
            self.assertEqual(given[intro.end()-1:], gs[0]["header"] + " :=" + p["suppliedProof"])

    def test_parallel_statements_do_not_cross_groups(self):
        # Some parallel List, Multiset and Finset statements coincide in text
        # but refer to different definitions. Keep them in the same group.
        owners = {}
        for group, _, p in (*blocks.anchors(), *blocks.entries()):
            for goal in p["goals"]:
                key = "".join(goal["header"].split())
                self.assertEqual(group, owners.setdefault(key, group))

    def test_score_does_not_read_proofs(self):
        def choice(body):
            names = ["ident", "other", "third", "fourth", "fifth", "sixth"]
            return selection.best([
                f"theorem {n} (a : α) : sample a = a := {body}" for n in names])
        self.assertIsNotNone(choice("proof"))
        self.assertEqual(choice("proof"), choice("by simp only [something]"))

    def test_fingerprint(self):
        records = [*blocks.anchors(), *blocks.entries()]
        data = json.dumps(records, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
        self.assertEqual(sha256(data.encode()).hexdigest(),
                         "abc070b6483f6ace14fca2ccb99d63128a06e6b30eaf5812261514914a90077f")


if __name__ == "__main__":
    unittest.main()
