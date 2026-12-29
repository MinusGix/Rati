"""Guard the residual benchmark's selection, anonymity and split boundaries."""
from collections import Counter
from hashlib import sha256
import json
import unittest

if __package__:
    from . import proof_benchmark as a2, residual_sources as src, reuse_transfer, stop_benchmark as a3
    from . import stop_challenge as challenge
else:
    import proof_benchmark as a2, residual_sources as src, reuse_transfer, stop_benchmark as a3
    import stop_challenge as challenge


class SourceTests(unittest.TestCase):
    def test_frozen_sample(self):
        totals, hard, families = Counter(), Counter(), Counter()
        fingerprint = sha256()
        for number, (split, family, goals) in enumerate(src.entries()):
            families[split] += 1
            totals[split] += len(goals)
            hard[split] += sum(map(src.stress, goals))
            self.assertTrue(15 <= len(goals) <= 18)
            last = 0
            for i, g in enumerate(goals):
                self.assertLess(last, g["start"])
                self.assertLessEqual(g["start"], g["line"])
                self.assertEqual(g["offset"], number + i)
                last = g["line"]
            record = dict(split=split, family=family, source_sha256=src.SOURCES[number][3],
                          goals=goals)
            fingerprint.update((json.dumps(record, ensure_ascii=False) + "\n").encode())
        self.assertEqual(totals, {"train": 178, "val": 108, "test": 211})
        self.assertEqual(hard, {"train": 35, "val": 14, "test": 23})
        self.assertEqual(families, {"train": 10, "val": 6, "test": 12})
        self.assertEqual(fingerprint.hexdigest(),
                         "2e03734a6989015872d81dfe822734c365b1b82aba1d435fba43bc705b52175d")

    def test_fresh_families_and_headers(self):
        files = {f for _, f, _, _ in (*a2.SOURCES, *a3.SOURCES)}
        files.update(row[0] for row in (*challenge.SOURCES, *reuse_transfer.BLOCKS))
        files.update(("Data/List/Rotate", "Data/Finset/Card"))
        seen = set()
        for i, (_, f, count, digest) in enumerate(a2.SOURCES):
            seen.update("".join(g["header"].split()) for g in a2.sample(f, i, count, digest))
        for entry in (*a3.manifest(), *challenge.manifest()):
            seen.update("".join(g["header"].split()) for g in entry["goals"])
        for _, f, goals in src.entries():
            self.assertNotIn(f, files)
            files.add(f)
            for g in goals:
                key = "".join(g["header"].split())
                self.assertNotIn(key, seen)
                seen.add(key)

    def test_name_and_proof_do_not_select(self):
        a = "lemma x {p : Prop} (h : p) : p := h"
        b = "lemma y {p : Prop} (h : p) : p := by have z : p := h; exact z"
        left, right = [next(src.eligible([s])) for s in (a, b)]
        self.assertEqual(left["header"], " {p : Prop} (h : p) : p")
        self.assertEqual(left["header"], right["header"])
        self.assertTrue(src.stress(dict(header=" : [[a, b]] = x")))
        self.assertFalse(src.stress(left))


if __name__ == "__main__":
    unittest.main()
