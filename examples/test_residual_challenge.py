"""Check the challenge lock and exclusions without running proof search."""
from hashlib import sha256
import json
import unittest

if __package__:
    from . import proof_benchmark as a2, proof_probe, residual_blocks, residual_challenge as sample
    from . import reuse_transfer, source_reuse, stop_benchmark as a3, stop_challenge
else:
    import proof_benchmark as a2, proof_probe, residual_blocks, residual_challenge as sample
    import reuse_transfer, source_reuse, stop_benchmark as a3, stop_challenge


def signatures(goals):
    return {"".join(g["header"].split()) for g in goals}


class ChallengeTests(unittest.TestCase):
    def test_comparisons(self):
        for header in (" (h : a < b) : a ≤ c", " : x ≥ y → y > z"):
            self.assertTrue(sample.multiple(header))
        for header in (" : x ≤ y -> p", " : x < y => p", " : x <;> y", " : x < y ↔ x <> y",
                       " : { x // x < y ∧ y ≤ z }", " : ⟨x < y, a ≤ b⟩", " : by x < y ≤ z",
                       ' : "x < y ≤ z"'):
            self.assertFalse(sample.multiple(header))
        goal = next(sample.src.eligible(["theorem t : x < z := by have h : x ≤ y := h₀"]))
        self.assertFalse(sample.multiple(goal["header"]))

    def test_frozen_sample(self):
        fingerprint = sha256()
        total = 0
        for i, (split, family, goals) in enumerate(sample.entries()):
            self.assertEqual(split, "challenge")
            self.assertTrue(all(sample.multiple(g["header"]) for g in goals))
            self.assertEqual([g["offset"] for g in goals], list(range(i, i + len(goals))))
            self.assertEqual(len(goals), min(10, sample.SOURCES[i][2]))
            total += len(goals)
            record = dict(split=split, family=family, source_sha256=sample.SOURCES[i][3],
                          goals=goals)
            fingerprint.update((json.dumps(record, ensure_ascii=False) + "\n").encode())
        self.assertEqual((len(sample.SOURCES), total), (14, 138))
        self.assertEqual(fingerprint.hexdigest(),
                         "53f1809afee8e7501724d6ada1d9e8ca252183149d34bc601305895a10371900")

    def test_disjoint(self):
        files = {"Data/List/Rotate", "Data/Finset/Card"}
        # All matching Finset/Card headers, including those outside the first probe.
        seen = {"".join((m[1] + ":" + m[2]).split())
                for line in proof_probe.SOURCE.read_text().splitlines()
                if (m := proof_probe.HEADER.match(line))}
        for i, (_, f, n, digest) in enumerate(a2.SOURCES):
            files.add(f)
            seen.update(signatures(a2.sample(f, i, n, digest)))
        files.update(f for _, f, *_ in a3.SOURCES)
        files.update(f for f, *_ in (*stop_challenge.SOURCES, *reuse_transfer.BLOCKS))
        for entry in (*a3.manifest(), *stop_challenge.manifest(), source_reuse.manifest()):
            seen.update(signatures(entry["goals"]))
        for spec in reuse_transfer.BLOCKS:
            seen.update(signatures(reuse_transfer.plan(*spec)["goals"]))
        for _, f, plan in residual_blocks.entries():
            files.add(f)
            seen.update(signatures(plan["goals"]))
        for _, f, goals in sample.src.entries():
            files.add(f)
            seen.update(signatures(goals))

        for _, f, goals in sample.entries():
            self.assertNotIn(f, files)
            files.add(f)
            headers = signatures(goals)
            self.assertEqual(len(headers), len(goals))
            self.assertFalse(headers & seen)
            seen.update(headers)


if __name__ == "__main__":
    unittest.main()
