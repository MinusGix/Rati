"""Verify the confirmation lock, ordinary sampling and exclusions."""
from hashlib import sha256
import json
import unittest

if __package__:
    from . import proof_benchmark as a2, proof_probe, residual_blocks, residual_challenge
    from . import residual_confirmation as panel, reuse_transfer, source_reuse
    from . import stop_benchmark as a3, stop_challenge
else:
    import proof_benchmark as a2, proof_probe, residual_blocks, residual_challenge
    import residual_confirmation as panel, reuse_transfer, source_reuse
    import stop_benchmark as a3, stop_challenge


def signatures(goals):
    return {"".join(g["header"].split()) for g in goals}


class ConfirmationTests(unittest.TestCase):
    def test_frozen_panel(self):
        digest = sha256()
        total = 0
        for i, (split, family, goals) in enumerate(panel.entries()):
            self.assertEqual(split, "confirmation")
            self.assertEqual(len(goals), 16)
            self.assertEqual([g["offset"] for g in goals], list(range(i, i + 16)))
            total += len(goals)
            record = dict(split=split, family=family, source_sha256=panel.SOURCES[i][3],
                          goals=goals)
            digest.update((json.dumps(record, ensure_ascii=False) + "\n").encode())
        self.assertEqual((len(panel.SOURCES), total), (12, 192))
        self.assertEqual(digest.hexdigest(),
                         "8eab490a8177d4b14965877bc128146f86a1985eb023b992a0f63617a0e0fc3c")

    def test_no_stratification(self):
        for _, f, goals in panel.entries():
            lines = (panel.MATHLIB / (f + ".lean")).read_text().splitlines()
            pool = list(panel.src.eligible(lines))
            expected = [pool[j * (len(pool) - 1) // 15] for j in range(16)]
            self.assertEqual([g["line"] for g in goals], [g["line"] for g in expected])

    def test_disjoint(self):
        files = {"Data/List/Rotate", "Data/Finset/Card"}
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
        for _, f, goals in (*panel.src.entries(), *residual_challenge.entries()):
            files.add(f)
            seen.update(signatures(goals))

        for _, f, goals in panel.entries():
            self.assertNotIn(f, files)
            files.add(f)
            headers = signatures(goals)
            self.assertEqual(len(headers), len(goals))
            self.assertFalse(headers & seen)
            seen.update(headers)


if __name__ == "__main__":
    unittest.main()
