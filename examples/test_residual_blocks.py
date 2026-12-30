"""Check source identities and split boundaries without running any tactics."""
from collections import Counter
from hashlib import sha256
import json
import unittest

if __package__:
    from . import residual_blocks as blocks, residual_sources, stop_challenge
else:
    import residual_blocks as blocks, residual_sources, stop_challenge

transfer = blocks.reuse_transfer
a3 = stop_challenge.bench
a2 = a3.a2


class BlockTests(unittest.TestCase):
    def test_locked_manifest(self):
        files, targets = Counter(), Counter()
        digest = sha256()
        for record in blocks.manifest():
            files[record["split"]] += 1
            targets[record["split"]] += len(record["plan"]["goals"]) - 1
            digest.update((json.dumps(record, ensure_ascii=False) + "\n").encode())
        self.assertEqual(files, dict(train=9, val=5, test=7))
        self.assertEqual(targets, dict(train=65, val=40, test=54))
        self.assertEqual(digest.hexdigest(),
                         "d71669a18e89b0c4cf9244ce24b69f8f2e429c834daa11942061a47c4a139131")

    def test_disjoint_files_and_anonymous_statements(self):
        files = {"Data/List/Rotate", "Data/Finset/Card"}
        files.update(b[1] for b in (*a2.SOURCES, *a3.SOURCES, *residual_sources.SOURCES))
        files.update(b[0] for b in (*stop_challenge.SOURCES, *transfer.BLOCKS))
        prior = [a2.sample(f, i, n, d) for i, (_, f, n, d) in enumerate(a2.SOURCES)]
        prior.extend(b["goals"] for b in (*a3.manifest(), *stop_challenge.manifest()))
        prior.extend(gs for _, _, gs in residual_sources.entries())
        prior.extend(transfer.plan(*b)["goals"] for b in transfer.BLOCKS)
        prior.append(transfer.src.manifest()["goals"])
        headers = {"".join(g["header"].split()) for group in prior for g in group}
        for _, family, plan in blocks.entries():
            self.assertNotIn(family, files)
            files.add(family)
            for goal in plan["goals"]:
                key = "".join(goal["header"].split())
                self.assertNotIn(key, headers)
                headers.add(key)

    def test_consecutive_headers_and_only_the_helper_proof(self):
        for _, family, plan in blocks.entries():
            text = (blocks.MATHLIB / f"{family}.lean").read_text().splitlines()
            goals = plan["goals"]
            self.assertTrue(6 <= len(goals) - 1 <= 8)
            # In these pinned slices all commands start in column one. Every
            # nonempty unindented line is a theorem, attribute or comment.
            lines = [i for i in range(goals[0]["line"], goals[-1]["line"] + 1)
                     if text[i-1] and not text[i-1].startswith((" ", "--", "/--", "@["))]
            self.assertEqual(lines, [g["line"] for g in goals], family)
            for i, g in enumerate(goals):
                self.assertEqual(i, g["offset"])
                self.assertLessEqual(g["start"], g["line"])
                src = "\n".join(text[g["line"]-1:g["line"]+4])
                self.assertTrue(src.startswith("theorem " + g["target"] + g["header"] + " :="))
                self.assertNotIn(":=", g["header"])
                self.assertTrue(plan["predicates"][i].endswith(" : Prop)"))
            helper = "\n".join(text[lines[0]-1:goals[1]["start"]-1]).rstrip()
            prefix = "theorem " + goals[0]["target"] + goals[0]["header"] + " :="
            self.assertEqual(prefix + plan["suppliedProof"], helper)


if __name__ == "__main__":
    unittest.main()
