"""Check the frozen natural requests and their separation from replay metadata."""
import json
import re
import unittest

if __package__:
    from . import transfer_streams as t
else:
    import transfer_streams as t


class TransferStreamsTests(unittest.TestCase):
    def test_chronological_distinct_source_declarations(self):
        meta = t.metadata()
        self.assertEqual(len(meta), 13)
        self.assertEqual(len({row["group"] for row in meta.values()}), 8)
        old = {name for _, items in t.mixed.streams() for name, _ in items}
        identities, headers = set(), set()
        for key, items in t.streams():
            row = meta[key]
            data, (mod, first, last) = t.files(key, items)
            lines = data["check.lean"].splitlines()[:-1]
            self.assertEqual(mod, "Mathlib." + row["family"].replace("/", "."))
            self.assertEqual((first, last), (row["cut"]+1, len(lines)+1))
            self.assertEqual(data["prefix.lean"], "\n".join(lines[:first-1]) + "\n" + t.mixed.MARKER)
            # Independently enumerate source starts. Include multiline statements
            # and inline attributes, never include generated duals or aliases.
            expected = [n for n in range(first, row["stop"]+1)
                        if n not in row["excluded"] and re.search(r"\b(?:theorem|lemma) ", lines[n-1])]
            self.assertEqual(expected, row["lines"])
            self.assertEqual(json.loads(data["names.json"]), [name for name, _ in items])
            requests = data["requests.jsonl"].splitlines()
            for n, (name, header), req in zip(expected, items, requests, strict=True):
                source_name = re.search(r"\b(?:theorem|lemma) (\S+)", lines[n-1]).group(1)
                self.assertEqual(name, t.WINDOWS[key].namespace + source_name)
                self.assertEqual(json.loads(req), dict(
                    header=header, predicate=t.mixed.bundle.source_reuse.signature(header, infer=True)))
                self.assertNotIn(name, old | identities)
                identities.add(name)
                headers.add(" ".join(header.split()))
        self.assertEqual((len(identities), len(headers)), (172, 172))

    def test_no_edited_stream(self):
        items = dict(t.streams())["linear"]
        for altered in (items[::-1], items[1:], items + items[-1:]):
            with self.assertRaisesRegex(ValueError, "Altered requests"):
                t.files("linear", altered)

    def test_preflight_controls(self):
        meta = t.metadata()
        self.assertEqual(sum(m["proposals"] for m in meta.values()), 24)
        self.assertEqual(sum(m["accepted"] for m in meta.values()), 18)
        self.assertEqual({k for k, m in meta.items() if not m["le_antisymm_iff"]}, {"list"})
        self.assertEqual({k for k, m in meta.items() if m["prior_purchase"]}, {"finset", "lattice"})
        self.assertEqual(meta["lattice"]["notation"], ["Min.min", "Max.max"])
        self.assertEqual(sum(len(m["prior_lines"]) for m in meta.values()), 8)
        self.assertEqual(sum(len({e["index"] for e in m["existing"]}) for m in meta.values()), 16)
        self.assertEqual(sum(e["same_type"] for m in meta.values() for e in m["existing"]), 6)
        for m in meta.values():
            n = m["proposals"]
            self.assertEqual(m["rejected"], n - sum(m["established"]))
            self.assertTrue(set(m["prior_lines"]) <= set(m["lines"]))
            self.assertTrue(set(m["notation"]) <= set(m["ops"]))
            for v in ("ops", "sources", "relations", "established"):
                self.assertEqual(len(m[v]), n)
            for prior in m["existing"]:
                self.assertIn(prior["index"], range(n))
                self.assertIn("↔", prior["type"])


if __name__ == "__main__":
    unittest.main()
