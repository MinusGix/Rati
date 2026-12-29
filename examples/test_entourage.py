"""Small synthetic receipt checks. No Lean or timed commands."""
import copy
import unittest

if __package__:
    from . import entourage as e
else:
    import entourage as e


def records(order="forward"):
    routes = e.ROUTES if order == "forward" else e.ROUTES[::-1]
    rows = []
    for j, label in enumerate([3, 3, 11, 11], 1):
        for rep in range(len(routes)):
            for pos in range(len(routes)):
                name = routes[(j+rep+pos) % len(routes)]
                online = name in ("sunk", "matched")
                paid = name in ("sunk", "blind", "buy")
                action = {"blind": 1, "sunk": 2 if j <= 2 else 0,
                          "matched": 3 if j <= 2 else 0}.get(name)
                action = e.ACTIONS.index(name) if action is None else action
                solved = action in (2, 3) and j <= 2
                used = solved and action == 2
                search = 10000 + action
                setup = 1200000 if paid and j == 1 else 0
                fee = 60 if online else 0
                rows.append(dict(route=name, rep=rep, index=j, position=pos, paid=paid,
                                 action=action, label=label if online else None, fee=fee,
                                 setup=setup, usePaid=action == 2 or name == "blind",
                                 references=["ratiSourceHelper"] if used else [],
                                 work=setup+fee+search+1,
                                 primary=dict(status="accepted" if solved else "failure",
                                              work=search, used=used, message="" if solved else "x")))
    return rows + [dict(verified=5)]


class EntourageTests(unittest.TestCase):
    def test_controls(self):
        sample, labels = e.case()
        inputs, _ = e.p.files(sample["plan"], ())
        self.assertNotIn("dynEntourage_eq_inter_Ico", inputs["prefix.lean"])
        self.assertEqual(labels, [3, 3, 11, 11])
        for order in e.ORDERS:
            results = e.analyze(e.decode(records(order), order, labels))
            a = results["arms"]["sunk"]
            self.assertEqual((a["accepted"], a["used"], a["decision"]), ([59, 62], [59, 62], 240))
            self.assertEqual(results["contrasts"]["sunk_vs_direct"]["actual"]["prefix"],
                             [-200062, 799876, 799816, 799756])
            self.assertEqual(results["contrasts"]["sunk_vs_matched"]["equal_outcomes"]["prefix"],
                             [-1200000]*4)
            h = results["buy_horizon"]
            self.assertEqual(h["direct"]["equal_outcomes"]["flexible"]["switches"], 81)
            self.assertEqual(h["unfold"]["equal_outcomes"]["flexible"]["prefix"], [-1200000]*4)

    def test_reject_bad_receipts(self):
        original = records()
        for j, name, field, bad in ((1, "sunk", "label", 0), (2, "sunk", "setup", 8),
                                    (3, "sunk", "fee", 0), (4, "sunk", "usePaid", True),
                                    (2, "buy", "references", []), (1, "plain", "position", 15),
                                    (1, "blind", "paid", False), (1, "matched", "action", 2),
                                    (1, "pass", "work", 1)):
            with self.subTest(field=field):
                rows = copy.deepcopy(original)
                next(r for r in rows if r["index"] == j and r["route"] == name)[field] = bad
                with self.assertRaises(ValueError):
                    e.decode(rows, "forward", [3, 3, 11, 11])
        with self.assertRaises(ValueError):
            e.decode(original[:-1], "forward", [3, 3, 11, 11])


if __name__ == "__main__":
    unittest.main()
