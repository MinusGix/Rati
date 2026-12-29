"""The compact replay should need no model predictions or live measurements."""
import contextlib
import io
import unittest

if __package__:
    from . import alternative_replay as replay, alternative_report as report
else:
    import alternative_replay as replay
    import alternative_report as report


def example(panel, solved=True):
    ap = replay.ap
    q = ap.Request(34, 3, (False, solved, False), (10, 10, 10), False)
    file = ap.File("Sample/"+panel, "d", 3, 12, (q,))
    models = [[0]*ap.WIDTH for _ in ap.LIVE]
    record = next(report.detail([file], models, panel))
    return {k: str(v) for k, v in record.items() if k not in ap.LIVE}


class ReplayTests(unittest.TestCase):
    def test_no_dependence_on_held_out_or_prediction_columns(self):
        panels = [example(k) for k in replay.study.PRIOR]

        def run(held):
            source = report.review.csv_text([dict(row, joint="ignore") for row in panels+[held]])
            with contextlib.redirect_stdout(io.StringIO()):
                return replay.refit(io.StringIO(source))

        yes = run(example("third"))
        no = run(example("third", False))
        self.assertEqual(yes[:-1], no[:-1])
        for kind in ("original", "gain", "pooled", "regret"):
            for scores, net in [(yes[-1], replay.ap.PRICE-3), (no[-1], -3)]:
                self.assertEqual(scores["joint", kind]["net"], str(net))

    def test_reject_bad_input(self):
        row = example("train")
        for key, bad in (("proved_expand", "bad"), ("gain_expand", "77"),
                         ("label", "16"), ("request", "2"), ("hint", "")):
            with self.subTest(key=key), self.assertRaises(ValueError):
                replay.files([dict(row, **{key: bad})])
        with self.assertRaises(ValueError):
            replay.files([row, dict(row, request=2, lookup_if_paid=99)])
        with self.assertRaises(ValueError):
            replay.files([row, example("another"), row])

    def test_enforce_distinct_and_ordered_panels(self):
        train, val = example("train"), example("val")
        good = [example(k) for k in (*replay.study.PRIOR, "third")]
        for rows in ([train, dict(val, family=train["family"])], [val, train], good[:-1], good+[train]):
            with self.assertRaises(ValueError):
                list(replay.panels(io.StringIO(report.review.csv_text(rows))))
