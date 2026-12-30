"""Exact held-out transfer experiment for the binary concept model.

Run with Python 3.10+ and no dependencies. The learner receives pairs of
short words and one bit per pair. Only the teacher and evaluator see RULE.
The learner knows that words act by composing binary toggles. Independent
enumeration of consistent rules is used as a test oracle, never for training.
"""
from fractions import Fraction as Q
from statistics import mean

DIM = 8
VECTORS = range(1 << DIM)
HALF = Q(1, 2)
RULE = 0b10110100
Word = tuple[int, ...]


def mask(word: Word) -> int:
    x = 0
    for symbol in word:
        x ^= 1 << symbol
    return x


def evaluate(rule: int, x: int) -> int:
    return (rule & x).bit_count() % 2


class Learner:
    """Online elimination for relations, one projected step for orientation."""

    def __init__(self):
        self.rows: dict[int, tuple[int, int]] = {}
        self.orientation = HALF

    def reduce(self, x: int) -> tuple[int, int]:
        y = 0
        while x and (pivot := x.bit_length() - 1) in self.rows:
            rx, ry = self.rows[pivot]
            x ^= rx
            y ^= ry
        return x, y

    def observe(self, left: Word, right: Word, difference: int) -> None:
        x, y = self.reduce(mask(left) ^ mask(right))
        if x:
            self.rows[x.bit_length() - 1] = x, y ^ difference
        elif difference != y:
            raise ValueError("The new contrast contradicts the transcript")

    def price(self, word: Word) -> Q:
        x, y = self.reduce(mask(word))
        if x:
            return HALF
        return 1 - self.orientation if y else self.orientation

    def anchor(self, label: int) -> None:
        # price(empty) <= 0 or -price(empty) <= -1, each with unit step.
        sign = 1 if label == 0 else -1
        grad = sign * max(0, sign * (self.price(()) - label))
        self.orientation = Q(min(1, max(0, self.orientation - grad)))


def lessons(repeat: bool):
    # Seven independent even rows, then one odd row. In the control the
    # prefixes change but the same direction is taught eight times.
    for i in range(DIM):
        row = (i, i + 1) if i < DIM - 1 else (0, 2, 4)
        left = (i, (i + 3) % DIM, i)
        right = left + ((0, 1) if repeat else row)
        yield left, right, evaluate(RULE, mask(left) ^ mask(right))


# One long expression for every vector, including the zero vector.
TEST = [tuple(range(DIM)) * 2 + tuple(i for i in range(DIM) if x >> i & 1)
        for x in VECTORS]


def check(model: Learner, candidates: list[int], start: int, rename: Word):
    r = len(model.rows)
    assert len(candidates) == 2 ** (DIM - r)
    scores, broken = [], []
    for word in TEST:
        x = mask(word)
        p = model.price(tuple(rename[i] for i in word))
        votes = sum(start ^ evaluate(rule, x) for rule in candidates)
        assert p == Q(votes, len(candidates))
        scores.append((p - (start ^ evaluate(RULE, x))) ** 2)
        # Expected error if the held-out labels are uniformly shuffled
        # among balanced binary tables. Each individual label is then fair.
        broken.append((p**2 + (1 - p)**2) / 2)
    gain = Q(2**r, 4 * len(TEST))
    assert mean(scores) == Q(1, 4) - gain and mean(broken) == Q(1, 4) + gain
    return r, len(candidates), mean(scores), mean(broken)


def experiment(repeat: bool, start: int, rename: Word):
    def relabel(word):
        return tuple(rename[i] for i in word)

    model, hidden = Learner(), Learner()
    # Anchor once. Subsequent relations must reuse that parameter.
    model.anchor(start)
    candidates = list(VECTORS)
    results = [check(model, candidates, start, rename)]
    for left, right, difference in lessons(repeat):
        assert max(len(left), len(right)) <= 6 < min(map(len, TEST))
        for learner in (model, hidden):
            learner.observe(relabel(left), relabel(right), difference)
        assert all(hidden.price(relabel(w)) == HALF for w in TEST)
        right_price = hidden.price(relabel(right))
        assert hidden.price(relabel(left)) == (1 - right_price if difference else right_price)
        candidates = [rule for rule in candidates if
                      evaluate(rule, mask(left) ^ mask(right)) == difference]
        results.append(check(model, candidates, start, rename))
    # Anchoring after all eight examples gives exactly the same prices.
    hidden.anchor(start)
    assert all(hidden.price(relabel(w)) == model.price(relabel(w)) for w in TEST)
    return results


def main():
    assert list(map(mask, TEST)) == list(VECTORS)
    try:
        Learner().observe((), (), 1)
    except ValueError:
        pass
    else:
        raise AssertionError("Accepted a contradiction")
    names = tuple(range(DIM))
    for repeat in (False, True):
        rows = experiment(repeat, 0, names)
        for start, rename in ((1, names), (0, names[::-1]), (1, names[::-1])):
            assert experiment(repeat, start, rename) == rows
        print("Repeated direction" if repeat else "Independent directions")
        print("reports  rank  rules    Brier    shuffled")
        for day, (rank, count, score, control) in enumerate(rows):
            print(f"{day:>7} {rank:>5} {count:>6} {str(score):>8} {str(control):>11}")
    print("Hidden orientation or an untouched lookup table gives Brier 1/4 throughout.")


if __name__ == "__main__":
    main()
