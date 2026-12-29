"""Learn an expression record and quote arbitrary continuations from a table.

Python 3.10+, standard library only. The learner gets short-word output
queries and a bounded counterexample search. Only the teacher and evaluator
know the transition law. The finite-probe theorem in ContextLearning.lean
requires behavioral coverage. Here the evaluator verifies it separately.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product

ACTIONS = "01"


def words(n):
    return map("".join, product(ACTIONS, repeat=n))


def hidden(word):
    state = 0
    for symbol in word:
        state = (2 * state + int(symbol)) % 7
    return state


@cache
def teacher(word):
    state = hidden(word)
    return int(state == 0), int(state == 3)


def roll(initial, table, word):
    row = initial
    for a in word:
        row = table[row, a]
    return row[0]  # The empty probe reads the current output vector.


def learn(ask, counterexample):
    samples, probes = [""], [""]

    def row(prefix):
        return tuple(ask(prefix + probe) for probe in probes)

    while True:
        rows = {x: row(x) for x in samples}
        # Add a representative whenever the table lacks a successor row.
        missing = next((x + a for x in samples for a in ACTIONS
                        if row(x + a) not in rows.values()), None)
        if missing is not None:
            samples.append(missing)
            continue
        # Two indistinguishable records must stay equal after every action.
        split = next((a + z for x, y in combinations(samples, 2) if rows[x] == rows[y]
                      for a in ACTIONS for z in probes if ask(x + a + z) != ask(y + a + z)), None)
        if split is not None:
            assert split not in probes
            probes.append(split)
            continue
        table = {(rows[x], a): row(x + a) for x in samples for a in ACTIONS}
        failure = counterexample(lambda word: roll(rows[""], table, word))
        if failure is None:
            return samples, probes, rows, table
        # A stable sampled table can still miss a behavior.
        prefixes = [failure[:i] for i in range(len(failure) + 1)]
        assert any(x not in rows for x in prefixes)
        samples.extend(x for x in prefixes if x not in rows)


def main():
    asked, checked, failures = set(), set(), []

    def ask(x):
        asked.add(x)
        return teacher(x)

    def counterexample(predict):
        for n in range(7):
            for x in words(n):
                checked.add(x)
                if predict(x) != teacher(x):
                    failures.append(x)
                    return x
        return None

    samples, probes, rows, table = learn(ask, counterexample)
    # Only the evaluator tests coverage against the hidden implementation.
    assert {hidden(x) for x in samples} == set(range(7))
    assert len(set(rows.values())) == 7
    assert max(map(len, probes)) < len(probes) <= 7
    tested = set(words(13))
    assert tested.isdisjoint(asked | checked)
    prior_loss, posterior_loss = Q(0), Q(0)
    for x in tested:
        answers = roll(rows[""], table, x)
        truth = teacher(x)
        assert answers == truth
        # Equal prior on the two hypotheses. New evidence selects the first.
        prior = Q(sum(answers), 2)
        prior_loss += (prior - truth[0]) ** 2
        posterior_loss += (answers[0] - truth[0]) ** 2
    assert posterior_loss == 0
    print(f"Counterexamples {failures}, probes {probes}")
    print(f"{len(asked)} distinct table queries, {len(checked)} distinct validation words")
    print(f"{len(set(rows.values()))} learned states, {len(tested)} held-out words")
    print(f"Brier for hypothesis 0 before disclosure {prior_loss / len(tested)}, "
          f"after {posterior_loss / len(tested)}")


if __name__ == "__main__":
    main()
