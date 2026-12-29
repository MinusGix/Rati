"""A1. Exact evidence purchases in the eight-symbol language (Python 3.10+).

python3 examples/acquisition.py
python3 examples/acquisition.py --trace /tmp/bundle.json
python3 examples/acquisition.py --verify /tmp/bundle.json
python3 examples/acquisition.py --trace /tmp/focus.json --case skew --budget 8

One tick buys one report. The report is verified and released at the next
tick, before any further decision. Only the final target Brier loss and
purchase costs count. This tests the acquisition clock, with no traders or
market repair. Inference and checking are free in this model.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
import json
from pathlib import Path

if __package__:
    from .concept_training import DIM, HALF, RULE, TEST, VECTORS, Learner, evaluate
else:
    from concept_training import DIM, HALF, RULE, TEST, VECTORS, Learner, evaluate

# An extra coordinate encodes the anchor, both in queries and in latent worlds.
ANCHOR = 1 << DIM
WORLDS = range(2 * ANCHOR)
FEE = Q(1, 64)
MENU = (ANCHOR,) + tuple(1 << i for i in range(DIM))
UNIFORM = (1,) * ANCHOR
POLICIES = ("abstain", "greedy", "bundle", "plan")


@dataclass(frozen=True)
class Setup:
    menu: tuple[int, ...] = MENU
    weights: tuple[int, ...] = UNIFORM
    early: bool = False


CASES = {
    "uniform": Setup(),
    "repeat": Setup((ANCHOR,) + (1,) * DIM),
    # Half uniform, half point mass on the one-letter target [0].
    "skew": Setup(weights=tuple(1 + ANCHOR * (x == 1) for x in VECTORS)),
    "early": Setup(early=True),
}


@cache
def span(menu, bought):
    """Reachable joint queries. 'bought' indexes offers, including duplicates."""
    if not bought:
        return frozenset({0})
    j = bought.bit_length() - 1
    old = span(menu, bought ^ (1 << j))
    return old.union(m ^ menu[j] for m in old)


class Planner:
    """Bellman recursion with the option to stop at every prefix.

    For every consistent transcript the latent worlds form an affine space.
    A query in the span is certain and one outside it is fair. Thus values
    after either answer coincide, including for adaptive stopping. The buyer
    can use this smaller public state. It never receives the private world.
    """

    def __init__(self, setup, visible_target=None):
        if setup.early != (visible_target is not None):
            raise ValueError("Unexpected target visibility")
        self.setup = setup
        self.visible_target = visible_target
        self.total = sum(setup.weights) if visible_target is None else 1
        self.cache = {}

    def stop(self, bought):
        # Integer units of 1/(64 * total). A fair bit costs 16 units per vote.
        known = span(self.setup.menu, bought)
        if self.visible_target is not None:
            return 0 if (ANCHOR | self.visible_target) in known else 16
        covered = sum(self.setup.weights[q ^ ANCHOR] for q in known if q & ANCHOR)
        return 16 * (self.total - covered)

    def solve(self, bought, remaining):
        key = bought, remaining
        if key not in self.cache:
            best, action = self.stop(bought), None
            if remaining:
                for j in range(len(self.setup.menu)):
                    if bought & (1 << j):
                        continue
                    future, _ = self.solve(bought | (1 << j), remaining - 1)
                    if self.total + future < best:  # Stop on ties, then prefer earlier offers.
                        best, action = self.total + future, j
            self.cache[key] = best, action
        return self.cache[key]

    def choose(self, policy, bought, remaining):
        if not remaining or policy == "abstain":
            return None
        if policy == "bundle":
            return next((j for j in range(len(self.setup.menu)) if not bought & (1 << j)), None)
        if policy not in ("plan", "greedy"):
            raise ValueError("Unknown policy")
        return self.solve(bought, 1 if policy == "greedy" else remaining)[1]


@cache
def positive(query):
    """Independent oracle. Bit w indicates that world w says yes to this query."""
    columns = [i for i in range(DIM + 1) if query & (1 << i)]
    return sum(1 << w for w in WORLDS if sum((w >> i) & 1 for i in columns) % 2)


def price(model, query):
    if query & ANCHOR:
        return model.price(TEST[query ^ ANCHOR])
    rest, value = model.reduce(query)
    return HALF if rest else Q(value)


def play(buyer, policy, budget, world, target):
    """Emit public decisions and subsequent releases. Private inputs stay here."""
    if (policy not in POLICIES or world not in WORLDS or target not in VECTORS
            or not 0 <= budget <= len(buyer.setup.menu)):
        raise ValueError("Inputs outside the experiment")
    if buyer.setup.early and buyer.visible_target != target:
        raise ValueError("Target changed after announcement")
    model, bought, events = Learner(), 0, []
    possible = (1 << len(WORLDS)) - 1
    for tick in range(budget + 1):
        remaining = budget - tick
        j = buyer.choose(policy, bought, remaining)
        final = j is None
        if not final and (not remaining or j not in range(len(buyer.setup.menu))
                          or bought & (1 << j)):
            raise ValueError("Unavailable purchase")
        choice = dict(tick=tick, remaining=remaining, worlds=possible.bit_count(),
                      offer=j, fee=str(0 if final else FEE), earliest=tick + 1)
        announced = target if final and not buyer.setup.early else None
        query = (ANCHOR | target) if final else buyer.setup.menu[j]
        raw = price(model, query)
        votes = possible & positive(query)
        if raw != Q(votes.bit_count(), possible.bit_count()):
            raise ValueError("Learner disagrees with enumeration before release")
        quote = dict(query=query, yes_worlds=votes.bit_count(), raw=str(raw), published=str(raw))

        # The verifier checks the teacher by a separate dot-product calculation.
        # Settle the saved quote before passing the report to the learner.
        bit = evaluate(world, query)
        if ((possible >> world) & 1) != 1 or ((positive(query) >> world) & 1) != bit:
            raise ValueError("Incorrect teacher report")
        release = dict(tick=tick + 1, bit=bit, brier=str((raw - bit) ** 2))
        events.append(dict(choice=choice, announced=announced, quote=quote, release=release))
        if final:
            return events
        possible = votes if bit else possible ^ votes
        bought |= 1 << j
        if query == ANCHOR:
            model.anchor(bit)
        else:
            # Distinct words even when all comparisons have the same direction.
            prefix = (j - 1,)
            model.observe(prefix, prefix + tuple(i for i in range(DIM) if query >> i & 1), bit)
    raise RuntimeError("Missed terminal forecast")


def trace(case="uniform", policy="plan", budget=9, world=ANCHOR | RULE, target=173):
    setup = CASES[case]
    buyer = Planner(setup, target if setup.early else None)
    header = dict(version=1, case=case, policy=policy, budget=budget, menu=list(setup.menu),
                  target_at_start=buyer.visible_target, probability_of_choice=1,
                  seed=None, verifier="enumerate binary linear worlds", critics=[],
                  inference_cost=0, checking_cost=0)
    events = play(buyer, policy, budget, world, target)
    fees = sum(Q(event["choice"]["fee"]) for event in events)
    loss = Q(events[-1]["release"]["brier"])
    score = dict(fees=str(fees), target_brier=str(loss), gain=str(Q(1, 4) - fees - loss))
    return dict(setup=header, events=events, settlement=dict(world=world, target=target), score=score)


def verify(log):
    """Replay against the fixed protocol. Settlement is evaluator data only."""
    h = log["setup"]
    expected = trace(h["case"], h["policy"], h["budget"], **log["settlement"])
    if log != expected:
        raise ValueError("Replay differs from the saved transcript")


def check_prefix(a, b):
    """Stop at the first different public input, including target disclosure."""
    if a["setup"] != b["setup"]:
        raise ValueError("Different initial information")
    for x, y in zip(a["events"], b["events"], strict=True):
        if x["choice"] != y["choice"]:
            raise ValueError("Purchase depended on future information")
        if x["announced"] != y["announced"]:
            return
        if x["quote"] != y["quote"]:
            raise ValueError("Quote depended on an unreleased answer")
        if x["release"] != y["release"]:
            return
    raise ValueError("No conflicting futures")


@dataclass(frozen=True)
class Score:
    purchases: Q
    loss: Q

    @property
    def gain(self):
        return Q(1, 4) - self.loss - FEE * self.purchases


def scores(setup, budget, world=ANCHOR | RULE):
    """Exact averages. The chosen path is label-independent. At every target
    the checked forecast is either correct or 1/2, so every compatible world
    incurs the same loss. No sampling of targets or latent worlds is needed.
    """
    blind = None if setup.early else Planner(setup)
    paid = dict.fromkeys(POLICIES, 0)
    losses = dict.fromkeys(POLICIES, Q(0))
    for x, weight in enumerate(setup.weights):
        if weight == 0:
            continue
        buyer = blind or Planner(setup, x)
        for policy in POLICIES:
            events = play(buyer, policy, budget, world, x)
            paid[policy] += weight * (len(events) - 1)
            losses[policy] += weight * Q(events[-1]["release"]["brier"])
    total = sum(setup.weights)
    return {p: Score(Q(paid[p], total), losses[p] / total) for p in POLICIES}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--trace", type=Path, help="Save a deterministic replay")
    mode.add_argument("--verify", type=Path, help="Verify and replay a saved example")
    parser.add_argument("--case", choices=CASES, help="Demand and offer set for --trace")
    parser.add_argument("--policy", choices=POLICIES, help="Buyer for --trace")
    parser.add_argument("--budget", type=int, choices=range(10), help="Purchase cap for --trace")
    args = parser.parse_args()
    options = {name: getattr(args, name) for name in ("case", "policy", "budget")
               if getattr(args, name) is not None}
    if options and not args.trace:
        parser.error("--case, --policy and --budget modify --trace")
    if args.trace:
        args.trace.write_text(json.dumps(trace(**options), indent=2) + "\n", encoding="utf-8")
        return
    if args.verify:
        verify(json.loads(args.verify.read_text(encoding="utf-8")))
        print("Replay verified")
        return
    print("case     cap  policy    mean buys    Brier     net gain")
    for case, setup in CASES.items():
        for budget in (8, 9):
            for policy, result in scores(setup, budget).items():
                print(f"{case:8} {budget:3}  {policy:8} {str(result.purchases):>9}"
                      f" {str(result.loss):>9} {str(result.gain):>12}")


if __name__ == "__main__":
    main()
