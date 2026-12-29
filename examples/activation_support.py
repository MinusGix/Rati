"""Diagnose the value of decisions never exercised on development files.

Hold the deployed decision on every previously visible signal fixed. Enumerate
completions on the missing signals using fixed command bills before decision
work. The experiment never chooses a deployment policy from these alternatives.
See Rati.Bridge.ActivationSupport for the equality criterion.
"""
from itertools import combinations

if __package__:
    from . import activation_prices as prices
else:
    import activation_prices as prices

ap, b = prices.ap, prices.b


def mask(signals):
    return sum(1 << s for s in signals)


def complete(train, validation, base):
    """Which differences in the tables could any development request reveal?"""
    observed = set().union(*train["seen"], *validation["seen"])
    width = len(train["gross"])
    b.require(len(validation["gross"]) == width and set(base) <= observed,
              "Expected a conservative trigger on a fixed vocabulary")
    optional = sorted(set(range(width)) - observed)
    scores = prices.vector(train)
    best = max(scores)
    winners = {i for i, v in enumerate(scores) if v == best}
    completions = [list(extra) for n in range(len(optional)+1)
                   for extra in combinations(optional, n)]
    actions = [sorted([*base, *c]) for c in completions]
    b.require(all(mask(t) in winners and ap.value(validation, t) == ap.value(validation, base)
                  for t in actions), "An unseen decision affected development")
    return dict(width=width, considered=len(scores), best=best, optima=len(winners),
                base=base, optional=optional, choices=completions,
                other_optima=len(winners)-len(actions),
                next_gap=best-max((v for v in scores if v < best), default=best))


def extensions(target, fitted):
    """Reconcile every extra purchase with one-time setup on previously unpaid files."""
    table = target["table"]
    cost, seen = table["cost"], table["seen"]
    base, optional = fitted["base"], fitted["optional"]
    b.require(len(table["gross"]) == fitted["width"], "Vocabulary mismatch")
    residual = [fee if set(base).isdisjoint(labels) else 0
                for fee, labels in zip(cost, seen, strict=True)]
    reduced = dict(table, cost=residual)
    standalone = {str(s): ap.value(reduced, [s]) for s in optional}
    common = {f"{s}/{t}": sum(fee for fee, labels in zip(residual, seen)
                               if s in labels and t in labels)
              for s, t in combinations(optional, 2)}
    scores = prices.vector(table)
    current = scores[mask(base)]
    allowed = mask(optional)
    observed = max(v for i, v in enumerate(scores) if not (i & allowed))
    best = max(scores)
    b.require(best == target["oracle"]["reward"] and best >= observed >= current,
              "Support restriction improved the optimum")
    values = []
    for c in fitted["choices"]:
        gain = scores[mask(base)+mask(c)]
        b.require(gain-current == ap.value(reduced, c), "Incorrect residual charge")
        values.append(dict(extra=c, net=gain, incremental=gain-current))
    constant = all(item["incremental"] == 0 for item in values)
    b.require(constant == (not any(standalone.values()) and not any(common.values())),
              "Singleton and pair criterion disagrees with enumeration")
    appearances = {name: [[line, s] for line, s in zip(d["lines"], d["signals"], strict=True)
                          if s in optional] for name, d in target["details"].items()}
    return dict(current=current, within_support=observed-current, beyond_support=best-observed,
                optimum=best, choices=values, constant=constant, singleton=standalone, pair=common,
                exposed={k: a for k, a in appearances.items() if a})
