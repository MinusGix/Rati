"""Sensitivity to an unknown horizon for a fixed sequence of matched proofs.

Signed work savings before setup are indexed by prefix length 1,...,n.
All costs are integer raw heartbeats, all lottery calculations exact.
The helper is the only retained state, so waiting changes the purchase
charge and the number of applications, never the later attempt bills.
"""
from fractions import Fraction
from itertools import combinations


def threshold(gross, setup, upper):
    """Certify the first possible win (upper) or last possible loss (lower).

    A line through two horizons bounds every gain. A lottery on exactly
    those two points realizes equality at the break-even mean. Mix that
    lottery with horizon 1 or n to get strict witnesses on either side.
    This does not require the gains to increase with the horizon.
    """
    if not gross or not gross[0] < setup < gross[-1]:
        raise ValueError("Requires a loss at horizon one and a gain at the last")
    points = list(enumerate(gross, 1))
    for (i, a), (j, b) in combinations(points, 2):
        if not a <= setup <= b or a == b:
            continue
        # Clear the positive denominator j-i when checking the whole panel.
        gaps = [(a - v) * (j - i) + (k - i) * (b - a) for k, v in points]
        if (min(gaps) >= 0 if upper else max(gaps) <= 0):
            right = Fraction(setup - a, b - a)
            return dict(left=i, right=j, mass_right=str(right),
                        mean=str(i + (j - i) * right))
    raise ValueError("No supporting line at the price")


def schedule(gross, setup, horizons):
    """Uniform on the given multiset. A purchase at k needs a (k+1)st goal."""
    if not horizons or not all(1 <= h <= len(gross) for h in horizons):
        raise ValueError("Unknown horizon")
    prefix = [0, *gross]
    waits = [Fraction(sum(prefix[h] - prefix[k] - setup for h in horizons if h > k),
                      len(horizons)) for k in range(len(prefix))]
    # Prefer the latest wait on a tie. The final entry always passes.
    best = max(range(len(waits)), key=lambda k: (waits[k], k))
    return dict(mean=str(Fraction(sum(horizons), len(horizons))),
                gains=list(map(str, waits)), best_wait=best)


def join_analysis(panel):
    costs = panel["comparisons"]["4"]["prefix"]
    if len(costs) != 20 or any(v["lost"] or v["added"] for v in costs):
        raise ValueError("Need the twenty matched proof identities")
    gross = [v["gross"] for v in costs]
    horizons = dict(certain=[13], fair=[6, 20], full=[20], uniform=list(range(1, 21)))

    def report(fee):
        return dict(setup=fee, first_possible=threshold(gross, fee, True),
                    last_possible_loss=threshold(gross, fee, False),
                    schedules={k: schedule(gross, fee, hs) for k, hs in horizons.items()})

    setup = panel["setup"]["hb"]
    return dict(nominated=report(setup), searched=report(setup + panel["extra"]))
