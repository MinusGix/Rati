"""Two ways to constrain private coins in a public conversation.

Run python3 -B examples/parity_public_masks.py. These finite enumerations
check the formulas and all minimizing partitions at sample laws. Lean
proves the price over arbitrary laws and arbitrary finite turn counts.
Add --lp to compare the optimal transcript channels using SciPy.
"""

from argparse import ArgumentParser
from functools import cache
from itertools import product
from math import fsum, log

from parity_conversations import cuts
from parity_dialogue import binary, bisect, cells, check, dual, entropy, full, inspect, side
from parity_erasure import partitions
from parity_symmetric import pin

COPIES = 0.09908883689735952
ONE = 0.108884312081055
SPLIT = 0.12172185474789257
BIT = 0.13502174599230493
HEAVY = 0.14460459619715142
EPS = 2e-13
HIGHS = dict(method="highs", options={"primal_feasibility_tolerance": 1e-10,
                                     "dual_feasibility_tolerance": 1e-10})


def canonical(labels):
    names = {}
    return tuple(names.setdefault(s, len(names)) for s in labels)


def check_errors(p, q, r, message, expected):
    """All deterministic binary guesses. Retain each undominated pair."""
    rows = [(message(i, j), i//2, j//2, w) for i, j, w in cells(p, q, r)]
    labels = set(s for s, _, _, _ in rows)
    pairs = []
    for votes in product((0, 1), repeat=len(labels)):
        d = dict(zip(labels, votes, strict=True))
        pairs.append((fsum(w for s, a, _, w in rows if d[s] != a),
                      fsum(w for s, _, b, w in rows if d[s] != b)))
    for actual, goals in [(pairs, expected), (expected, pairs)]:
        for x, y in actual:
            if not any(u <= x+EPS and v <= y+EPS for u, v in goals):
                raise ArithmeticError((p, x, y, expected))


def rectangles():
    """All rectangular partitions of the four-by-two unmasked-reply table."""
    for f in partitions(8):
        if all(f[i] != f[j] or f[i//2*2+j%2] == f[i] for i in range(8) for j in range(8)):
            yield f


def one_mask(p, tables):
    q = min(full(p)[0], 2*dual(p))
    t = side(p, q)
    expected = set()
    for mark in (1, 3):  # either orientation of the rare face
        for miss, hit in ((True, False), (False, False), (False, True)):
            if (miss and p > ONE) or (not miss and p < ONE):
                continue

            def send(i, j):
                return i == mark, (hit if i == mark else miss) and j//2

            expected.add(canonical(send(i, j) for i, j, _ in cells(p, q, 0)))
            costs, _ = inspect(p, q, 0, send)
            check(costs[0], t if miss else q/2*binary(p) if hit else 0)
            check(costs[1], t)
            check(costs[2], 0 if miss else t)
            delta = p*q/2
            x, y = (1-q)/2, (1-(1-2*p)*q)/2
            pairs = [(p-delta, delta)] if miss else [(x, y)]
            if hit:
                pairs.append((x+delta, y-delta))
            check_errors(p, q, 0, send, pairs)

    prices = {f: max(inspect(p, q, 0, lambda i, j: f[2*i+j//2])[0]) for f in tables}
    check(min(prices.values()), t)
    actual = {f for f, c in prices.items() if c <= t+EPS}
    if actual != expected:
        raise ArithmeticError((p, actual ^ expected))
    return q, t, len(actual)


def conversations(p, q, cap):
    """All optimal partitions on the 4 by 4 table, allowing any number
    of messages. Binary splits suffice. Each leaf has nonnegative costs,
    so any subtree already over budget can be discarded. Keep every
    partition including dominated ties, merging equivalent split orders.
    """
    table = {(i, j): w for i, j, w in cells(p, q, q)}
    prob = [(1-q)/2, q/2]*2

    @cache
    def solve(r, c):
        rows = [i for i in range(4) if r & (1 << i)]
        cols = [j for j in range(4) if c & (1 << j)]
        xs = [fsum(table[i, j] for j in cols) for i in rows]
        ys = [fsum(table[i, j] for i in rows) for j in cols]
        a = fsum(w*log(prob[i]/w) for i, w in zip(rows, xs, strict=True))
        b = fsum(w*log(prob[j]/w) for j, w in zip(cols, ys, strict=True))
        h = entropy(table[i, j] for i in rows for j in cols)
        k = entropy(xs) + entropy(ys) - entropy([fsum(xs)]) - h
        out = {}
        if max(a, b, k) <= cap+EPS:
            out[frozenset([(r, c)])] = a, b, k

        def combine(left, right):
            for x, (a, b, k) in left.items():
                for y, (l, m, n) in right.items():
                    if max(a+l, b+m, k+n) <= cap+EPS:
                        out[x | y] = a+l, b+m, k+n

        for l, h in cuts(r):
            combine(solve(l, c), solve(h, c))
        for l, h in cuts(c):
            combine(solve(r, l), solve(r, h))
        return out

    answer = solve(15, 15)
    check(min(map(max, answer.values())), cap)
    solve.cache_clear()
    return {canonical(next((r, c) for r, c in partition if r & (1 << i) and c & (1 << j))
                      for i in range(4) for j in range(4)) for partition in answer}


def predicted(p, q):
    """Representative replies on a hit. Target bit 1 and let X go first.
    Each entry gives a partition of Y and the disagreement masses on
    which a single prediction can choose which target to favor.
    """
    e = (1-(1-p)*q*(2-q))/2
    delta = p*q/2
    if p <= COPIES:
        yield "full", (lambda i, j: (i == 3, i != 3 and j//2)), [(p-delta, delta)]
    if p < COPIES:
        return
    rare, heavy = delta*q, delta*(1-q)
    for mode, last, hit, conflicts in [
        ("stop", 0.5, (0, 0, 0, 0), ()),
        ("both", 0.5, (0, 0, 0, 1), ()),
        ("rare", 0.5, (0, 1, 0, 0), (rare,)),
        ("heavy", HEAVY, (1, 0, 0, 0), (heavy,)),
        ("bit", BIT, (1, 1, 0, 0), (delta,)),
        ("split", SPLIT, (1, 2, 0, 0), (rare, heavy)),
    ]:
        if p <= last:
            choices = [0.0]
            for mass in conflicts:
                choices += [x+mass for x in choices]
            yield mode, (lambda i, j, h=hit: (i == 3, h[j] if i == 3 else j == 3)), [
                (e+x, e-x) for x in choices
            ]


def signal(partition, q):
    """Conditional transcript probabilities, in bit order 00, 01, 10, 11."""
    import numpy as np

    out = np.zeros((4, 1+max(partition)))
    for i, j in product(range(4), repeat=2):
        out[2*(i//2) + j//2, partition[4*i+j]] += (1-q, q)[i%2]*(1-q, q)[j%2]
    return out


def simulate(k, target, prior=None, c=1):
    """Minimize the worst average TV over priors (1-c)*prior + c*arbitrary.

    One stochastic row per source output. Use positive parts of the
    residuals, whose sum is TV because both rows have mass one.
    """
    import numpy as np
    from scipy.optimize import linprog

    n, r = k.shape
    s = target.shape[1]
    rows = np.kron(np.eye(r), np.ones((1, s)))
    eq = np.pad(rows, ((0, 0), (0, n*s)))
    le = np.hstack((-np.kron(k, np.eye(s)), -np.eye(n*s)))
    rhs = -target.ravel()
    if c:
        eq = np.pad(eq, ((0, 0), (0, 1)))
        cap = np.hstack((np.zeros((n, r*s)), np.kron(np.eye(n), np.ones((1, s))),
                         -np.ones((n, 1))))
        le = np.vstack((np.pad(le, ((0, 0), (0, 1))), cap))
        rhs = np.r_[rhs, np.zeros(n)]
        fixed = np.zeros(n) if c == 1 else (1-c)*np.asarray(prior)
        cost = np.r_[np.zeros(r*s), np.repeat(fixed, s), c]
    else:
        cost = np.r_[np.zeros(r*s), np.repeat(prior, s)]
    sol = linprog(cost, le, rhs, eq, np.ones(r), **HIGHS)
    if not sol.success:
        raise ArithmeticError(sol.message)
    return sol.fun


def decision_gap(k, target, prior, c):
    """Optimize the reward table directly. Use target labels as actions.
    Payoffs include the prior mass. One epigraph bound per source output
    enforces the best possible action after observing that output.
    """
    import numpy as np
    from scipy.optimize import linprog

    n, r = k.shape
    s = target.shape[1]
    le = np.hstack((np.kron(k.T, np.eye(s)), -np.repeat(np.eye(r), s, axis=0)))
    cost = np.r_[-target.ravel(), np.ones(r)]
    if c:
        # Each row of the table is bounded by that state's prior weight.
        row_weights = np.repeat(np.eye(n), s, axis=0)
        le = np.vstack((np.pad(le, ((0, 0), (0, n))),
                        np.hstack((np.eye(n*s), np.zeros((n*s, r)), -row_weights))))
        cost = np.r_[cost, np.zeros(n)]
        eq = np.r_[np.zeros(n*s+r), np.ones(n)]
        rhs = np.r_[np.zeros(r*s), (1-c)*np.repeat(prior, s)]
        sol = linprog(cost, le, rhs, [eq], [c], **HIGHS)
    else:
        bounds = [(0, x) for x in prior for _ in range(s)] + [(0, None)]*r
        sol = linprog(cost, le, np.zeros(len(le)), bounds=bounds, **HIGHS)
    if not sol.success:
        raise ArithmeticError(sol.message)
    return -sol.fun


def dominates(left, right):
    m, x, i = left
    k, y, j = right
    if x != y:
        return False
    if i != j:
        return m in ("both", "bit", "split") and k in ("stop", "both")
    if k == "full":
        return m == "full"
    return k == "stop" or m == k or m in ("bit", "split") or (m == "heavy" and k == "rare")


def check_schedule(p, q):
    """Enumerate all counts through 80 rounds for each prior range."""
    if p <= BIT:
        return
    for c in (0, 0.12, 0.29, 0.30, 0.8, 1):
        t, d = (1+c)/2, (1-c)*p/2+c
        # Use the same product on the shared cap so an exact tie stays a tie.
        cap = t*q*q*(1-q)/(2-q)
        b = min(cap, d*q*q)
        if p <= HEAVY:
            a = q**3*min(t/(1+q), d)
            b *= (1-q)/q
        else:
            a = min(cap, d*q*q*(1-q))
        w = a/(a+b)
        first = None
        for n in range(1, 81):
            scores = [max((n-k)*a, k*b)/n for k in range(n+1)]
            value = min(scores)
            if first is None and value < a*(1-1e-10):
                first = n
            k = int((n+1)*w)
            if scores[k] > value*(1+1e-10) or value > (1+1/n)*w*b*(1+1e-10):
                raise ArithmeticError((p, c, n, value, k, scores[k]))
        if first != int(b/a)+1 or first > (2 if p > HEAVY else 22 if c == 1 else 41):
            raise ArithmeticError((p, c, first, b/a))
        samples = {(0.14, 0): 38, (0.14, 1): 20, (HEAVY, 0): 41, (HEAVY, 1): 22}
        if samples.get((p, c), first) != first:
            raise ArithmeticError((p, c, first))


def check_draw(p, prior, c, source, loss, tol):
    """Reveal the choice of protocol to the observer. Check the joint
    channel against every allowed rule by two independent optimizations.
    """
    import numpy as np

    mark = "heavy" if p <= HEAVY else "rare"
    a, b = loss[mark], loss["both"]
    if min(a, b) == 0:
        return 0
    share = a/(a+b)
    for w in (share, 0.5, 0.75):
        k = np.hstack(((1-w)*source[mark], w*source["both"]))
        worst = 0
        for mode, g in source.items():
            d = simulate(k, g, prior, c)
            gap = decision_gap(k, g, prior, c)
            if abs(d-gap) > tol:
                raise ArithmeticError((p, prior, c, w, mode, d, gap))
            worst = max(worst, d)
        expected = max((1-w)*a, w*b)
        if abs(worst-expected) > tol:
            raise ArithmeticError((p, prior, c, w, worst, expected))
    return 3


def check_openings(p, q, plans, gaps, tol):
    """Check the global worst rival. At the crossing itself we
    restrict both sides to the repeat-on-miss menu.
    """
    if p < COPIES:
        return
    menu = {a: f for a, f in plans.items() if a[0] != "full"}
    t = 1-q
    mode = "bit" if p <= BIT else "heavy" if p <= HEAVY else "rare"
    v = {"bit": 1, "heavy": t, "rare": q}[mode]
    expected = max(t*t*(1-t*t)/(1+t*t), (t*t*(1-t*t)+t*q*v)/(1+t+t*t))
    for (m, flip, swap), f in menu.items():
        rival = menu[mode, 2-flip, swap]
        worst = max(gaps[f, g] for g in menu.values())
        if max(abs(worst-expected), abs(gaps[f, rival]-expected)) > tol:
            raise ArithmeticError((p, m, flip, swap, expected, worst, gaps[f, rival]))


def check_late(p, q, plans, channels, prior, tol):
    """Compare all openings by both simulation and bounded decisions.
    The opponent's two simultaneous marks realize the worst case.
    """
    if p <= HEAVY:
        return 0
    t = 1-q
    s = 1-t*t
    rise, fall = (1-p)*s/2, p*t/2
    onset, crest = rise/(rise+t*t), (rise+fall)/(rise+fall+t*t)
    low, middle, high = s/(1+t*t), q/t, 2*t*q
    cases = (0, 0.12, onset, (onset+crest)/2, crest, 0.25, 0.6, 1)
    for c in cases:
        a, b = (1-c)*(1-p)/2, (1-c)*p/2
        tilt = a-t*t*(a+c)

        def line(x):
            return a*s+b*q-tilt*x

        outer = min(line(middle), line(high)+b*(t*high-q))
        plain = min(outer, line(low)+b*(q-t*low))
        rare = min(outer, line(low))
        triangle = (middle-low)*min((1-c)*fall, max(0, (c-onset)*(rise+t*t)))
        if abs(plain-rare-triangle) > tol:
            raise ArithmeticError((p, c, plain, rare, triangle))
        gaps = {}
        for f, g in product(channels, repeat=2):
            d = simulate(channels[f], channels[g], prior, c)
            gap = decision_gap(channels[f], channels[g], prior, c)
            if abs(d-gap) > tol:
                raise ArithmeticError((p, c, f, g, d, gap))
            gaps[f, g] = d
        for (mode, flip, swap), f in plans.items():
            rival = plans["both", 2-flip, swap]
            worst = max(gaps[f, g] for g in channels)
            expected = rare if mode == "rare" else plain
            if max(abs(worst-expected), abs(gaps[f, rival]-expected)) > tol:
                raise ArithmeticError((p, c, mode, flip, swap, expected, worst, gaps[f, rival]))
    return len(cases) * len(channels)**2


def compare(p, q, plans):
    """Check the entire Blackwell order, including reversed speakers.
    Then compare every hit rule with every alternative at fixed opening.
    """
    channels = {f: signal(f, q) for f in set(plans.values())}
    gaps = {(f, g): simulate(k, t) for f, k in channels.items() for g, t in channels.items()}
    tol = 2e-10
    check_openings(p, q, plans, gaps, tol)
    for a, b in product(plans, repeat=2):
        if (gaps[plans[a], plans[b]] <= tol) != dominates(a, b):
            raise ArithmeticError((p, a, b, gaps[plans[a], plans[b]]))
    equiv = {f: frozenset(g for g in channels if max(gaps[f, g], gaps[g, f]) <= tol)
             for f in channels}
    best = {equiv[f] for f in channels if all(gaps[g, f] > tol or g in equiv[f] for g in channels)}
    counts = len(set(equiv.values())), len(best)
    expected = ((4, 4) if p < COPIES else (22, 8) if p == COPIES else (18, 4) if p <= BIT
                else (14, 6) if p <= HEAVY else (10, 6))
    if counts != expected:
        raise ArithmeticError((p, counts, expected))

    replies = {m: f for (m, x, j), f in plans.items() if m != "full" and not x and not j}
    silence = {"stop": (1, 1), "both": (1-q, 1), "rare": (1, 1-q), "heavy": (1, q),
               "bit": (0, 0), "split": (0, 0)}
    base = ((1-p)/2, p/2, p/2, (1-p)/2)
    varied = check_late(p, q, plans, channels, base, tol)
    crit = (1-(2-q)*p)/((2-q)*(2-p)-1)
    cases = [(base, c) for c in (0, 0.12, 0.29, crit, 0.30, 0.8, 1)]
    cases += [(w, 0) for w in ((0.1, 0.1, 0.79, 0.01), (0.1, 0.1, 0.4, 0.4), (0.2, 0, 0, 0.8))]
    source = {m: channels[f] for m, f in replies.items()}
    draws = 0
    for prior, c in cases:
        loss = {}
        total = (1-c)*(prior[2]+prior[3])+c
        for m, k in product(replies, repeat=2):
            f, g = replies[m], replies[k]
            d = gaps[f, g] if c == 1 else simulate(channels[f], channels[g], prior, c)
            x, y = silence[m]
            u, v = silence[k]
            scale = 0 if x*y == 0 else min(total/(x+y), ((1-c)*prior[3]+c)/y,
                                           ((1-c)*prior[2]+c)/x)
            expected = q*scale*max(0, x*y-min(y*u, x*v))
            gap = decision_gap(channels[f], channels[g], prior, c)
            if max(abs(d-expected), abs(gap-expected)) > tol:
                raise ArithmeticError((p, m, k, prior, c, d, gap, expected))
            loss[m] = max(loss.get(m, 0), d)
        if not replies:
            continue
        # Near p = 0.45 the last two losses differ by less than 1e-9.
        best_loss = min(loss.values())
        winners = {m for m in replies if loss[m] <= best_loss*(1+1e-8)+5e-13}
        if min(prior[2:]) == 0:
            want = set(replies)
        elif p <= BIT:
            want = {"bit", "split"} & set(replies)
        elif p <= HEAVY:
            want = {"heavy"}
        elif c >= crit or prior[2] == prior[3]:
            want = {"both", "rare"}
        else:
            want = {"rare"} if prior[2] < prior[3] else {"both"}
        if winners != want:
            raise ArithmeticError((p, prior, c, winners, want))
        if p > BIT and min(prior[2:]) > 0:
            draws += check_draw(p, prior, c, source, loss, tol)
    print(f"  LP verified {len(gaps)} ordered pairs, {counts[0]} classes, "
          f"{counts[1]} maximal, {draws} public draws, {varied} late prior checks.")


def copies(p, lp=False):
    q = min(full(p)[0], pin(p))
    t = side(p, q)
    check_schedule(p, q)
    actual = conversations(p, q, t)
    plans = {}
    for mode, send, pairs in predicted(p, q):
        check_errors(p, q, q, send, pairs)
        for flip, swap in product((0, 2), (False, True)):
            plans[mode, flip, swap] = canonical(
                send((j if swap else i) ^ flip, (i if swap else j) ^ flip)
                for i in range(4) for j in range(4))
    expected = set(plans.values())
    if lp:
        compare(p, q, plans)
    if expected != actual:
        raise ArithmeticError((p, expected - actual, actual - expected))
    return q, t, len(actual)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lp", action="store_true", help="check channel simulations with SciPy")
    args = parser.parse_args()
    check(bisect(0.2, lambda p: full(p)[0] < 2*dual(p)), ONE)
    check(bisect(0.2, lambda p: full(p)[0] < pin(p)), COPIES)
    check(bisect(0.2, lambda p: binary((1-p)*pin(p)) >= binary(p)+p*binary(pin(p))), SPLIT)
    check(bisect(0.2, lambda p: (1-p)*pin(p) >= p), BIT)
    check(bisect(0.2, lambda p: pin(p) >= p), HEAVY)
    tables = list(rectangles())
    if len(tables) != 408:
        raise ArithmeticError("Incomplete rectangular partition search")
    print(f"Checking {len(tables)} rectangular partitions in the one-mask case.")
    for name, test in (("one mask", lambda p: one_mask(p, tables)), ("copies", lambda p: copies(p, args.lp))):
        print(name, "noise          first mark     price          optimal partitions")
        for p in (0.06, COPIES, 0.10, ONE, SPLIT, 0.125, BIT, 0.14,
                  HEAVY, 0.15, 0.20, 0.35, 0.45):
            q, t, count = test(p)
            print(f"{p:.12f}  {q:.12f}  {t:.12f}  {count:3}")


if __name__ == "__main__":
    main()
