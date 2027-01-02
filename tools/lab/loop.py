#!/usr/bin/env python3
"""The loop: guess which changes make no difference, and try to prove each guess wrong.

In each round a coin picks the setting, and the coin is ours, so its chances are known. A claim
`(w, c)` says that settings which differ by multiples of `w` cannot be told apart, once the outcome
has been moved by `c` for each step. So somebody sees the moved outcome and bets on which of these
settings the coin had picked. If the claim is true, nobody can win such a bet by a factor of
`2^bits` with a chance of more than `2^-bits` (`blind_test` in `Rati/Market/Experiment.lean`). The
bets come from a model of the world. A bad model never makes the verdict unfair, but it can make the
game endless. The world may drift and hide causes, but the claim has to be true of what one reads, in
each round given everything before. An instrument that adds its own errors can make it false.

A weaker claim is `(i, j)`: "these two quantities do not act together", so changing both does what
the two changes do by themselves. It ties four settings and not two, and it costs more rounds: one
can win at most the factor `4/3` in each (`one_equation` in `Rati/Market/Laws.lean`).
"""
import itertools, math
import numpy as np


class Model:
    """Believes that the outcome is smooth in the levels, plus straight lines, noise and a slow
    drift. A part of the last outcome may also come back. Several such beliefs are mixed by how well
    they predicted so far. Some of them learn from the errors of the others how large the noise is at
    each setting, and some believe the laws that look best so far: then the outcome is a straight
    line along all `harmless` directions."""

    def __init__(self, grid):
        self.grid = grid - grid.mean(0)
        self.kinds = [(l, s, d) for l in (1.5, 4.) for s in (.1, .25, .6, 1.5) for d in (0., .3)]
        self.plain = len(self.kinds)
        self.kinds += [(l, None, 0.) for l in (1.5, 4.)] + [(l, 'laws', d) for l in (1.5, 4.) for d in (0., .3)]
        self.weight = np.zeros(len(self.kinds)); self.weight[-4:] = -np.inf; self.rows, self.y = [], []
        self.dot = dot = self.grid @ self.grid.T; d2 = self.far(np.eye(grid.shape[1]))
        self.k = {l: 4 * dot + 25 + 2 * np.exp(-d2 / (2 * l * l)) for l in (1.5, 4.)}
        self.echo = np.zeros(len(self.kinds)); self.before = 0.      # how much comes back, and of what
        self.loud = .5 * dot + 9 + np.exp(-d2 / 18)          # the same for the logarithm of the noise
        self.fit()

    def far(self, p):
        x = self.grid @ p
        return np.maximum(((x[:, None] - x[None]) ** 2).sum(-1), 0)

    def believe(self, harmless):
        """From now on some beliefs hold that only the distance across these directions matters."""
        q = np.linalg.svd(np.array(harmless, float).T, full_matrices=False)
        q = q[0][:, q[1] > 1e-9]; d2 = self.far(np.eye(len(q)) - q @ q.T)
        for l in (1.5, 4.): self.k[l, 'laws'] = 4 * self.dot + 25 + 2 * np.exp(-d2 / (2 * l * l))
        new = np.isinf(self.weight); self.weight[new] = self.weight.max() - 2

    def solve(self, k, noise, d):
        """What a belief predicts for every setting, and how far off it was at each past round if
        one leaves this round out."""
        t = len(self.y); i = np.array(self.rows); when = np.arange(t); y = np.array(self.y)
        last = np.r_[0., y[:-1] - y.mean()]; a = k[np.ix_(i, i)] + .1 * np.outer(last, last) + d * d * np.exp(-abs(when[:, None] - when) / 30)
        a[when, when] += noise; b = k[i] + d * d * np.exp(-(t - when) / 30)[:, None]
        back = np.linalg.inv(np.linalg.cholesky(a)); y = back @ y
        q = back @ b; off = (back.T @ y) / (back ** 2).sum(0)
        return q.T @ y, np.diag(k) + d * d - (q ** 2).sum(0), off, .1 * (back @ last) @ y

    def fit(self):
        """Predictions for every setting, from the past only."""
        t, n = len(self.y), len(self.grid); live = self.weight > self.weight.max() - 14
        live[self.weight[:self.plain].argmax()] = True      # the others learn from the errors of this one
        self.mean, self.var, off = np.zeros((len(self.kinds), n)), np.zeros((len(self.kinds), n)), {}
        for z, (l, s, d) in enumerate(self.kinds):
            k = self.k.get((l, s), self.k[l])
            if t == 0 or not (live[z] or s is None):
                self.var[z] = np.diag(k) + .06 + d * d
            elif z < self.plain:
                self.mean[z], v, off[z], self.echo[z] = self.solve(k, s * s, d); self.var[z] = v + s * s
            elif t < 12: self.mean[z], v, _, self.echo[z] = self.solve(k, .06, 0.); self.var[z] = v + .06
            else:
                best = max(off, key=lambda x: self.weight[x]); i = np.array(self.rows)
                e = np.log(off[best] ** 2 + 1e-4) + 1.27; m = e.mean()
                a = self.loud[np.ix_(i, i)] + 4.93 * np.eye(t)
                loud = np.exp(np.clip(m + self.loud[:, i] @ np.linalg.solve(a, e - m), -7, 4))
                self.mean[z], v, _, self.echo[z] = self.solve(k, loud[i], d); self.var[z] = v + loud
        self.var = np.maximum(self.var, 1e-4); self.middle = np.mean(self.y) if t else 0.
        self.before = self.y[-1] - self.middle if t else 0.

    def chance(self, i, y, blur=0.):
        """The density of the outcome `y` at setting `i`. Both may be arrays."""
        p = np.exp(self.weight - self.weight.max()); p /= p.sum(); out = 0.
        for z in np.flatnonzero(p > 1e-4):
            m, v = self.mean[z][i] + self.echo[z] * self.before, self.var[z][i] + blur
            for w, e in ((.97, 0.), (.03, 4.)):
                out = out + p[z] * w * np.exp(-(y - m) ** 2 / (2 * (v + e))) / np.sqrt(2 * np.pi * (v + e))
        return out + 1e-12

    def learn(self, i, y):
        v = self.var[:, i]; far = (y - self.mean[:, i] - self.echo * self.before) ** 2
        self.weight += np.log(.97 * np.exp(-far / (2 * v)) / np.sqrt(v) + .03 * np.exp(-far / (2 * (v + 4))) / np.sqrt(v + 4) + 1e-12)
        self.rows.append(i); self.y.append(y); self.before = y - self.middle


def directions(n, size):
    """One vector for each line through the origin."""
    return [w for w in itertools.product(range(-size, size + 1), repeat=n)
            if any(w) and next(x for x in w if x) > 0 and math.gcd(*w) == 1]


class Referee:
    """Keeps, for each claim, the logarithm of what one has won by betting against it. There is a
    row for each direction `w` and a column for each shift `c`. `extra` are more claims, one a row.

    With a `slack` `e` a claim only says that the difference is never larger than `e`. To test this,
    the referee adds its own noise to the outcome, so that settings which differ by `e` look alike up
    to the factor `exp 1` (`nearly_true` in `Rati/Market/Laws.lean`). Then each bet has to pay for
    the most that such a difference could win (`exact_charge`)."""

    def __init__(self, world, size=2, shifts=np.arange(-8, 8.5, .5), extra=(), slack=0., seed=0):
        self.slack, self.r, self.log = slack, np.random.default_rng(seed + 7), None
        plain = directions(world.n, size); known = set(plain); sh = np.array(shifts)
        extra = [(w, c) for w, c in extra if tuple(w) not in known]
        self.w = np.array(plain + [tuple(w) for w, _ in extra])
        self.c = np.array([sh] * len(plain) + [c + sh - sh[len(sh) // 2] for _, c in extra])
        g, L = world.grid, world.levels; self.J = np.arange(-(L - 1), L)
        base = L ** np.arange(world.n)[::-1]
        t = g[None, None] + self.J[None, :, None, None] * self.w[:, None, None, :]
        ok = ((t >= 0) & (t < L)).all(-1)
        self.mate = np.where(ok, (t * base).sum(-1), -1)      # [direction, step, setting]
        # A bettor that forgets: part of the money follows the model, and the rest stays out.
        self.bet = np.full(self.c.shape, .5); self.won = np.zeros(self.bet.shape)
        self.lead = self.won.copy()      # by how much the model beats itself with the law built in
        self.most = self.won.copy(); self.when = np.full(self.won.shape, -1)
        self.row = {tuple(w): a for a, w in enumerate(self.w)}

    def laws(self, bits):
        """The directions that look harmless: no shift but one is left, and the model would have done
        better if it had believed in this one."""
        k = self.lead.argmin(1); a = np.arange(len(k))
        return self.w[(self.most[a, k] < bits) & (self.lead[a, k] < -bits)]

    def write(self, there, coin, mate, pays):
        """Tells the bets of this round to somebody else, such as the proved program in
        `tools/Referee.lean`: for each claim the weights of the coin, the stakes, and its pick."""
        mid = len(self.J) // 2; scale = coin[coin > 0].min()
        for a in np.flatnonzero(there.sum(1) > 1):
            k = np.flatnonzero(there[a]); weight = np.round(coin[mate[a, k]] / scale * 1000).astype(int)
            pick = int(np.flatnonzero(k == mid)[0]); w = ','.join(map(str, weight))
            for x in range(self.c.shape[1]):
                stake = weight * (self.bet[a, x] * pays[a, k, x] + 1 - self.bet[a, x])
                self.log.write(f"{','.join(map(str, self.w[a]))}:{self.c[a, x]:g} {w} "
                               f"{','.join(str(int(1000 * v) + 1) for v in stake)} {pick}\n")

    def find(self, w, c):
        """The place of a claim, or `None` if it is not on the list."""
        for s in (1, -1):
            a = self.row.get(tuple(s * np.array(w)))
            if a is not None:
                k = np.flatnonzero(abs(self.c[a] - s * c) < 1e-9)
                if len(k): return a, k[0]

    def errors(self, world):
        """How wrong each claim is in truth. Only for those who may look."""
        return np.array([[world.error(w, c) for c in row] for w, row in zip(self.w, self.c)], float)

    def see(self, t, coin, model, i, y):
        mate = self.mate[:, :, i]; there = mate >= 0; blur = 2 * self.slack ** 2
        if self.slack: y = y + self.r.laplace(0, self.slack)
        y2 = y + self.J[None, :, None] * self.c[:, None, :]
        p = model.chance(np.where(there, mate, 0)[:, :, None], y2, blur) * there[:, :, None]
        q = np.where(there, coin[np.where(there, mate, 0)], 0.); q /= q.sum(1, keepdims=True)
        if self.slack:      # the settings are equally likely up to `exp 1`, in the worst way for the claim
            o = np.argsort(-p, 1); b = np.take_along_axis(p, o, 1); z = 1 / math.e
            a = np.take_along_axis(np.broadcast_to(q[:, :, None], p.shape), o, 1)
            x, n = np.cumsum(a * b, 1), np.cumsum(a, 1)
            fee = ((x + z * (x[:, -1:] - x)) / np.maximum(n + z * (1 - n), 1e-300)).max(1)
        else: fee = (p * q[:, :, None]).sum(1)
        gain = model.chance(i, y, blur) / fee
        if self.log: self.write(there, coin, mate, p / fee[:, None, :])
        self.lead += np.log2(gain)
        all_ = self.bet * gain + 1 - self.bet; self.won += np.log2(all_)
        self.bet = .98 * self.bet * gain / all_ + .01
        self.most = np.maximum(self.most, self.won)

    def mark(self, t, bits):
        self.when[(self.when < 0) & (self.most >= bits)] = t


class Corners:
    """Judges the claims that two quantities do not act together. Before the coin is tossed, one
    pairs up the levels of both. So each setting is a corner of a square, and the coin is fair
    among its four corners. Then one bets against the equation that the corners would obey."""

    def __init__(self, world, box=None):
        self.n, self.L = world.n, world.levels; self.grid = world.grid
        self.box = box or [list(range(self.L))] * self.n      # the levels that the coin uses
        self.pairs = list(itertools.combinations(range(self.n), 2)); m = len(self.pairs)
        self.base = self.L ** np.arange(self.n)[::-1]
        self.bet, self.won, self.most, self.when = np.full(m, .5), np.zeros(m), np.zeros(m), np.full(m, -1)

    def see(self, t, r, model, i, y, bits):
        p = np.exp(model.weight - model.weight.max()); p /= p.sum(); s = self.grid[i]
        mate = np.empty((self.n, self.L), int)
        for q in range(self.n):
            a = r.permutation(self.box[q])[:len(self.box[q]) // 2 * 2]; mate[q] = np.arange(self.L)
            mate[q, a[::2]], mate[q, a[1::2]] = a[1::2], a[::2]
        for k, (a, b) in enumerate(self.pairs):
            da, db = mate[a, s[a]] - s[a], mate[b, s[b]] - s[b]
            if not (da and db): continue
            c = i + np.array([0, da * self.base[a], db * self.base[b], da * self.base[a] + db * self.base[b]])
            # Which corner is which must not depend on the coin. So look at the square from its lowest one.
            low = (da < 0) + 2 * (db < 0); c = c[[low ^ 0, low ^ 1, low ^ 2, low ^ 3]]; here = low
            each = model.mean[:, c] + (model.echo * model.before)[:, None]
            m = p @ each; sd = np.sqrt((p @ (model.var[:, c] + each ** 2) - m ** 2).max())
            sign = np.array([1, -1, -1, 1]); gap = sign @ m; tau = 1 if gap > 0 else -1
            x = tau * sign[here] * (y - m[here]) + abs(gap) / 4
            size = abs(gap) / 4 + sd * np.array([1., 2., 4.])
            pays = np.mean(np.where(abs(x) <= size, 1 + x / (3 * size), 0))
            all_ = self.bet[k] * pays + 1 - self.bet[k]; self.won[k] += np.log2(all_)
            self.bet[k] = .98 * self.bet[k] * pays / all_ + .01
        self.most = np.maximum(self.most, self.won); self.when[(self.when < 0) & (self.most >= bits)] = t


def run(world, rounds=250, bits=10, act=True, design='even', size=2, seed=0, track=None, extra=(), learn=True, slack=0., log=None):
    r = np.random.default_rng(seed + 10 ** 6)
    model, ref = Model(world.grid), Referee(world, size, extra=extra); box = None
    ref.log = log
    if slack: ref.slow = Referee(world, size, extra=extra, slack=slack, seed=seed)
    N = len(world.grid); coin = np.full(N, 1 / N); nxt = 0
    if design == 'box':      # come back to a few settings that are far apart
        L = world.levels; box = [[int(r.integers(2)), L - 1 - int(r.integers(2))] for _ in range(world.n)]
        coin = np.all([np.isin(world.grid[:, q], box[q]) for q in range(world.n)], 0) * 1.; coin /= coin.sum()
    ref.corners = Corners(world, box)
    for t in range(rounds):
        if t >= nxt:
            laws = ref.laws(bits) if learn and t >= 20 else ()
            if len(laws): model.believe(laws)
            model.fit(); nxt = t + max(4, t // 10)
            if design == 'keen' and t >= 20: coin = keen(model, ref, bits)
        if act: i = int(r.choice(N, p=coin)); y = world.act(i)
        else: i, y = world.watch()
        for a in (ref, ref.slow) if slack else (ref,): a.see(t, coin, model, i, y); a.mark(t + 1, bits)
        if design in ('even', 'box'): ref.corners.see(t + 1, r, model, i, y, bits)
        model.learn(i, y)
        if track: track(t + 1, ref, model)
    return ref, model


def keen(model, ref, bits):
    """A coin that prefers settings where the open claims would fail if the model were right. For
    each direction only the shift that looks best is taken seriously."""
    p = np.exp(model.weight - model.weight.max()); p /= p.sum()
    m, v = p @ model.mean, p @ model.var
    best = ref.won.argmin(1); score = np.zeros(len(m))
    for a in np.flatnonzero(ref.most[np.arange(len(best)), best] < bits):
        for j in (len(ref.J) // 2 - 1, len(ref.J) // 2 + 1):
            k = ref.mate[a, j]; ok = k >= 0
            score[ok] += np.minimum((m[k[ok]] - m[ok] - ref.J[j] * ref.c[a, best[a]]) ** 2 / v[ok], 9)
    return .5 / len(m) + .5 * score / score.sum() if score.sum() > 0 else np.full(len(m), 1 / len(m))
