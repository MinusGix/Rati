#!/usr/bin/env python3
"""Laws that are simple only on some unknown scale.

If fast trains run on fast trains, their speeds do not add up. But some function of them does. Here
nobody knows the right scales, neither for what one sets nor for what one reads: all dials have odd
marks, and one only knows which mark is higher. The claim is "there are scales on which the outcome
of both is the sum of what each does". Two laws may also share a dial, such as the speed of a train
in two different experiments. Then the claim can be that one scale is right in both.

Then only the order is left. If a scale is right, the outcome never falls when one goes up on it. So
somebody may bet, for two settings `a` and `b`, that `a` gives more: they see the outcome, and the
higher it is, the more they believe that the coin had picked `a`. This is fair if `a` is not higher
than `b` on the true scale (`pair_fair` in `Rati/Market/Scales.lean`). Once it is certain that each
of some settings `a` is above its `b`, and both sides use each level equally often, no scale fits
(`proposed_lists`). Such a list is a certificate, and everybody can check it.

If no scale was refuted, this does not mean that there is one. Some laws here are almost sums."""
import itertools, math
import numpy as np
import loop, worlds


def odd(r):
    """An odd dial: some rising function from [0, 1] to [0, 1]."""
    a, b, w = r.uniform(.5, 2.5), r.uniform(.5, 2.5), r.uniform()
    return lambda t: w * np.asarray(t, float) ** a + (1 - w) * (1 - (1 - np.asarray(t, float)) ** b)


class Odd(worlds.World):
    """`law(x, y, ...)` in the units of a textbook, for each quantity in its range. The experimenter
    only sees knobs from 0 to 1, and a reading that rises with the true outcome in some odd way."""

    def __init__(self, name, law, *ranges, seed=0, levels=6, at=None, dials=None, **kw):
        r = np.random.default_rng(seed + 99); n = len(ranges)
        self.dials = dials or [odd(r) for _ in range(n + 1)]      # the last one is for the reading
        self.textbook, self.ranges, self.at = law, ranges, at or [np.linspace(0, 1, levels)] * n
        ends = law(*np.meshgrid(*[np.linspace(*x, 30 if n < 3 else 12) for x in ranges]))
        self.low, self.high = ends.min(), ends.max(); m = (levels - 1) / 2
        super().__init__(name, list('xyzuv'[:n]), lambda k: float(self.reading(*(a[int(b + m)] for a, b in zip(self.at, k)))),
                         levels=levels, seed=seed, **kw)
        self.args = dict(seed=seed, dials=self.dials, **kw)

    def true(self, q, knob):
        """What the textbook says for a place of the knob."""
        a, b = self.ranges[q]; return a + (b - a) * self.dials[q](knob)

    def reading(self, *knobs):
        z = (self.textbook(*(self.true(q, k) for q, k in enumerate(knobs))) - self.low) / (self.high - self.low)
        return 4 * self.dials[-1](np.clip(z, 0, 1))

    def moved(self, at):
        """The same world with the knobs at other places."""
        return Odd(self.name, self.textbook, *self.ranges, levels=len(at[0]), at=at, **self.args)


def laws(**kw):
    """Textbook laws. The first ones have scales on which they are sums."""
    slow, fast = np.sqrt, lambda v: 1 / np.sqrt(1 - v * v); speed = (.05, .97)
    table = {
        'train on train': (lambda a, b: (a + b) / (1 + a * b), speed, speed),
        'energy of a fast body': (np.hypot, (.2, 3), (.2, 3)),
        'two resistors': (lambda a, b: a * b / (a + b), (.3, 5), (.3, 5)),
        'two noises': (lambda a, b: np.log10(10 ** a + 10 ** b), (0, 3), (0, 3)),
        'swing': (lambda l, a: np.sqrt(l) * (1 + a * a / 16 + 11 * a ** 4 / 3072), (.2, 2), (.1, 2.5)),
        'enzyme and blocker': (lambda s, i: s / (s * (1 + i / 3) + 1 + i), (.2, 5), (0, 5)),
        'three trains': (lambda a, b, c: np.tanh(np.arctanh(a) + np.arctanh(b) + np.arctanh(c)), *[(.05, .9)] * 3),
        # The glow of a hot body for its colour and temperature, in logarithms as astronomers write it.
        'glow': (lambda f, t: 3 * np.log(f) - np.log(np.expm1(f / t)), (.5, 8), (.5, 4)),
        # Light in running water, as Fresnel had it in 1818. It is right as long as the water is slow.
        'light in water': (lambda u, v: u + v * (1 - u * u), (.3, .9), speed),
        # One litre at 40 degrees, and one adds some litres of another temperature.
        'mixed water': (lambda l, t: (40 + l * t) / (1 + l), (.1, 4), (5, 90)),
        'ripple': (lambda a, b: a + b + .6 * np.sin(a * b), (0, 2.5), (0, 2.5)),
        'two pulls': (lambda a, b: np.sqrt(a * a + b * b + a * b), (.2, 3), (.2, 3)),      # at 60 degrees
        'ball in honey': (lambda r, m: (np.sqrt(m * m + 4 * r ** 3) - m) / (2 * r), (.5, 3), (.5, 6)),
        # Each two of these three add on some scale, but not all of them.
        'current, two resistors': (lambda i, a, b: i * a * b / (a + b), (.3, 3), (.3, 5), (.3, 5)),
    }
    return {n: (lambda s, n=n, v=v, **k: Odd(n, *v, seed=s, **{**kw, 'levels': 6 if len(v) < 4 else 4, **k}))
            for n, v in table.items()}


ADDS = ('train on train', 'energy of a fast body', 'two resistors', 'two noises', 'swing', 'enzyme and blocker', 'three trains')


class Claim:
    """Some worlds and the claim that each of them is a sum on some scale. `names[w][q]` is the name
    of a dial. If two worlds share a dial, the claim is that one scale is right in both. With a minus
    the outcome falls with this quantity. All that the judge needs is the table `F`: which hidden
    numbers count for a setting. Only settings of the same world can be compared."""

    def __init__(self, *worlds, names=None):
        self.worlds = worlds; names = names or [[f'{w}{q}' for q in range(x.n)] for w, x in enumerate(worlds)]
        at, n = {}, 0
        for x, name in zip(worlds, names):
            for d in name:
                if d.strip('-') not in at: at[d.strip('-')] = n; n += x.levels
        self.F = np.zeros((sum(len(x.grid) for x in worlds), n)); self.world, self.place = [], []; i = 0
        for w, (x, name) in enumerate(zip(worlds, names)):
            for s in x.grid:
                for q, d in enumerate(name): self.F[i, at[d.strip('-')] + s[q]] = -1 if d[0] == '-' else 1
                self.world.append(w); self.place.append(tuple(int(v) for v in s)); i += 1
        self.world = np.array(self.world); self.clean = np.concatenate([x.clean for x in worlds])
        self.start = np.r_[0, np.cumsum([len(x.grid) for x in worlds])]

    def act(self, i): w = self.world[i]; return self.worlds[w].act(i - self.start[w])

    def text(self, high, low, weight):
        cell = lambda i: (f'{self.worlds[self.world[i]].name} ' if len(self.worlds) > 1 else '') + str(self.place[i])
        return ', '.join((f'{w:g} times ' if abs(w - 1) > 1e-6 else '') + f'{cell(a)} > {cell(b)}' for a, b, w in zip(high, low, weight))


def same_speed(**kw):
    """Trains on trains, and a second law for the speed of a train. Is it the same scale? The first
    two have it in common, and for the others it is a different one."""
    fast = lambda v: 1 / np.sqrt(1 - v * v); speed = (.05, .97)
    table = {
        'pitch of a whistle': (lambda f, v: np.log(f * np.sqrt((1 - v) / (1 + v))), (.3, 3), '-v'),      # Doppler
        'angle of a star': (lambda a, v: np.arctan(np.tan(a / 2) * np.sqrt((1 - v) / (1 + v))), (.3, 2.8), '-v'),
        'momentum': (lambda m, v: np.log(m * v * fast(v)), (.3, 3), 'v'),
        'energy of motion': (lambda m, v: np.log(m * (fast(v) - 1)), (.3, 3), 'v'),
        'slow clock': (lambda t, v: np.log(t * fast(v)), (.3, 3), 'v'),
    }
    def make(seed, name, law, x, d, levels=6, at=None):
        r = np.random.default_rng(seed + 99); a = [odd(r) for _ in range(5)]
        one = Odd('trains', lambda a, b: (a + b) / (1 + a * b), speed, speed, seed=seed, dials=[a[0], a[1], a[2]], levels=levels, at=at and [at[0], at[1]], **kw)
        two = Odd(name, law, x, speed, seed=seed + 500, dials=[a[3], a[1], a[4]], levels=levels, at=at and [at[2], at[1]], **kw)
        return Claim(one, two, names=[['u', 'v'], ['x', d]])
    return {n: (lambda s, n=n, v=v, **k: make(s, n, *v, **k)) for n, v in table.items()}


def positive(A, b):
    """The smallest `|A x - b|` with `x >= 0`, and only few entries that are not zero (Lawson and
    Hanson)."""
    x, on = np.zeros(A.shape[1]), np.zeros(A.shape[1], bool)
    for _ in range(5 * len(A)):
        w = A.T @ (b - A @ x); w[on] = -np.inf; j = int(w.argmax())
        if w[j] <= 1e-10: break
        on[j] = True
        while on.any():
            s = np.zeros(len(x)); s[on] = np.linalg.lstsq(A[:, on], b, rcond=None)[0]
            if s[on].min() > 1e-12: x = s; break
            bad = on & (s <= 1e-12); x = x + (x[bad] / (x[bad] - s[bad] + 1e-300)).min() * (s - x)
            on &= x > 1e-12; x[~on] = 0
    return x, float(np.linalg.norm(A @ x - b))


def balance(F, high, low):
    """Weights for comparisons such that both sides use each hidden number equally often, or `None`.
    Then there is a scale that gets all of them right."""
    if not len(high): return None
    x, rest = positive(np.vstack([(F[high] - F[low]).T, np.ones(len(high))]), np.r_[np.zeros(F.shape[1]), 1.])
    return x if rest < 1e-7 else None


def cheapest(F, high, low, cost):
    """A certificate whose dearest comparison is as cheap as possible: `(places, weights)`."""
    o = np.argsort(cost); lo, hi = 0, len(o)
    if balance(F, high[o], low[o]) is None: return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if balance(F, high[o[:mid]], low[o[:mid]]) is None: lo = mid
        else: hi = mid
    x = balance(F, high[o[:hi]], low[o[:hi]]); k = np.flatnonzero(x > 1e-9)
    return o[k], x[k] / x[k].min()


class Short:
    """All balanced lists of two or three comparisons. Comparisons that change the hidden numbers in
    the same way are of one kind, so first one looks for kinds that cancel."""

    def __init__(self, claim):
        code = claim.F.astype(np.int64) @ np.random.default_rng(0).integers(-2 ** 40, 2 ** 40, claim.F.shape[1])
        same = claim.world[:, None] == claim.world[None]; np.fill_diagonal(same, False)
        self.high, self.low = np.nonzero(same); kinds, self.kind = np.unique(code[self.high] - code[self.low], return_inverse=True)
        n = len(kinds); self.by = np.argsort(self.kind, kind='stable'); self.first = np.searchsorted(self.kind[self.by], np.arange(n))
        i, j = np.triu_indices(n); rest = -(kinds[i] + kinds[j]); k = np.minimum(np.searchsorted(kinds, rest), n - 1)
        ok = (kinds[k] == rest) & (k >= j); self.three = np.stack([i[ok], j[ok], k[ok]], 1)
        other = np.minimum(np.searchsorted(kinds, -kinds), n - 1); ok = (kinds[other] == -kinds) & (other >= np.arange(n))
        self.two = np.stack([np.arange(n)[ok], other[ok]], 1)

    def best(self, cost):
        """The list with the lowest total cost: `(total, high, low)`."""
        c = cost[self.high, self.low]; each = np.minimum.reduceat(c[self.by], self.first); out = []
        for lists in (self.two, self.three):
            total = each[lists].sum(1); k = total.argmin()
            pick = [(f := np.flatnonzero(self.kind == d))[c[f].argmin()] for d in lists[k]]
            out.append((total[k], self.high[pick], self.low[pick]))
        return min(out, key=lambda x: x[0])


class Order:
    """Judges proposals. Each is a balanced list of settings `high` and `low`, and says that each
    `high` gives more than its `low`. So no scale can get all of it right. The evidence starts from
    zero when it is proposed, and the whole list pays only once, for its number (`proposals`)."""

    def __init__(self, claim, bits=10):
        self.claim, self.short, self.bits = claim, Short(claim), bits
        self.lists, self.proof, self.when = [], None, -1

    def propose(self, high, low, weight):
        k = len(self.lists) + 1; m = len(high)
        self.lists.append(dict(high=high, low=low, weight=weight, need=self.bits + math.log2(k * (k + 1)), won=np.zeros(m),
                               most=np.zeros(m), bet=np.full(m, .5)))

    def see(self, t, coin, mean, var, i, y):
        """The outcome `y` came out at `i`. `mean` and `var` are what the model had expected."""
        for x in self.lists:
            for k in np.flatnonzero((x['high'] == i) | (x['low'] == i)):
                a, b = x['high'][k], x['low'][k]; gap = mean[a] - mean[b]; q = coin[a] / (coin[a] + coin[b])
                if gap <= 0 or not 0 < q < 1: continue
                trust = gap / ((var[a] + var[b]) / 2) * (y - (mean[a] + mean[b]) / 2) + math.log(q / (1 - q))
                trust = .97 / (1 + math.exp(-max(-50., min(50., trust)))) + .03 * q
                pays = trust / q if i == a else (1 - trust) / (1 - q); all_ = x['bet'][k] * pays + 1 - x['bet'][k]
                x['won'][k] += math.log2(all_); x['bet'][k] = .98 * x['bet'][k] * pays / all_ + .01
            x['most'] = np.maximum(x['most'], x['won'])
            if self.proof is None and (x['most'] >= x['need']).all(): self.proof, self.when = x, t

    def plan(self, mean, var, left):
        """A coin that comes back to the settings of the list that seems to need the fewest rounds."""
        n = len(mean); gap = mean[:, None] - mean[None]; even = np.full(n, 1 / n); k = len(self.lists) + 1
        gap = np.where(self.claim.world[:, None] == self.claim.world[None], gap, 0)
        each = 1 / np.maximum(1 - np.exp(-np.maximum(gap, 0) ** 2 / (4 * math.log(2) * (var[:, None] + var[None]))), 1e-4)
        best = *self.short.best(each), None; high, low = np.nonzero(gap > 1e-9); c = cheapest(self.claim.F, high, low, each[high, low])
        if c and each[high[c[0]], low[c[0]]].sum() < best[0]: best = 0, high[c[0]], low[c[0]], c[1]
        todo = [(x['need'] - np.minimum(x['most'], x['need'])) * each[x['high'], x['low']] for x in self.lists]
        new = (self.bits + math.log2(k * (k + 1))) * each[best[1], best[2]]
        old = min(range(k - 1), key=lambda j: todo[j].sum()) if todo else None
        if old is None or new.sum() < .7 * todo[old].sum():
            if new.sum() > max(left, 100): return even
            self.propose(best[1], best[2], np.ones(len(best[1])) if best[3] is None else best[3]); old = k - 1; todo.append(new)
        if todo[old].sum() > max(left, 100): return even
        coin = np.zeros(n); c = todo[old] + .5
        np.add.at(coin, self.lists[old]['high'], c); np.add.at(coin, self.lists[old]['low'], c)
        return .2 * even + .8 * coin / coin.sum()


def run(claim, rounds=300, bits=10, seed=0, aim=True, keen=False):
    """Tries to show that no scale fits. Returns the judge and the models, one for each world. Whoever
    is `keen` proposes something even if there is no hope that it will be certain in time."""
    claim = claim if isinstance(claim, Claim) else Claim(claim)
    r = np.random.default_rng(seed + 10 ** 6); order = Order(claim, bits); models = [loop.Model(w.grid) for w in claim.worlds]
    n = len(claim.F); coin = np.full(n, 1 / n); nxt = 0
    for t in range(rounds):
        if t >= nxt:
            nxt = t + max(4, t // 10); base, var, echo = [], [], []
            for m in models:
                m.fit(); p = np.exp(m.weight - m.weight.max()); p /= p.sum(); b = p @ m.mean
                base.append(b); var.append(p @ (m.var + m.mean ** 2) - b ** 2); echo.append(float(p @ m.echo))
            if order.proof: break
            if t >= 40 * len(models):
                coin = order.plan(np.concatenate(base), np.concatenate(var), math.inf if keen else rounds - t)
                if not aim: coin = np.full(n, 1 / n)
        mean = np.concatenate([b + e * m.before for b, e, m in zip(base, echo, models)])
        i = int(r.choice(n, p=coin)); y = claim.act(i); w = claim.world[i]
        order.see(t + 1, coin, mean, np.concatenate(var), i, y); models[w].learn(i - claim.start[w], y)
    for m in models: m.fit()
    return order, models


def splines(t, k=8):
    """Smooth bumps on [0, 1] (cubic B-splines), a column for each."""
    t = np.clip(np.asarray(t, float), 0, 1 - 1e-12); at = np.r_[[0] * 3, np.linspace(0, 1, k - 2), [1] * 3]
    B = ((t[:, None] >= at[:-1]) & (t[:, None] < at[1:])) * 1.
    for d in range(1, 4):
        n = B.shape[1] - 1; l, r = at[d:d + n] - at[:n], at[d + 1:d + 1 + n] - at[1:1 + n]
        B = (t[:, None] - at[:n]) / np.where(l > 0, l, np.inf) * B[:, :-1] \
            + (at[d + 1:d + 1 + n] - t[:, None]) / np.where(r > 0, r, np.inf) * B[:, 1:]
    return B


class Scale:
    """The smooth scales that explain the readings best: `reading = back(f(x) + g(y))` and noise.
    Only the zero, the unit and the sign are free, so here the sum goes from 0 to 1."""

    def __init__(self, x, y, z):
        self.x, self.y, self.z = (np.asarray(v, float) for v in (x, y, z)); self.X, self.Y = splines(x), splines(y)
        t = np.linspace(0, 1, 60); B = splines(t); starts = []
        for a in (0, 1):
            for b in (0, 1):
                for w in (.3, .7):
                    f, g = (np.linalg.lstsq(B, v * abs(c - t), rcond=None)[0] for v, c in ((w, a), (1 - w, b)))
                    starts.append(self.improve(f, g, 12))
        _, self.f, self.g, self.c = min((self.improve(f, g, 60) for _, f, g, _ in sorted(starts, key=lambda v: v[0])[:3]),
                                        key=lambda v: v[0])

    def improve(self, f, g, steps):
        """Gauss and Newton's method, with a small price for bends, and little weight for wild values."""
        t = splines(np.linspace(0, 1, 80)); k = len(f); D = np.diff(np.eye(k), 3, axis=0); bend = .02 * D.T @ D
        price = np.kron(np.eye(3), bend); z = self.z
        for _ in range(steps):
            a, b = t @ f, t @ g; size = np.ptp(a) + np.ptp(b); f, g = (f - a.min()) / size, (g - b.min()) / size
            u = self.X @ f + self.Y @ g; P = splines(u); c = np.linalg.solve(P.T @ P + bend + 1e-6 * np.eye(k), P.T @ z)
            slope = (splines(u + 1e-4) - splines(u - 1e-4)) @ c / 2e-4; r = z - P @ c
            J = np.hstack([P, slope[:, None] * self.X, slope[:, None] * self.Y])
            w = 1 / np.maximum(1, abs(r) / (3 * np.median(abs(r)) / .67 + 1e-9)); now = np.r_[c, f, g]
            step = np.linalg.solve(J.T @ (w[:, None] * J) + price + 1e-5 * np.eye(3 * k), J.T @ (w * r) - price @ now)
            cost = lambda v: (w * (z - splines(self.X @ v[k:2 * k] + self.Y @ v[2 * k:]) @ v[:k]) ** 2).sum() + v @ price @ v
            h = next((h for h in .5 ** np.arange(8) if cost(now + h * step) <= cost(now) + 1e-12), 0)
            c, f, g = np.split(now + h * step, 3)
            if h * abs(step).max() < 1e-5: break
        return float(np.sqrt(np.mean((z - splines(self.X @ f + self.Y @ g) @ c) ** 2))), f, g, c

    def of(self, q, knob): return splines(np.atleast_1d(knob)) @ (self.f, self.g)[q]

    def steps(self, n):
        """Places of both knobs such that each step is as long as all others on the new scale."""
        t = np.linspace(0, 1, 400); v = [self.of(q, t) for q in (0, 1)]; long = min(np.ptp(a) for a in v) / (n - 1)
        return [np.interp(a.min() + long * np.arange(n), a[np.argsort(a)], t[np.argsort(a)]) for a in v]


def new_steps(world, rounds=150, seed=0, turns=2):
    """Looks for the scale, and moves the knobs to equal steps on it. Returns both."""
    r = np.random.default_rng(seed + 5); data = []
    for _ in range(turns):
        for i in r.integers(len(world.grid), size=rounds):
            a, b = world.grid[i]; data.append((world.at[0][a], world.at[1][b], world.act(i)))
        scale = Scale(*np.array(data).T); world = world.moved(scale.steps(world.levels))
    return scale, world


def truth(claim):
    """The certificate with the largest differences that the clean law has, or `None`: the smallest of
    its differences, and its comparisons."""
    claim = claim if isinstance(claim, Claim) else Claim(claim); z = claim.clean
    high, low = np.nonzero((z[:, None] - z[None] > 1e-9) & (claim.world[:, None] == claim.world[None]))
    best = cheapest(claim.F, high, low, z[low] - z[high])
    return best and (float((z[high] - z[low])[best[0]].min()), claim.text(high[best[0]], low[best[0]], best[1]), len(best[0]))


if __name__ == '__main__':
    for name, make in {**laws(), **same_speed()}.items():
        w = make(0); order, _ = run(w); text = f'{name:22}'
        if order.proof: print(text, f'no scale fits (round {order.when}):', order.claim.text(*(order.proof[k] for k in ('high', 'low', 'weight')))); continue
        if isinstance(w, Claim) or w.n > 2: print(text, 'not refuted'); continue
        scale, new = new_steps(w); ref, _ = loop.run(new, rounds=200, seed=1)
        alive = [tuple(int(v) for v in d) + (float(c),) for d, cs, m in zip(ref.w, ref.c, ref.most) for c, x in zip(cs, m) if x < 10]
        print(text, 'not refuted. On the new scale these claims are alive:', alive)
