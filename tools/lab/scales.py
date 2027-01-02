#!/usr/bin/env python3
"""Laws that are simple only on some unknown scale.

If fast trains run on fast trains, their speeds do not add up. But some function of them does. Here
nobody knows the right scales, neither for what one sets nor for what one reads: all dials have odd
marks, and one only knows which mark is higher. The claim is "there are scales on which the outcome
of both is the sum of what each does".

Then only the order is left. If a scale is right, the outcome never falls when one goes up on it. So
somebody may bet, for two settings `a` and `b`, that `a` gives more: they see the outcome, and the
higher it is, the more they believe that the coin had picked `a`. This is fair if `a` is not higher
than `b` on the true scale (`pair_fair` in `Rati/Market/Scales.lean`). Once it is certain that each
of some settings `a` is above its `b`, and both sides use each level equally often, no scale fits
(`no_scale_fits`). Such a list is a certificate, and everybody can check it."""
import itertools, math
import numpy as np
import loop, worlds


def odd(r):
    """An odd dial: some rising function from [0, 1] to [0, 1]."""
    a, b, w = r.uniform(.5, 2.5), r.uniform(.5, 2.5), r.uniform()
    return lambda t: w * np.asarray(t, float) ** a + (1 - w) * (1 - (1 - np.asarray(t, float)) ** b)


class Odd(worlds.World):
    """`law(x, y)` in the units of a textbook, for `x` and `y` in their ranges. The experimenter only
    sees knobs from 0 to 1, and a reading that rises with the true outcome in some odd way."""

    def __init__(self, name, law, x, y, seed=0, levels=6, at=None, dials=None, **kw):
        r = np.random.default_rng(seed + 99)
        self.dials = dials or [odd(r) for _ in range(3)]
        self.textbook = law; self.ranges = (x, y); self.at = at or [np.linspace(0, 1, levels)] * 2
        ends = [float(law(a, b)) for a in np.linspace(*x, 30) for b in np.linspace(*y, 30)]
        self.low, self.high = min(ends), max(ends); m = (levels - 1) / 2
        super().__init__(name, ['x', 'y'], lambda k: float(self.reading(*(self.at[q][int(k[q] + m)] for q in (0, 1)))),
                         levels=levels, seed=seed, **kw)
        self.args = dict(name=name, law=law, x=x, y=y, seed=seed, dials=self.dials, **kw)

    def true(self, q, knob):
        """What the textbook says for a place of the knob."""
        a, b = self.ranges[q]; return a + (b - a) * self.dials[q](knob)

    def reading(self, p, q):
        z = (self.textbook(self.true(0, p), self.true(1, q)) - self.low) / (self.high - self.low)
        return 4 * self.dials[2](np.clip(z, 0, 1))

    def moved(self, at):
        """The same world with the knobs at other places."""
        return Odd(levels=len(at[0]), at=at, **self.args)


def laws(**kw):
    """Textbook laws of two quantities. The first ones have scales on which they are sums."""
    def warm(f, t): return 3 * np.log(f) - np.log(np.expm1(f / t))      # as astronomers write it
    table = {
        'train on train': (lambda a, b: (a + b) / (1 + a * b), (.05, .97), (.05, .97)),
        'energy of a fast body': (lambda m, p: np.hypot(m, p), (.2, 3), (.2, 3)),
        'two resistors': (lambda a, b: a * b / (a + b), (.3, 5), (.3, 5)),
        'two noises': (lambda a, b: np.log10(10 ** a + 10 ** b), (0, 3), (0, 3)),
        'swing': (lambda l, a: np.sqrt(l) * (1 + a * a / 16 + 11 * a ** 4 / 3072), (.2, 2), (.1, 2.5)),
        'glow': (warm, (.5, 8), (.5, 4)),
        'thick gas': (lambda t, v: 8 * t / (3 * v - 1) - 3 / v ** 2, (.7, 1.5), (.6, 3)),
        'ripple': (lambda a, b: a + b + .6 * np.sin(a * b), (0, 2.5), (0, 2.5)),
        'hump': (lambda a, b: a * np.exp(-a / b), (.5, 4), (.5, 4)),
        'ball in honey': (lambda r, m: (np.sqrt(m * m + 4 * r ** 3) - m) / (2 * r), (.5, 3), (.5, 6)),
    }
    return {n: (lambda s, n=n, v=v, **k: Odd(n, *v, seed=s, **{**kw, **k})) for n, v in table.items()}


ADDS = ('train on train', 'energy of a fast body', 'two resistors', 'two noises', 'swing')


def parts(world):
    """Which hidden numbers count for a setting: one for each level of each quantity."""
    L, n = world.levels, world.n; F = np.zeros((len(world.grid), n * L))
    for q in range(n): F[np.arange(len(F)), q * L + world.grid[:, q]] = 1
    return F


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


def short(levels):
    """All balanced lists of two or three comparisons between two quantities, as arrays
    `(high, low)` with a row for each list. Both sides have the same rows and the same columns."""
    out = []
    for m in (2, 3):
        rows = np.array(list(itertools.combinations(range(levels), m)))
        cols = np.array(list(itertools.permutations(range(levels), m)))
        high = (rows[:, None] * levels + cols[None]).reshape(-1, m)
        for p in itertools.permutations(range(m)):
            for q in itertools.permutations(range(m)):
                if any(a == b == k for k, (a, b) in enumerate(zip(p, q))): continue
                out.append((high, (rows[:, None, p] * levels + cols[None][:, :, q]).reshape(-1, m)))
    return out


class Order:
    """Judges proposals. Each is a balanced list of settings `high` and `low`, and says that each
    `high` gives more than its `low`. So no scale can get all of it right. The evidence starts from
    zero when it is proposed, and the whole list pays only once, for its number (`proposals`)."""

    def __init__(self, world, bits=10):
        self.F, self.short, self.bits = parts(world), short(world.levels), bits
        self.lists, self.proof, self.when = [], None, -1

    def propose(self, high, low):
        k = len(self.lists) + 1; m = len(high)
        self.lists.append(dict(high=high, low=low, need=self.bits + math.log2(k * (k + 1)), won=np.zeros(m),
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
        each = 1 / np.maximum(1 - np.exp(-np.maximum(gap, 0) ** 2 / (4 * math.log(2) * (var[:, None] + var[None]))), 1e-4)
        best = min(((c.min(), a[c.argmin()], b[c.argmin()]) for a, b in self.short
                    for c in [each[a, b].sum(1)]), key=lambda x: x[0])
        high, low = np.nonzero(gap > 1e-9); c = cheapest(self.F, high, low, each[high, low])
        if c and each[high[c[0]], low[c[0]]].sum() < best[0]: best = 0, high[c[0]], low[c[0]]
        todo = [(x['need'] - np.minimum(x['most'], x['need'])) * each[x['high'], x['low']] for x in self.lists]
        new = (self.bits + math.log2(k * (k + 1))) * each[best[1], best[2]]
        old = min(range(k - 1), key=lambda j: todo[j].sum()) if todo else None
        if old is None or new.sum() < .7 * todo[old].sum():
            if new.sum() > max(left, 100): return even
            self.propose(best[1], best[2]); old = k - 1; todo.append(new)
        if todo[old].sum() > max(left, 100): return even
        coin = np.zeros(n); c = todo[old] + .5
        np.add.at(coin, self.lists[old]['high'], c); np.add.at(coin, self.lists[old]['low'], c)
        return .2 * even + .8 * coin / coin.sum()


def run(world, rounds=300, bits=10, seed=0, aim=True):
    """Tries to show that no scale fits. Returns the judge and the model."""
    r = np.random.default_rng(seed + 10 ** 6); model, order = loop.Model(world.grid), Order(world, bits)
    n = len(world.grid); coin = np.full(n, 1 / n); nxt = 0
    for t in range(rounds):
        if t >= nxt:
            model.fit(); nxt = t + max(4, t // 10); p = np.exp(model.weight - model.weight.max()); p /= p.sum()
            base = p @ model.mean; var = p @ (model.var + model.mean ** 2) - base ** 2
            if order.proof: break
            if t >= 40:
                coin = order.plan(base, var, rounds - t)
                if not aim: coin = np.full(n, 1 / n)
        mean = base + float(p @ model.echo) * model.before
        i = int(r.choice(n, p=coin)); y = world.act(i)
        order.see(t + 1, coin, mean, var, i, y); model.learn(i, y)
    model.fit()
    return order, model


class Scale:
    """The scales on which the expected outcomes come closest to a sum. `read` turns a reading into
    the new scale, and `set[q]` the place of a knob. Only the zero and the unit are free."""

    def __init__(self, world, mean, knots=7):
        F = parts(world); L = world.levels; at = np.quantile(mean, np.linspace(0, 1, knots))
        hat = np.array([np.interp(mean, at, e) for e in np.eye(knots)]).T; hat = hat - hat.mean(0)
        rest = hat - F @ np.linalg.lstsq(F, hat, rcond=None)[0]
        # Scales that leave as little as possible of the outcome unexplained, for their size.
        val, vec = np.linalg.eigh(hat.T @ hat); keep = val > 1e-6 * val.max(); W = vec[:, keep] / np.sqrt(val[keep])
        val, v = np.linalg.eigh(W.T @ rest.T @ rest @ W); c = W @ v[:, 0]; c = c * np.sign(c[-1] - c[0])
        self.left = float(max(val[0], 0) ** .5); self.rises = bool((np.diff(c) > 0).all())
        f = np.linalg.lstsq(F, hat @ c, rcond=None)[0].reshape(2, L); self.unit = np.ptp(f, 1).sum() / 10
        self.at, self.c = at, c / self.unit; self.knobs, self.f = world.at, (f - f.min(1, keepdims=True)) / self.unit

    def read(self, y): return np.interp(y, self.at, self.c)

    def steps(self, n):
        """Places of both knobs such that each step is as long as all others on the new scale."""
        long = min(np.ptp(self.f[q]) for q in range(2)) / (n - 1); out = []
        for q in range(2):
            o = np.argsort(self.f[q]); out.append(np.interp(long * np.arange(n), self.f[q][o], self.knobs[q][o]))
        return out


def truth(world):
    """The certificate with the largest differences that the clean law has, or `None`."""
    z = world.clean; high, low = np.nonzero(z[:, None] - z[None] > 1e-9); best = cheapest(parts(world), high, low, z[low] - z[high])
    return best and ((z[high] - z[low])[best[0]].min(), [(tuple(world.grid[high[k]]), tuple(world.grid[low[k]]), w) for k, w in zip(*best)])
