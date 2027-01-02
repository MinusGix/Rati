#!/usr/bin/env python3
"""Made-up worlds with a hidden law, for a program that wants to find the law.

A setting is a list of whole numbers, one for each quantity that one can set. Level `k` means `2^k`
times some middle value. The outcome is the logarithm (base 2) of what one measures. In such a
world a claim is a pair `(w, c)`: "if one changes the levels by `w`, the outcome only moves by `c`".
The worlds know which claims are true, since they can look at their law: the middle and the scatter
of the outcome for each setting. A claim is true if it is right about both.
"""
import itertools, math, random
import numpy as np

log2 = math.log2


class World:
    """`law(levels)` is the outcome without noise, or a pair of this and its scatter. `units[q]` are the units of a quantity, as
    exponents, and `hidden` are the units of a constant that the world does not mention."""

    def __init__(self, name, quantities, law, units=None, out=None, hidden=None, levels=6,
                 noise=.15, drift=0., wake=0., spikes=0., seed=0):
        self.name, self.quantities, self.law = name, quantities, law
        self.units, self.out, self.hidden = units, out, hidden
        self.n, self.levels = len(quantities), levels
        self.noise, self.drift, self.wake, self.spikes = noise, drift, wake, spikes
        self.r = random.Random(seed)
        self.grid = np.array(list(itertools.product(range(levels), repeat=self.n)))
        laws = [law([x - (levels - 1) / 2 for x in s]) for s in self.grid]
        self.scatter = np.array([math.hypot(noise, y[1]) if isinstance(y, tuple) else noise for y in laws])
        self.clean = np.array([y[0] if isinstance(y, tuple) else y for y in laws])
        self.index = {tuple(s): i for i, s in enumerate(self.grid)}
        self.mood, self.last = 0., 0.

    def act(self, i):
        """Somebody chooses setting number `i`. A hidden mood changes slowly, and a run may leave
        something behind for the next one."""
        r = self.r
        self.mood = .97 * self.mood + self.drift * r.gauss(0, 1)
        y = self.clean[i] + self.mood + self.wake * self.last + self.scatter[i] * r.gauss(0, 1)
        if r.random() < self.spikes: y += r.gauss(0, 3)
        self.last = self.clean[i] - self.clean.mean()
        return y

    def watch(self):
        """Nobody chooses. Here the world picks the setting, and it depends on the mood: the first
        quantity is high when the mood is."""
        s = [self.r.randrange(self.levels) for _ in range(self.n)]
        s[0] = min(self.levels - 1, max(0, round((self.levels - 1) / 2 + 4 * self.mood + self.r.gauss(0, .7))))
        i = self.index[tuple(s)]
        return i, self.act(i)

    def error(self, w, c):
        """How wrong a claim is: the typical size of the difference that it denies, as a multiple of
        the scatter. A scatter that is `e` times too large or small counts like a shift by `1.4`."""
        t = self.grid + np.array(w); ok = ((t >= 0) & (t < self.levels)).all(1)
        if not ok.any(): return None
        k = np.array([self.index[tuple(x)] for x in t[ok]])
        s, s2 = self.scatter[ok], self.scatter[k]
        return float(np.sqrt(np.mean((self.clean[k] - self.clean[ok] - c) ** 2 / (s * s2) + 2 * np.log(s2 / s) ** 2)))


def drag_coefficient(re):
    """Clift and Gauvin's formula for a ball in a stream."""
    return 24 / re * (1 + .15 * re ** .687) + .42 / (1 + 42500 * re ** -1.16)


STEP = 1.3      # here one level means a factor of 2^1.3, also for the force


def drag(x, sound=None):
    v, d, rho, mu = (2. ** (STEP * k) for k in x)
    f = drag_coefficient(20 * rho * v * d / mu) * rho * v * v * d * d
    if sound: f *= 1 + 2 / (1 + math.exp(-4 * math.log(v / sound)))
    return log2(f) / STEP


def lumps(x):
    """Light comes in lumps. On average one catches power times time, and the scatter says how many
    lumps there were."""
    return x[0] + x[1], math.sqrt(2.08 * 2. ** -(x[0] + x[1] + 6))


def physics(**kw):
    """Textbook laws: quantities with their units (powers of mass, length and time), the law, the
    units of the outcome, and the units of the constant that is hidden."""
    ball = [('speed', (0, 1, -1)), ('size', (0, 1, 0)), ('density', (1, -3, 0)), ('viscosity', (1, -1, -1))]
    force, energy = (1, 1, -2), (1, 2, -2)
    laws = {
        'ball': (ball, drag, force, None),
        'ball, sound hidden': (ball, lambda x: drag(x, 1.), force, (0, 1, -1)),
        'ball in a wind': (ball, lambda x: drag([log2(2 ** (STEP * x[0]) + 1) / STEP, *x[1:]]), force, (0, 1, -1)),
        'glow': ([('frequency', (0, 0, -1)), ('heat', energy)],
                 lambda x: log2(2 ** x[0] / math.expm1(2. ** (x[0] - x[1]))), energy, (1, 2, -1)),
        'fast body': ([('mass', (1, 0, 0)), ('speed', (0, 1, -1))],
                      lambda x: x[0] + log2(1 / math.sqrt(1 - .95 * 4 ** (x[1] - 2.5)) - 1), energy, (0, 1, -1)),
        'two weights': ([('mass 1', (1, 0, 0)), ('mass 2', (1, 0, 0)), ('distance', (0, 1, 0))],
                        lambda x: x[0] + x[1] - 2 * x[2], force, (1, -3, 2)),
        'light in lumps': ([('power', (1, 2, -3)), ('time', (0, 0, 1))], lumps, energy, energy),
        'two pulls': ([('pull 1', force), ('wait', (0, 0, 1)), ('pull 2', force), ('stiffness', (1, 0, -2))],
                      lambda x: log2(2. ** x[0] * math.exp(-2. ** x[1]) + 2. ** x[2]) - x[3], (0, 1, 0), (0, 0, 1)),
    }
    def make(name, q, law, out, hidden):
        return lambda s: World(name, [a for a, _ in q], law, [u for _, u in q], out, hidden, seed=s, **kw)
    return {name: make(name, *v) for name, v in laws.items()}


class Creep(World):
    """A spring in honey. Each pull adds to what is left of the last one, and only the time that
    this takes is hidden. If the same piece is used again and again, the law speaks of everything
    that was done to it, and not of one round."""

    def __init__(self, seed=0, **kw):
        super().__init__('creep', ['pull', 'stiffness', 'wait'], lambda x: x[0] - x[1],
                         [(1, 1, -2), (1, 0, -2), (0, 0, 1)], (0, 1, 0), (0, 0, 1), seed=seed, **kw)
        self.x = 0.

    def act(self, i):
        pull, stiff, wait = self.grid[i] - (self.levels - 1) / 2
        self.x = 2. ** (pull - stiff) + self.x * math.exp(-2. ** wait)
        return log2(self.x) + self.noise * self.r.gauss(0, 1)


def invented(seed, n=4, bend=0., **kw):
    """A law that nobody has seen: a power law times a curve that depends depends on one product of powers.
    With a `bend` the powers are not quite whole numbers, and then many claims are nearly true."""
    r = random.Random(seed)
    vec = lambda m: [r.randint(-m, m) for _ in range(n)]
    b, a = vec(2), vec(1)
    while sum(map(abs, a)) < 2: a = vec(1)
    shape, at, jump, k = r.choice(['bend', 'step', 'hump']), r.uniform(-1, 1), r.choice([-1, 1]) * r.uniform(1, 2.5), r.uniform(1, 3)

    b2, a2 = ([p + bend * r.choice([-1, 1]) for p in v] for v in (b, a))

    def law(x):
        u = sum(p * q for p, q in zip(a2, x)) - at
        curve = {'bend': jump * math.log1p(math.exp(k * u)) / k, 'step': jump / (1 + math.exp(-4 * u)),
                 'hump': jump * math.exp(-u * u / 4)}[shape]
        return sum(p * q for p, q in zip(b2, x)) + curve
    w = World(f'invented {seed}', [f'q{i}' for i in range(n)], law, seed=seed, **kw)
    w.truth = dict(b=b, a=a, shape=shape)
    return w
