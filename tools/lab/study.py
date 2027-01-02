#!/usr/bin/env python3
"""What the loop can do in worlds whose laws we know, and where it goes wrong.

    python3 tools/lab/study.py [hidden | laws | nearly | together | fair | proved | scales | same]

Each part takes about a minute on four cores. `settled` counts the directions that have no true
shift and for which every shift is dead. This is harder than to count dead claims, since most wrong
shifts are very wrong."""
import os; os.environ['OPENBLAS_NUM_THREADS'] = '1'
import collections, io, subprocess, sys
from concurrent.futures import ProcessPoolExecutor
import numpy as np
import loop, scales, units, worlds

REFEREE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../.lake/build/bin/referee')
NASTY = dict(drift=.1, wake=.3, spikes=.05)
KINDS = {'calm': {}, 'nasty': NASTY, 'watching': dict(drift=.1), 'bad dial': dict(dial=.02)}


def over(f, jobs):
    with ProcessPoolExecutor(4) as ex: return list(zip(jobs, ex.map(f, jobs, chunksize=1)))


def hidden_job(a):
    name, seed, kw = a
    w = worlds.Creep(seed) if name == 'creep' else worlds.physics(**KINDS[kw])[name](seed)
    ref, _ = loop.run(w, rounds=300, seed=seed, extra=units.claims(w).values())
    err = ref.errors(w); m = units.missing(w, ref, 10)
    return int((err < 1e-9).sum()), int(((err < 1e-9) & (ref.when > 0)).sum()), m


def hidden():
    """Which worlds miss a constant, and with which units?"""
    jobs = [(n, s, 'calm') for n in [*worlds.physics(), 'creep'] for s in range(2)] + [('ball', s, 'bad dial') for s in range(2)]
    for (name, seed, kw), (true, killed, m) in over(hidden_job, jobs):
        say = 'nothing is missing' if m is None else f"one of {m['fits'][:6]}{' ...' if len(m['fits']) > 6 else ''}, ruled out {len(m['ruled out'])}, open {len(m['open'])}"
        print(f'{name:20}{kw:9} seed {seed}: {killed:3} of {true:3} true claims died. Missing: {say}')


def regression(w, rows, ys, size=2, looks=None):
    """What most people would do: fit a cubic curve, and test for each direction and shift whether
    it is flat enough. Returns when each claim was first rejected at the level `2^-10`."""
    from math import erfc, sqrt
    g = (w.grid - w.grid.mean(0)) / w.levels * 2; P = [np.ones(len(g))]
    for d in range(1, 4):
        for c in __import__('itertools').combinations_with_replacement(range(w.n), d): P.append(np.prod(g[:, c], 1))
    P = np.array(P).T; when = np.full((len(loop.directions(w.n, size)), 33), -1); shifts = np.arange(-8, 8.5, .5)
    base = w.levels ** np.arange(w.n)[::-1]
    for t in looks:
        if t <= P.shape[1] + 5: continue
        X, y = P[rows[:t]], np.array(ys[:t]); inv = np.linalg.pinv(X.T @ X); b = inv @ X.T @ y
        s2 = ((y - X @ b) ** 2).sum() / (t - P.shape[1]); cov = s2 * inv
        for a, v in enumerate(loop.directions(w.n, size)):
            q = w.grid + np.array(v); ok = ((q >= 0) & (q < w.levels)).all(1); D = P[(q[ok] * base).sum(1)] - P[ok]
            u, sv, vt = np.linalg.svd(D, full_matrices=False); k = int((sv > 1e-8 * sv[0]).sum())
            one = np.ones(len(D)); m = (u[:, :k].T @ (D @ b)); o = u[:, :k].T @ one; C = (vt[:k] * sv[:k, None]) @ cov @ (vt[:k] * sv[:k, None]).T
            Ci = np.linalg.pinv(C)
            for z, c in enumerate(shifts):
                e = m - c * o; x = float(e @ Ci @ e)
                # Wilson and Hilferty's approximation of the chi-squared distribution
                n = ((x / k) ** (1 / 3) - 1 + 2 / (9 * k)) / sqrt(2 / (9 * k))
                if when[a, z] < 0 and erfc(n / sqrt(2)) / 2 < 2 ** -10: when[a, z] = t
    return when


def laws_job(a):
    kw, seed = a; w = worlds.invented(seed, n=3, **KINDS[kw]); rows, ys = [], []
    act = w.act
    def keep(i): y = act(i); rows.append(i); ys.append(y); return y
    w.act = keep; ref, _ = loop.run(w, rounds=200, seed=seed, act=kw != 'watching'); err = ref.errors(w)
    out = []
    for when in (ref.when, regression(w, rows, ys, looks=[200]), regression(w, rows, ys, looks=range(20, 201, 10))):
        true = err < 1e-9; dead = when > 0; no = ~true.any(1) & ~np.isnan(err).any(1)
        out.append((int(true.sum()), int((true & dead).sum()), int(no.sum()), int((no & dead.all(1)).sum())))
    return out


def laws():
    """The loop against ordinary regression, which looks once at the end or after every 10 rounds."""
    R = collections.defaultdict(list)
    for (kw, _), v in over(laws_job, [(k, s) for k in KINDS for s in range(30)]): R[kw].append(v)
    for kw, v in R.items():
        v = np.array(v).sum(0)
        print(f'{kw:9}', ' | '.join(f'{n}: {x[1]} of {x[0]} true claims died, settled {x[3] / x[2]:.0%}' for n, x in zip(('loop', 'regression, one look', 'regression, many looks'), v)))


def nearly_job(a):
    bend, learn, seed = a; w = worlds.invented(seed, n=3, bend=bend)
    ref, _ = loop.run(w, rounds=600, seed=seed, learn=learn, slack=.3)
    near = [(x, k) for x in range(len(ref.w)) for k in range(ref.c.shape[1]) if (w.error(ref.w[x], ref.c[x, k]) or 9) < 2.5]
    return [(w.most(ref.w[x], ref.c[x, k]), ref.when[x, k] > 0, ref.slow.when[x, k] > 0) for x, k in near]


def nearly():
    """Claims that are only nearly true. `plain` asks if they are exactly true, and `slack` if they
    are right up to 0.3."""
    R = collections.defaultdict(list)
    for (b, l, _), v in over(nearly_job, [(b, l, s) for b in (0., .02, .05, .1) for l in (False, True) for s in range(5)]): R[l] += v
    for l, v in R.items():
        print('\nThe guesser', 'believes the laws that look best.' if l else 'does not use the laws that it finds.'); v = np.array(v)
        for lo, hi in ((-1, 1e-9), (1e-9, .1), (.1, .2), (.2, .3), (.3, .6), (.6, 1.2), (1.2, 9)):
            x = v[(v[:, 0] > lo) & (v[:, 0] <= hi)]
            if len(x): print(f'  largest error {max(lo, 0):.1f} to {hi:.1f}: {len(x):3} claims, plain kills {x[:, 1].mean():.0%}, slack kills {x[:, 2].mean():.0%}')


def together_job(a):
    kind, kw, design, seed = a; w = worlds.invented(seed, n=3, kind=kind, **KINDS[kw])
    ref, _ = loop.run(w, rounds=300, seed=seed, design=design); c = ref.corners
    return [(w.together(i, j), c.when[k]) for k, (i, j) in enumerate(c.pairs)]


def together():
    """Which quantities act together? The coin spreads over all settings, or comes back to a few."""
    R = collections.defaultdict(list); jobs = [(k, n, d, s) for k in ('apart', 'one', 'pair', 'rough') for n in ('calm', 'nasty') for d in ('even', 'box') for s in range(12)]
    for (k, n, d, _), v in over(together_job, jobs): R[k, n, d] += v
    for (k, n, d), v in R.items():
        v = np.array(v); no, yes = v[v[:, 0] < 1e-9], v[v[:, 0] > 5]
        print(f"{k:6}{n:6} {'spread out' if d == 'even' else 'come back '}: {(no[:, 1] > 0).sum()} of {len(no)} true claims died",
              f'| {(yes[:, 1] > 0).sum()} of {len(yes)} found, half of them after {np.median(np.where(yes[:, 1] < 0, np.inf, yes[:, 1]))} rounds' if len(yes) else '')


def fair_job(seed):
    w = worlds.World('small', ['a', 'b'], lambda x: x[0] - x[1] + 1.5 * np.tanh(x[0] + x[1]), levels=5, seed=seed, **NASTY)
    ref, _ = loop.run(w, rounds=60, size=1, seed=seed); return float(ref.most[ref.errors(w) < 1e-9].max())


def fair():
    """How often does a true claim come near its end? In many small nasty worlds with one of them."""
    x = np.array([v for _, v in over(fair_job, range(3000))])
    for b in (1, 2, 3, 4, 5, 6, 8, 10): print(f'{b:2} bits: {(x >= b).mean():.4f}, and at most {2. ** -b:.4f} is promised')


def proved_job(a):
    name, seed = a; w = worlds.physics()[name](seed); log = io.StringIO()
    ref, _ = loop.run(w, rounds=150, seed=seed, log=log)
    said = subprocess.run([REFEREE], input=log.getvalue(), capture_output=True, text=True, check=True).stdout
    wrong = {x.split('\t')[0]: 'wrong' in x for x in said.splitlines()}
    table = [(wrong[f"{','.join(map(str, v))}:{c:g}"], ref.when[x, k] > 0, w.error(v, c) < 1e-9)
             for x, v in enumerate(ref.w) for k, c in enumerate(ref.c[x]) if w.error(v, c) is not None]
    return log.getvalue().count('\n'), np.array(table).T


def proved():
    """The loop hands its bets to the referee in Lean, which is proved to be fair."""
    if not os.path.exists(REFEREE): sys.exit('Run `lake build referee` first.')
    for (name, seed), (n, (lean, here, true)) in over(proved_job, [(n, s) for n in ('glow', 'fast body') for s in range(2)]):
        print(f'{name:10} seed {seed}: {n} bets on {len(lean)} claims. Lean calls {lean.sum()} wrong, this program {here.sum()}, they agree on {(lean == here).sum()}. True claims called wrong: {(lean & true).sum()} of {true.sum()}')


def scale_job(a):
    name, seed, kind, rounds, aim = a
    w = {**scales.laws(**KINDS[kind]), **scales.same_speed(**KINDS[kind])}[name](seed); t = scales.truth(w)
    o, _ = scales.run(w, rounds, seed=seed, aim=aim); c = o.claim.clean
    sure = [(a, b) for x in o.lists for a, b, m in zip(x['high'], x['low'], x['most']) if m >= x['need']]
    return o.when, sum(c[a] <= c[b] + 1e-9 for a, b in sure), len(sure), t[0] if t else 0


def scale_table(names, seeds, rounds, kinds):
    jobs = [(n, s, k, rounds, a) for n in names for k, a in kinds for s in range(seeds)]; out = dict(over(scale_job, jobs)); sure = wrong = 0
    for n in names:
        text = f'{n:24}'
        for k, a in kinds:
            r = [out[n, s, k, rounds, a] for s in range(seeds)]; w = sorted(x[0] for x in r if x[0] > 0)
            text += f" | {k}{'' if a else ', spread out'}: {len(w)} of {seeds}" + (f', rounds {w[0]} to {w[-1]}' if w else '')
            sure += sum(x[2] for x in r); wrong += sum(x[1] for x in r)
        print(text, '| smallest difference %.2f to %.2f' % (min(x[3] for x in r), max(x[3] for x in r)))
    print(f'{wrong} of {sure} comparisons that became certain were wrong')


def scales_():
    """Is there a scale on which the law is a sum? How often this was refuted."""
    scale_table(scales.laws(), 8, 300, [('calm', True), ('nasty', True), ('calm', False)])


def steps_job(a):
    name, seed = a; w = scales.laws()[name](seed); s, new = scales.new_steps(w, seed=seed); t = np.linspace(0, 1, 200)
    book = {'train on train': np.arctanh, 'energy of a fast body': np.square, 'two resistors': lambda x: 1 / x, 'two noises': lambda x: 10 ** x}[name]
    alike = lambda q, v: abs(np.corrcoef(v, book(w.true(q, t)))[0, 1]); ref, _ = loop.run(new, rounds=200, seed=seed)
    alive = sum(int(((m < 10) & (abs(np.array(d)).sum() > 0)).sum()) for d, m in zip(ref.w, ref.most)); a_, k = ref.find((1, -1), 0.)
    return min(alike(q, s.of(q, t)) for q in (0, 1)), min(alike(q, t) for q in (0, 1)), ref.most[a_][k] < 10, alive


def same():
    """Trains on trains, and a second law of the speed. Is it the same scale? And which scale is it?"""
    scale_table(scales.same_speed(), 8, 700, [('calm', True)])
    names = ('train on train', 'energy of a fast body', 'two resistors', 'two noises'); out = dict(over(steps_job, [(n, s) for n in names for s in range(8)]))
    for n in names:
        r = [out[n, s] for s in range(8)]; f = lambda k: '%.3f (%.3f to %.3f)' % (np.median([x[k] for x in r]), min(x[k] for x in r), max(x[k] for x in r))
        print(f'{n:24} the scale found is like the one in the book: {f(0)}, the marks of the dial: {f(1)};',
              f'on new steps "one up, one down, no change" is alive in {sum(x[2] for x in r)} of 8, claims alive: {sorted(x[3] for x in r)}')


if __name__ == '__main__':
    parts = dict(hidden=hidden, laws=laws, nearly=nearly, together=together, fair=fair, proved=proved, scales=scales_, same=same)
    for p in sys.argv[1:] or parts: print('\n==', p, '==', parts[p].__doc__.split('\n\n')[0]); parts[p]()
