#!/usr/bin/env python3
"""What is missing? If one renames the units, no law of nature changes. So if the quantities in front
of us obey a law that does change, something with units is not among them. It may be a constant of
nature, or the wind in this room.

One constant with the units `d` explains everything exactly if all renamings that leave it alone are
harmless (`one_constant_iff` in `Rati/Market/Experiment.lean`). So each refuted renaming rules out
all constants that it would leave alone."""
import numpy as np
from loop import directions


def claims(world, size=3):
    """Each renaming with the claim that it makes: the quantities change by `w`, the outcome by `c`.
    Only those are listed that fit on the grid. A renaming with `w = 0` changes nothing that one can
    set, so nobody has to test it: it is harmless exactly if `c = 0`."""
    D = np.array(world.units); out = {}
    for u in directions(D.shape[1], size):
        w = D @ u
        if abs(w).max() < world.levels: out[u] = (tuple(int(x) for x in w), float(np.dot(world.out, u)))
    return out


def missing(world, ref, bits, size=3):
    """`None` if all renamings are fine so far. Else three lists of units that one missing constant
    may have: `fits` if enough renamings that leave it alone are still alive, `ruled out` if one of
    them is dead, and `open` if there was too little to test."""
    dead, alive = [], []
    for u, (w, c) in claims(world, size).items():
        if not any(w): (dead if c else alive).append(u); continue
        k = ref.find(w, c)
        if k: (dead if ref.most[k] >= bits else alive).append(u)
    if not dead: return None
    out = {'fits': [], 'ruled out': [], 'open': []}
    for d in directions(len(world.out), size):
        kept = [u for u in alive if np.dot(u, d) == 0]
        if any(np.dot(u, d) == 0 for u in dead): out['ruled out'].append(d)
        elif kept and np.linalg.matrix_rank(np.array(kept)) == len(d) - 1: out['fits'].append(d)
        else: out['open'].append(d)
    return out
