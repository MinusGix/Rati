"""Outward bounds for the dense-phase results in PARITY_DENSE.md.

Run python3 -B examples/parity_dense.py from the Rati root.
"""
from decimal import Decimal as D
from math import comb

from parity_continuum import Box, check, dense_test, g, sparse_cap


def crossing(theta, m=16):
    """Split positive even occupancy counts at their first occupied cell."""
    t = (theta/m).exp()-1
    # even[k] and odd[k] exclude the empty set, with weight t per bit.
    even, odd = [Box(0)], [Box(0)]
    for _ in range(m):
        e, o = even[-1], odd[-1]
        even.append(e+t*o)
        odd.append(o+t*(1+e))
    s = even[-1]
    z = 1+theta.exp()
    gain = g(z-s)-g(z)
    for i in range(m):
        later = m-1-i
        gain += t*g(1+i*t+odd[later])
        gain += t*even[later]*g(1+i*t)
    return gain/s


def enumerate_masks(theta, m):
    """Directly group endpoint masses and compare with the recurrence."""
    t = (theta/m).exp()-1
    weight = [Box(1)]
    for _ in range(m):
        weight.append(weight[-1]*t)
    counts = [Box(0) for _ in range(1 << m)]
    splits = Box(0)
    for mask in range(1 << m):
        w = weight[mask.bit_count()]
        first = 0 if mask.bit_count() % 2 else mask & -mask
        if first:
            splits += w
        counts[first] += w
        counts[mask ^ first] += w
    total = sum(comb(m, j)*weight[j] for j in range(m+1))
    gain = -g(1+total)
    for i, mass in enumerate(counts):
        if mass.lo > 0:
            gain += mass*(mass/weight[i.bit_count()]).log()
    diff = gain/splits - crossing(theta, m)
    check(-D("1e-22") < diff.lo <= 0 <= diff.hi < D("1e-22"))


def certify(lo, hi):
    if crossing(Box(lo, hi)).lo > D("0.5"):
        return 1
    check(hi-lo > D("1e-10"))
    mid = (lo+hi)/2
    return certify(lo, mid) + certify(mid, hi)


def coherent_return():
    # The moment decreases with intensity. Test at the start of the ray.
    x = (-Box(57)/32).exp()
    cell = x*x+(1-x*x)*x
    moment = Box(1)
    for _ in range(16):
        moment *= cell
    check(moment.hi < Box(-26).exp().lo)
    check((Box(1)/200 + 8*200*Box(-13).exp()).hi < D("0.009"))
    check((54*Box(-13).exp()).hi < D("0.001"))


def mixing():
    # theta >= 2,400,000 and theta^2/m >= 12,000, m >= 200 theta.
    # 3 pairs, two count tails plus one singleton tail. For each vertex
    # the lower and upper cross-count tails cost one term apiece.
    delta = 9*(-Box(2400000)/21000).exp() + 6*Box(-20).exp()
    err = Box(1)/1000 + 2000*delta
    check(err.hi < D("0.0011"))
    check(((Box("0.475")-err)/Box(2).log()).lo > D("0.68"))


def coverage():
    # Penalty at missed fraction 12% and list volume 3/2.
    penalty = Box("0.12")*(2+Box(1)/Box("0.24")).log()
    check(penalty.lo > (Box(2).log()-Box("0.475")).hi)
    # Conditional independent benchmark. n >= 25,000 and expected hits <= 100.
    ceiling = 1-(-Box("1.5")/Box("0.996")).exp() + Box("1.5")/100 + Box(4)/50000
    check(ceiling.hi < D("0.80"))


if __name__ == "__main__":
    for m in (3, 6, 10, 16):
        enumerate_masks(Box(1), m)
    check(sparse_cap(Box("0.32")).hi < D("0.5"))
    count = certify(D("0.75"), D("1.4"))
    check(crossing(Box(1)).lo > D("0.52076"))
    coherent_return()
    print(f"16 cells, price 1/2. Whole through 0.32, split beats whole on "
          f"[0.75, 1.4] ({count} intervals), whole from 57.")
    dense_test(Box("0.5"), Box("0.02"), Box("0.95"), 50000)
    mixing()
    coverage()
    print("Dense mixing, list coverage and independent benchmark checks passed.")
