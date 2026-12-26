"""Exact checks for PARITY_RECONSTRUCTION.md. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations

from parity_continuum import Box, check


def apply_rows(rows, x):
    return sum(((row & x).bit_count() % 2) << i for i, row in enumerate(rows))


def matrix(n, mask):
    rows = [0]*n
    for k, (i, j) in enumerate(combinations(range(n), 2)):
        if (mask >> k) & 1:
            rows[i] |= 1 << j
            rows[j] |= 1 << i
    degrees = [r.bit_count() % 2 for r in rows]
    d = sum(z << i for i, z in enumerate(degrees))
    a = [r ^ ((1 ^ z) << i) for i, (r, z) in enumerate(zip(rows, degrees))]
    return rows, d, a


def nullity_laws(size):
    law = [F(1)]
    yield law
    for _ in range(size):
        out = [F(0)]*(len(law)+1)
        for k, prob in enumerate(law):
            u = F(1, 2**k)
            if k:
                out[k-1] += prob*(1-u)
            out[k] += prob*u/2
            out[k+1] += prob*u/2
        check(sum(out) == 1)
        yield out
        law = out


def enumerate_systems():
    laws = list(nullity_laws(6))
    for n in range(1, 7):
        count = 1 << (n*(n-1)//2)
        ranks = Counter()
        # For each choice of h = 2,...,n-1 fine vertices, keep the graph
        # on the other vertices fixed and vary all edges touching a fine one.
        edges = list(combinations(range(n), 2))
        coarse = {h: sum(1 << j for j, (_, y) in enumerate(edges) if y < n-h)
                  for h in range(2, n)}
        images = Counter()
        odd_fail = 0
        all_ones = (1 << n)-1
        for mask in range(count):
            m, d, a = matrix(n, mask)
            mixed, same = Counter(), set()
            for x in range(1 << n):
                b = d ^ apply_rows(a, x)
                mixed[b] += 1
                tags = b ^ x
                if n <= 5:
                    # Compute the two independent tests directly.
                    direct = sum(((row & (x if (x >> i) & 1 else all_ones ^ x))
                                  .bit_count() % 2) << i for i, row in enumerate(m))
                    check(direct == tags)
                same.update((tags, tags ^ all_ones))
            k = n - (len(mixed).bit_length()-1)
            check(set(mixed.values()) == {2**k})
            ranks[k] += 1
            for h, kept in coarse.items():
                images[h, mask & kept] += len(mixed)
            if n % 2 == 0:
                check(all(b.bit_count() % 2 == 0 for b in same))
                missing = sum(b.bit_count() % 2 and b not in mixed for b in range(1 << n))
                check(2*missing == (1 << n)-len(mixed))
                odd_fail += missing
        dim = n - (1 if n % 2 else 2)
        law = laws[dim]
        check(all(ranks[k] == count*p for k, p in enumerate(law)))
        for (h, _), image_size in images.items():
            free = count >> coarse[h].bit_count()
            bound = sum(p/2**j for j, p in enumerate(laws[h-1]))
            check(F(image_size, free*2**n) <= bound)
        coverage = sum(p/2**k for k, p in enumerate(law))
        if n % 2 == 0:
            check(F(odd_fail, count*2**(n-1)) == 1-coverage)
        print(f"{n} points, {count:5d} matrices, unique {law[0]}, coverage {coverage}")


def spectrum():
    # Exhaust one orbit calculation directly by a Walsh transform.
    n = 6
    edges = list(combinations(range(n), 2))
    size = 1 << len(edges)
    fixed = sum(1 << i for i, (x, y) in enumerate(edges) if x < 3 <= y)
    values = []
    for mask in range(size):
        _, _, a = matrix(n, mask)
        values.append(int(all(apply_rows(a, x) for x in range(1, 1 << n))))
    # Conditional variance over the two internal graphs.
    sums = Counter()
    for mask, value in enumerate(values):
        sums[mask & ~fixed] += value
    var = F(sum(v*v for v in sums.values()), size*(1 << fixed.bit_count()))
    var -= F(sum(values), size)**2
    for k in range(len(edges)):
        step = 1 << k
        for i in range(size):
            if not i & step:
                x, y = values[i], values[i+step]
                values[i], values[i+step] = x+y, x-y
    energy = sum(z*z for i, z in enumerate(values) if i and not i & fixed)
    check(var == F(energy, size**2))
    # Nonzero frequencies read as quadratics on the even-weight vectors.
    basis = [(1 << i) | (1 << (n-1)) for i in range(n-1)]
    vectors = [sum(1 << j for j in range(n-1) if x & (1 << j))
               | ((x.bit_count() % 2) << (n-1)) for x in range(1 << (n-1))]
    check(all(b in vectors for b in basis))
    tests = [sum(1 << i for i, (u, v) in enumerate(edges)
                 if (x >> u) & (x >> v) & 1) for x in vectors]
    check(all(sum((mask & t).bit_count() % 2 for t in tests) >= len(vectors)//4
              for mask in range(1, size)))
    print(f"Six-point conditional variance = nonconstant internal energy = {var}")


def constants():
    weight, total = F(1), F(1)
    covered = F(1)
    for i in range(1, 25):
        weight /= 2**i-1
        total += weight
        covered += weight/2**i
    tail = weight/(2**25-2)
    lo, hi = 1/(total+tail), 1/total
    check(F(41942, 100000) < lo < hi < F(41943, 100000))
    check(covered/(total+tail) < F(2, 3) < (covered+tail)/total)
    root = F(1, 4) + F(3, 4)*lo
    check(root-F(4, 1000) > F(56, 100))
    check(F(251, 1000) < F(45, 100)*(root-F(4, 1000)))
    check(lo+F(2, 3)-1 > F(86, 1000))
    check(F(1, 20000**2)*2 < F(1, 10**8))
    check((Box(16)*Box(-80).exp()).hi < Box("1e-30").lo)
    check((Box(11)/12).hi < Box("0.95").lo)
    s = Box(11)/12
    price = (2*s).log()+(1-s)*(1-s).log()/s
    check(price.hi < Box("0.381").lo)
    print(f"Limiting unique probability {float(lo):.9f}, coverage 2/3")
    print(f"Mixed unique probability {float(root):.9f}, local agreement below 45%")
    print("Re-entry price bound below 0.381 nats")


if __name__ == "__main__":
    constants()
    enumerate_systems()
    spectrum()
