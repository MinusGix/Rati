"""Critical prices for exchange-symmetric, agreement-preserving encoders.

Run python3 -B examples/parity_critical.py. The fixed-noise test compares
two adaptive rules with every fixed bipartition at the whole-word crossing.
The sparse test encloses the unrestricted price using rational p and m.
See docs/PARITY_CRITICAL.md.
"""
from fractions import Fraction as Q

from parity_scale import UNIT, entropy, entropy_term


# Every entropy expression below uses fewer than 1000 terms, each with
# error below 10^7 fixed-point units (see parity_scale.py).
ERR = Q(10**11, UNIT)


def H(probs):
    return Q(entropy(probs), UNIT)


def h(x):
    return H([x, 1-x])


def price(gain, risk_step):
    if risk_step <= 0:
        raise ArithmeticError("nonpositive price denominator")
    return (gain-ERR)/risk_step, (gain+ERR)/risk_step


def cut(r, m, j):
    # H - m*h(p)/2 equals the fair coin entropy less its uncertainty
    # when the error is empty. Return this offset and the copying risk.
    x, y = r**j, r**(m-j)
    return h(Q(1, 2)) - (x+y)*h(x/(x+y))/2, 1-(x+y)/2


def quarters(r, m):
    # Split at the root if both halves are active, otherwise split
    # the one active half at its own midpoint. Lift by the block charge.
    if m % 4:
        raise ValueError("four equal quarters required")
    quiet = r**(m//4)
    mass = [Q(0)]*16
    for d in range(16):
        w = quiet**(4-d.bit_count())*(1-quiet)**d.bit_count()
        mask = 3 if d & 3 and d & 12 else 5
        mass[d & mask] += w/2
        mass[d & (15 ^ mask)] += w/2
    # For each active quarter the most likely fine pattern has one
    # flip. A nonzero correction can actually beat copying here.
    unit = ((1-r)/r)*quiet/(1-quiet)
    success = max(v*unit**i.bit_count() for i, v in enumerate(mass))
    return H(mass)-2*h(1-quiet), 1-success


def priority(r, m):
    # Equal halves. If just one is active, isolate its first disagreement.
    # Divide each endpoint mass by s*t**weight before taking logs. The
    # removed terms cancel against the half input entropy.
    if m % 2:
        raise ValueError("equal halves required")
    s = r**(m//2)
    t = (1-r)/r
    coin = h(Q(1, 2))

    def g(x):
        # x log x, with x/4 in the domain of entropy_term.
        return 2*x*coin - 4*Q(entropy_term(x/4), UNIT)

    zero = s*s*(2+m*t)
    largest = zero
    cost = coin - s*g(zero/s)/2
    for i in range(1, m//2+1):
        # Classify a nonempty endpoint by least index i. It can be
        # the remainder after removing any one of i-1 earlier bits.
        other = 1-s+(i-1)*s*t
        single = other+r**i
        cost -= s*t*g(single) + (r**i-s)*t*g(other)
        largest = max(largest, s*t*single)
    return cost, 1-largest/2


def check_formulas():
    """Sum directly over small words to check the grouped costs and maxima."""
    for p in (Q(1, 100), Q(1, 10), Q(1, 4), Q(2, 5), Q(49, 100)):
        r = 1-p
        for m in range(2, 13, 2):
            n = m//2
            for rule in (cut, priority, quarters):
                if rule is quarters and m % 4:
                    continue
                mass = [Q(0)]*(1 << m)
                for d in range(1 << m):
                    left = d & ((1 << n)-1)
                    if left == 0 or left == d:
                        if rule is priority:
                            left = d & -d
                        if rule is quarters:
                            left = d & (((1 << (n//2))-1)*(1+(1 << n)))
                    half = r**(m-d.bit_count())*p**d.bit_count()/2
                    mass[left] += half
                    mass[d ^ left] += half
                cost, risk = cut(r, m, n) if rule is cut else rule(r, m)
                if risk != 1-max(mass) or abs(cost-(H(mass)-m*h(p)/2)) > ERR:
                    raise ArithmeticError(("direct enumeration", p, m, rule.__name__))


def compare(p, m):
    r = 1-p
    base, safe = cut(r, m, 0)
    fixed = []
    for j in range(1, m//2+1):
        cost, risk = cut(r, m, j)
        fixed.append(price(base-cost, risk-safe))
    cost, risk = quarters(r, m)
    lo, hi = price(base-cost, risk-safe)
    if lo <= max(upper for _, upper in fixed):
        raise ArithmeticError(("not separated", p, m))
    cost, risk = priority(r, m)
    first, last = price(base-cost, risk-safe)
    if first <= hi:
        raise ArithmeticError(("priority not separated", p, m))
    scale = r**(m//2)
    print(f"p={p}, m={m}, normalized prices, best fixed ~ {float(max(y for _, y in fixed)/scale):.8f}, "
          f"quarters ~ {float((lo+hi)/(2*scale)):.8f}, priority ~ {float((first+last)/(2*scale)):.8f}")


def sparse(p, m):
    # Twice the entropy gain for splitting doubles alone, divided by
    # the probability of a double. Singletons absorb all split mass.
    a = (1-p)**m
    t = p/(1-p)
    s = m*(m-1)//2 * a*t*t
    z = 1+a-s
    eta = (m-1)*t
    if a <= Q(1, 2):
        raise ValueError("copying needs a separate check")
    # log(x) from the absolute entropy term for 0 < x <= 1.
    def log(x):
        return -Q(entropy_term(x), UNIT)/x
    def f(v):
        return -v*log(a/v)
    lower = (f(z)-f(1+a))/s - 2*(1+eta)*log(1/(1+eta))/eta
    upper = -2*log(a)/(1-a)-1+log(1/(2+m*t))
    # Inflate errors for the divisions. The factors below dominate
    # both expressions in the displayed test range.
    if not (eta <= 1 and m*t <= 1 and s <= 1-a and s <= eta):
        raise ArithmeticError("sparse error budget")
    lo, hi = lower-ERR/s, upper+ERR/s
    if not 0 < lo < hi:
        raise ArithmeticError("empty price enclosure")
    print(f"sparse p={p}, m={m}, price between "
          f"{(lo*10**9//1)/1e9:.9f} and {-(-hi*10**9//1)/1e9:.9f}")


if __name__ == "__main__":
    check_formulas()
    for p, sizes in [(Q(1, 10), (128, 256, 512)), (Q(1, 4), (64, 128, 256)),
                     (Q(2, 5), (32, 64, 128))]:
        for m in sizes:
            compare(p, m)
    for n in (10, 32, 100, 320, 1000):
        sparse(Q(1, n*n), n)
