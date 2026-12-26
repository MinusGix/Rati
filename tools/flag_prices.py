"""Regenerate the four ParityFlagBand Lean modules. See docs/PARITY_SOLUTION.md.

This optional search uses NumPy and SciPy (HiGHS). A numerical failure can
prevent finding a certificate. Only Lean verifies a proposed proof. The
default command compares the generated text with the checked-in files.
Use --output DIR to inspect alternatives without changing the sources.
"""

import argparse
from collections import Counter
from functools import cache
from math import ceil, floor, log
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "examples"))
from parity_pinning import balance, binary as h, pin_score


# Endpoints for the four files. Adjacent intervals share their endpoints.
BANDS = {
    "157": (.157, .158, .158956),
    "158956": (.158956, .16, .162),
    "162": (.162, .165, .168, .17, .174, .178, .182, .186, .19),
    "190": (.19, .195, .20, .205, .21, .22, .23, .24, .25, .26,
            .27, .28, .285, .29, .295, .30),
}


def threshold(p):
    for end, t in ((.16, .535), (.162, .527), (.165, .52), (.168, .51), (.17, .505)):
        if p < end:
            return t
    return .5


def phi(x):
    return -x * log(x) if x > 0 else 0.


def info(p):
    return log(2) - h(p)


def tangent(r, x):
    return -(x * log(r) + (1-x) * log(1-r))


def bump(a, b, x, y):
    """Upper error of the chord of a product of two linear functions."""
    return max((b-a) * (x-y) / 4, 0)


def fees(a, b, x, y):
    z = bump(a, b, x, y)
    r = (a*x + b*y) / 2
    return tangent(r, a*x+z), tangent(r, b*y+z)


@cache
def pin(p):
    t = pin_score(p)
    _, x, y = balance(p, t)
    return t, round(x, 9), round(y, 9)


def gate_slope(p):
    return floor(log((1-p)/p) * 1000) / 1000


def budgets(p, q, marks):
    """Endpoint upper bounds on V and lower bounds on I - V."""
    if q <= .158956:
        v = h(q) / 2
        u = v + gate_slope(q) * (p-q) / 2
        return u, v, log(2)-3*u, log(2)-3*v

    x, u, y, v = marks
    xa, xb = fees(p, q, x, u), fees(1-p, 1-q, x, u)
    ya, yb = fees(p, q, y, v), fees(1-p, 1-q, y, v)
    z = bump(1-x, 1-u, *yb)

    def saving(i, noise, first, other):
        s = (1 - (1-noise)*first) * other / 2
        entropy = phi(first/2) + phi(s) + phi(1-first/2-s)
        a = (ya[i] + (1-first)*yb[i] + z) / 2
        b = (xa[i] + xb[i]) / 2
        w = min(log(2)-tangent((p+q)/2, noise)-max(a, b), entropy-b-a)
        return floor((w-5e-10)*1e9) / 1e9

    l, r = saving(0, p, x, y), saving(1, q, u, v)
    return ceil((info(p)-l+5e-10)*1e9)/1e9, ceil((info(q)-r+5e-10)*1e9)/1e9, l, r


def width_range(p, q, limits):
    """Invert the singleton cost conservatively to propose pin widths."""
    def invert(noise, value):
        a, b = 0., .25
        for _ in range(44):
            m = (a+b)/2
            if (h(2*noise*m)+h((2-2*noise)*m))/2 < value:
                a = m
            else:
                b = m
        return a

    end = max(q, .159)
    lo = min(h(p)/2, pin(end)[0]-1e-6)
    return floor(invert(end, lo)*1e5)/1e5, ceil(invert(p, max(limits[:2]))*1e5)/1e5


def separate(p, q, t, limits, xs, ys, c=None, fraction=.6, *, agreement=None):
    """Search for a separating bid. A cap c enables the uniform rebate.

    Alternatively, agreement bounds the conditional surprise spent
    by the first reader on agreements, as used by parity_rise.py.
    """
    x0, x1 = xs
    y0, y1 = ys
    if c is not None and (min(x0, y0) <= 0 or max(x1, y1)*(2-2*p) > 1):
        return None
    xmid, ymid = (x0+x1)/2, (y0+y1)/2
    silent = round(max(.69, 1-xmid-ymid+(2-p-q)*xmid*ymid), 7)

    # Each row represents a linear form in the prices and a final constant.
    # Two scaled credits per width endpoint and one payment per width
    # and noise endpoint are auxiliary variables. Only the credits are stored.
    size = 25 if agreement is None else 28
    basis = np.eye(size)
    alpha, beta, base_x, base_y, mu = basis[:5]
    credits = basis[5:13].reshape(4, 2, size)
    payments = basis[13:21].reshape(2, 4, size)
    rebate, variation, margin, one = basis[-4:]
    k = (1+log(silent))*one - mu
    inequalities = []

    def require(expr, slack=1.5e-8):
        inequalities.append(expr - slack*one)

    def fee(rate, u):
        return rate*h(u) + phi(1-u)*one

    extra = 0.
    if c is not None:
        zeta = round(xmid+ymid+(1-fraction)*.04 if fraction else 1-silent+.045, 7)
        d = c*c/2/zeta**2
        nu = round(fraction*d, 7)
        extra = x1*y1*nu
        fund = 2*zeta*d - d*(1-silent) - nu*(x1+y1-(1-silent)) - x1*y1*(d-nu)**2/2
        require(rebate - 3*variation)
        require((fund-.6932*(2-2*p))*one - rebate)
    if agreement is None:
        require(base_x + base_y - k - (log(2-2*p)+extra)*one)
    else:
        # A quiet row pays two different prices on agreements. Even
        # conditional on agreement at most 2*y1 of the columns are marked.
        assert c is None and 0 < y1 <= .5
        z = 2*y1
        marked, plain, weight = basis[21:24]
        require(base_x + base_y - k - log(2-2*p)*one + plain)
        require(base_x + base_y - k - log(2*q)*one)
        require(-log(t)*weight - (1-z)*plain - z*marked, 0)
        require(-log(t)*weight - plain, 0)
        require(h(z)*weight - z*marked, 0)
    for base, rate in ((base_x, alpha), (base_y, beta)):
        require(fee(rate, t) - t*base)

    for e, noise in enumerate((p, q)):
        a, b = 2*noise, 2-2*noise
        offset = (limits[e+2]+1+log(silent)-silent)*one - .31*mu
        offset -= (alpha+beta)*limits[e] + margin
        if agreement is not None:
            offset -= agreement*weight
        if c is not None:
            reserve = fund - .6932*b
            require(b*alpha - 2*variation)
            require(b*beta - 2*variation)

        # The two orientations use the same constraints with the readers swapped.
        for side, widths, opp, base, rate, own in (
            (0, xs, ys, base_y, beta, alpha), (1, ys, xs, base_x, alpha, beta)
        ):
            charge = rebate - (1-side)*variation
            if c is not None:
                for y in opp:
                    require(own*h(b*y) - y*charge)
            for i, x in enumerate(widths):
                j = i+2*side
                qa, qb = credits[j]
                pay = payments[e, j]
                for g, credit in ((a, qa), (b, qb)):
                    for u in (min(x*g, t), t):
                        if x > 0:
                            required = k + log(g)*one - base
                            if agreement is not None and side == 1 and g == b:
                                required -= marked
                            require(fee(rate, u) - base*u - g*(x*required+credit))
                if x == 0:
                    for value in (qa, -qa, qb, -qb):
                        require(value, 0)
                if c is not None:
                    require(qa-qb)
                    for w in (0, noise, 1-c, 1-t):
                        credit = (1-w)*qb + max(noise-w, 0)*(qa-qb)
                        plain = credit + phi(w)*x*one - pay
                        if w <= 1-c+1e-12:
                            require(plain + own*x*phi(w))
                        packed = h(w) if w >= 1-c else phi(w)+phi(c)+phi(1-c-w)
                        require(plain + own*x*packed - charge*x*opp[1])
                else:
                    for value in (noise*qa+(1-noise)*qb, (1-noise)*qb+x*fee(own, 1-noise),
                                  t*qb+x*fee(own, t), noise*qa+(t-noise)*qb+x*fee(own, t)):
                        require(value - pay, 0 if x == 0 else 1.5e-8)

        for i, x in enumerate(xs):
            for j, y in enumerate(ys):
                available = offset + payments[e, i] + payments[e, 2+j]
                off = y*credits[i, 0] + x*credits[2+j, 0] + x*y*(k+log(a)*one)
                on = y*credits[i, 1] + x*credits[2+j, 1] + x*y*(k+log(b)*one)
                if c is not None:
                    require(available - 2*variation*x*y)
                    require(available - a*off - 2*variation*x*y)
                    require(available - b*on + rebate*x*y)
                    require(available - b*on + (reserve*one-2*variation)*x*y)
                else:
                    require(available)
                    require(available - a*off)
                    require(available - b*on)

    # Fix the variation to zero for the uniform rebate. Maximize the
    # smallest margin so there is room for rounding the proposed prices.
    matrix = np.asarray(inequalities)
    free = (None, None)
    bounds = [(0, 5), (0, 5), free, free, (0, 5)] + [free]*16
    if agreement is not None:
        bounds += [(0, None), (0, None), (0, 6)]
    bounds += [(0, None) if c is not None else (0, 0), (0, 0), free]
    solution = linprog(-margin[:-1], -matrix[:, :-1], matrix[:, -1], bounds=bounds,
                       options={"primal_feasibility_tolerance": 1e-9,
                                "dual_feasibility_tolerance": 1e-9})
    if not solution.success or -solution.fun < 1.5e-7:
        return None
    v = solution.x
    quote = [silent, v[4], v[0], v[2], v[1], v[3], *v[5:13]]
    if c is not None:
        quote.extend((c, zeta, nu, v[-3]))
    # Round the multiplier up to keep both cross-entropy comparisons
    # valid after the other prices have been rounded to nine decimals.
    if agreement is not None:
        quote.extend((v[23]+1e-6 if v[23] > 0 else 0, v[22], v[21]))
    kind = "cell" if agreement is not None else ("extra" if c is not None else "far")
    return [kind] + [round(float(z), 9) for z in quote]


class Range:
    """Floating-point estimates for choosing contact leaves, without directed rounding."""

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi

    def __add__(self, other):
        if isinstance(other, Range):
            return Range(self.lo + other.lo, self.hi + other.hi)
        return Range(self.lo + other, self.hi + other)

    __radd__ = __add__

    def __neg__(self):
        return Range(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Range):
            return Range(self.lo*other, self.hi*other) if other >= 0 else -self * (-other)
        products = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Range(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, Range):
            return self * Range(1/other.hi, 1/other.lo)
        return self * (1/other)

    def square(self):
        lo = 0 if self.lo <= 0 <= self.hi else min(self.lo**2, self.hi**2)
        return Range(lo, max(self.lo**2, self.hi**2))


def ln(r):
    return Range(log(r.lo), log(r.hi))


def contact(p, q, t, widths, xs, ys, c, zeta, nu):
    """Forecast the signs of the tests in ParityFlagContactTest."""
    x, y, u, noise = Range(*xs), Range(*ys), Range(*widths), Range(p, q)
    a, b, k = 2*noise, 2-2*noise, 1-2*noise
    if b.hi*max(x.hi, y.hi) >= min(1-c, 1-t):
        return False
    common = Range(info(q), info(p))
    convex = Range(*(r*log(r)-r+1 for r in (b.lo, b.hi)))

    # Separate the common channel information from both marginal gains.
    def remainder(r):
        return Range(1, 1/(1-r.hi)) * r.square() / 2

    def correction(v, w):
        z = w - k*v/(1-b*v)
        return (-convex*v + k.square()*w - b*k*v*w + noise*remainder(a*w)
                + b*(.5-v)*remainder(b*w) - (1-b*v)*Range(0, 1)*z.square()/2/(1-w.hi))

    def adj(v):
        return v*(1+k.square()) + noise*remainder(a*v) + (1-noise)*remainder(b*v)

    def residual(v):
        return 1 - v/2 - Range(0, .5)*v.square()

    def relative(v):
        return residual(b*v) - ln(b) + common + adj(v)

    first = correction(u, y)
    other = correction(y, x)
    slope_y = -ln(y) - common - adj(y)
    slope_x = -ln(x) - common - adj(x)
    gain = Range(h(b.lo*y.lo), h(b.hi*y.hi))
    slope_b = b*ln((1-b*y)/(b*y))
    alpha = (common+first)/(slope_y-u*slope_b)
    beta = (common+other+alpha*gain)/slope_x
    if alpha.lo <= 0 or beta.lo <= 0:
        return False

    # Difference of the two rebate rates, then the three intersection tests.
    diff = other-first + alpha*(-ln(1-b*y)+(y-u)*slope_b)
    gap = max((diff+beta*relative(x)-alpha*relative(y)).hi, 0) + 2e-9
    tau = common + other + alpha*gain + beta*relative(x)
    silent = Range(1-x.hi-y.hi+b.lo*x.hi*y.hi, 1-x.lo-y.lo+b.hi*x.lo*y.lo)
    tangent_price = 1+ln(silent)
    d = c*c/2/zeta**2
    reserve = ((2*zeta-(1-silent.lo))*d - b.hi*.6932 - x.hi*y.hi*(d-nu)**2/2
               - nu*b.hi*x.hi*y.hi)
    net = b.lo*(residual(b*x).lo + residual(b*y).lo - tangent_price.hi - log(b.hi))
    err_x, err_y = b.hi**3*x.hi**2/2, b.hi**3*y.hi**2/2
    contrast = (2*k*(k.square()/6-b*x*y) - err_x - err_y
                + alpha*(2*k*(k.square()/6-y)-err_y) + (2*k-a)*common
                + 2*k*(first + alpha*(u*slope_b+common+adj(y)))
                - a*(other + alpha*gain + beta*(residual(a*x)-ln(a)+common+adj(x))))

    def clearance(v, w, rate, opp, marginal):
        def price(g):
            return (residual(g*v) + marginal + opp*(adj(v)+common+residual(g*v)-ln(g))
                    - tangent_price - ln(g)).hi

        off, on = price(a), price(b)
        full = h(b.hi*w.hi)
        partial = -(1+rate.lo)*log(q)-off
        third = min(phi(max(0, 1-c-p)), phi(max(0, 1-c-q)))
        tests = [partial, off-on, p*partial+(rate*(phi(c)+third-full)).lo]
        for s in (1-c, 1-t):
            loss = off*min(s, q) + on*max(s-q, 0)
            if s == 1-c:
                tests.append(phi(s)*(1+rate.lo)-loss)
            tests.append(phi(s)+min(rate.lo*(h(s)-full), rate.hi*(h(s)-full))-loss)
        return min(tests)

    def base(v, rate):
        z = v.hi*b.hi
        return (phi(1-t)-phi(1-z)+rate.lo*(h(t)-h(z)))/(t-z)

    return min(b.lo*min(alpha.lo, beta.lo) - 2*b.hi*gap,
               b.lo*tau.lo - 3*b.hi*gap, net - 2*b.hi*gap, contrast.lo - 2*b.hi*gap,
               reserve - b.hi*(tau.hi+2*gap),
               clearance(x, y, alpha, beta, common+other+alpha*gain),
               clearance(y, x, beta, alpha, common+first+alpha*u*slope_b),
               base(x, beta)+base(y, alpha)-tangent_price.hi-log(b.hi)-nu*x.hi*y.hi) >= 2e-6


def propose(p, q):
    t = threshold(p)
    _, x, y = pin(p)
    _, u, v = pin(q)
    marks = (x, u, y, v)
    limits = budgets(p, q, marks)
    widths = width_range(p, q, limits)

    def leaf(xs, ys):
        x0, x1 = xs
        y0, y1 = ys
        if max(x1, y1) <= .13 and min(x0, y0) >= .005:
            zeta = round(x1+y1-(2-2*q)*x1*y1+.045, 7)
            for c in ((.8,) if p >= .19 else (.8, .81, .79)):
                for nu in ((0.,) if p >= .19 else (0., 1.6, 3.)):
                    if all(contact(p, q, t, widths, a, b, c, zeta, nu)
                           for a, b in ((xs, ys), (ys, xs))):
                        return ["near", c, zeta, nu]
        bid = separate(p, q, t, limits, xs, ys)
        if bid:
            return bid
        if (p < .19 and max(x1, y1) < .16 and min(x0, y0) > 0
                and max(x1-x0, y1-y0) < .055):
            for c, fraction in ((.8, .62), (.8, 1), (.8, 0), (.81, .6), (.81, .3),
                                (.79, .8), (.78, .65)):
                bid = separate(p, q, t, limits, xs, ys, c, fraction)
                if bid:
                    return bid
        return None

    counts = Counter()

    def split(xs, ys, depth):
        result = leaf(xs, ys)
        if result:
            counts[result[0]] += 1
            return result
        if depth >= 12:
            raise ValueError(f"No price found for [{p},{q}] x {xs} x {ys}")
        x0, x1 = xs
        y0, y1 = ys
        a, b = (x0+x1)/2, (y0+y1)/2
        if xs == ys:
            lo, hi = (x0, a), (a, x1)
            return ["square", a, split(lo, lo, depth+1), split(hi, lo, depth+1),
                    split(hi, hi, depth+1)]
        if x1-x0 >= y1-y0:
            return ["rows", a, split((x0, a), ys, depth+.5), split((a, x1), ys, depth+.5)]
        return ["cols", b, split(xs, (y0, b), depth+.5), split(xs, (b, y1), depth+.5)]

    tree = split((0, .5), (0, .5), 0)
    return limits, marks, widths, tree, counts


def number(value):
    return f"{value:.12f}".rstrip("0").rstrip(".") if value else "0"


def suffix(p):
    return number(p)[2:].ljust(3, "0")


def csv(values):
    return ",".join(map(number, values))


def pair(values):
    return "⟨" + csv(values) + "⟩"


def render_tree(tree, depth=2):
    kind, *v = tree
    indent = " "*depth
    if kind == "near":
        return indent + "(.near " + " ".join(map(number, v)) + ")"
    if kind in ("far", "extra", "cell"):
        line = "\n" + indent + "    "
        first = "⟨" + csv(v[:2]) + "," + pair(v[2:4]) + "," + pair(v[4:6]) + ","
        if depth+len(first)+(6 if kind == "far" else 9) > 100:
            first = first.replace(",⟨", "," + line + "⟨", 1)
        a = pair(v[6:8]) + "," + pair(v[8:10]) + ","
        b = pair(v[10:12]) + "," + pair(v[12:14]) + "⟩"
        bid = first + line + a + (line if depth+len(a)+len(b) >= 88 else "") + b
        if kind == "far":
            return f"{indent}(.far {bid})"
        return f"{indent}(.{kind} ⟨{bid},{line}{csv(v[14:])}⟩)"
    children = "\n".join(render_tree(node, depth+2) for node in v[1:])
    return f"{indent}(.{kind} {number(v[0])}\n{children})"


def proof(tree, indent=8, namespace="Mosaic"):
    """Split proofs so that a single kernel reduction sees at most eight leaves."""
    kind = tree[0]
    if kind in ("near", "far", "extra", "cell"):
        return "?_", 1
    children = [proof(child, indent+2, namespace) for child in tree[2:]]
    size = sum(count for _, count in children)
    if size <= 8:
        return "?_", size
    result = namespace + ".check" + kind.title()
    for part, _ in children:
        result += " ?_" if part == "?_" else "\n" + " "*indent + f"({part})"
    return result, size


def render_part(p, q):
    limits, marks, widths, tree, counts = propose(p, q)
    n = suffix(p)
    t = number(threshold(p))
    lo, hi = map(number, widths)
    start, end = number(p), number(q)
    heading = (f"-- {start} ≤ p ≤ {end}  ·  {counts['far']} separated, "
               f"{counts['near']} contact")
    if p < .19:
        heading += f", {counts['extra']} refined"
        rule, ty = "detail", "Detail"
    else:
        rule, ty = "noExtra", "Empty"

    split, size = proof(tree)
    print(f"{start} to {end}    {size} leaves", flush=True)
    if q <= .158956:
        record = f"lowSlice {start} {end} {t} {number(gate_slope(q))}"
        premise = f"""  have val : s{n}.Valid :=
    lowSlice_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have h : boundsOK s{n} {number(marks[1])} {number(marks[3])} {lo} {hi} :="""
        conclusion = f"window {rule}_sound val"
        simp = f"s{n},lowSlice"
    else:
        record = f"⟨{start},{end},{t},{csv(limits)}⟩"
        premise = f"  have h : moving s{n} {pair(marks)} {lo} {hi} :="
        conclusion = f"moving {rule}_sound _"
        simp = f"s{n}"

    option = ""
    if size >= 65:
        option = ("set_option maxHeartbeats 1500000 in\n"
                  f"-- The kernel checks all {size} leaves of this subdivision.\n")
    check = "    by decide +kernel"
    if size > 8:
        check = f"    by\n      unfold g{n}\n      refine {split}\n      all_goals decide +kernel"
    return f"""{heading}
private def s{n} : Slice :=
  {record}

private def g{n} : Mosaic {ty} :=
{render_tree(tree)}

{option}private theorem part{n} : Window {start} {end} := by
{premise}
    by decide +kernel
  have k : g{n}.check {rule} s{n} {lo} {hi} 0 (1 / 2) 0 (1 / 2) :=
{check}
  have v := Mosaic.{conclusion} h _ k
  norm_num [{simp}] at v ⊢
  exact v"""


def render(key):
    edges = BANDS[key]
    start, end = number(edges[0]), number(edges[-1])
    module = "FlagDetail" if edges[0] < .19 else "FlagMosaic"
    segments = list(zip(edges, edges[1:]))
    content = "\n\n".join(render_part(p, q) for p, q in segments)
    steps = "\n".join(f"    Window {number(p)} {number(q)} := part{suffix(p)}"
                      for p, q in segments)
    return f"""/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Parity{module}

/-!
# Verified parity prices from {start} to {end}

Each tree gives rational data for a closed noise interval. The Lean
kernel checks every leaf and the rational bounds on the first flag width.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Check
open Real Set Rati.Learning

set_option maxRecDepth 8192
-- Keep the rational reductions for distinct noise intervals sequential.
set_option Elab.async false

{content}

theorem band{key} : Window {start} {end} :=
  calc
{steps}

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Check
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--band", choices=list(BANDS), help="only process this band")
    parser.add_argument("--output", type=Path, help="write new files here instead of comparing")
    args = parser.parse_args()
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
    for key in ([args.band] if args.band else BANDS):
        name = f"ParityFlagBand{key}.lean"
        source = render(key)
        if args.output:
            with (args.output / name).open("x", encoding="utf-8") as f:
                f.write(source)
            print("Wrote", args.output / name)
        elif source == (ROOT / "Rati" / "Condensation" / name).read_text(encoding="utf-8"):
            print("Matched", name)
        else:
            raise SystemExit(f"Different proposals for {name}. Inspect with --output DIR.")


if __name__ == "__main__":
    main()
