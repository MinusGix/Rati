# How fast can a vanishing mismatch reveal a population moment?

Suppose one new person arrives per period, gives two signs, and
the mismatch in period $i$ is $(i+1)^{-1/8}$. Keep every record.
How small can the worst-case root mean squared error be?

| Moment of the signal distribution | Optimal error up to constants |
| --- | --- |
| First | $n^{-3/8}$ |
| Second | $n^{-1/4}$ |
| Third | $n^{-1/8}$ |
| Fourth | $1/\sqrt{\log n}$ |
| Fifth and higher | Bounded away from zero |

One sign per person gives the same rates for the odd moments.
It leaves **every** positive even moment hidden.

The [equal-action comparison](SLT_EQUAL_ACTIONS.md) uses these
rates to decide when to measure two signs from the same person.
For [polynomial decisions](SLT_POLYNOMIAL_RATES.md), weight each
coefficient difference by the corresponding moment error.

## The power-law theorem

As in the [retained-panel model](SLT_RETAINED_PANELS.md), each
person draws a signal $x\in[-1,1]$ independently from an unknown
population $\mu$. Conditional on $x$ their signs are independent
with mean $\tanh(d_i x)$. We want $M_k(\mu)=\int x^k\,d\mu(x)$,
where $k$ is a positive integer.

The [theorem](../RatiSLTExamples/PowerRates.lean) allows
$|d_i|=(i+1)^{-\alpha}$ with $\alpha>0$. The number of people
$N_i$ is nondecreasing and within constant factors of
$(i+1)^\beta$, with $\beta\ge0$. The record lengths $m_i$ are
bounded above. Require at least one action per record for odd $k$
and at least two for even $k$. Put $\gamma=1+\beta-2\alpha k$.

| Condition | Minimax mean squared error |
| --- | --- |
| $\gamma>0$ | $\Theta(n^{-\gamma})$ |
| $\gamma=0$ | $\Theta(1/\log n)$ |
| $\gamma<0$ | $\Theta(1)$ |

The same orders hold for the worst integrated squared error of
the posterior mean by the [finite-panel comparison](SLT_PANEL_RATES.md).
The worst prior may depend on the horizon. The constants may depend
on the order and design. There is no uniform claim as $\alpha$
approaches zero.

## What the information budget can guarantee

Write $w_k=1$ for odd $k$ and $w_k=2$ for even $k$. Define

$$
B_{k,n}=\sum_{i<n,\ m_i\ge w_k}
   N_i\min\{1,m_i d_i^2\}^k,\qquad
\tau_{k,n}=(1+B_{k,n})^{-1/2}.
$$

* **Every schedule** satisfies $\omega_n(M_k)\ge c_k\tau_{k,n}$
  for a positive constant depending only on $k$. This
  [lower bound](../RatiSLT/OrderFloor.lean) permits unbounded
  lengths, empty panels, and any real mismatches.
* **Power-law panels** as above satisfy the reverse inequality
  up to a constant at every horizon. The [budget comparison](../RatiSLTExamples/PowerTotals.lean)
  reduces $B_{k,n}$ to a sum of powers with exponent $\gamma-1$.
  [Irregular designs](SLT_MATCHED_PANELS.md) can miss this rate
  by arbitrarily large factors.

Here $\omega_n$ is the largest gap between two populations whose
total triangular discrimination is at most one. Its square gives
minimax squared error within constant factors.

## Why several scales help

Take the expected product of the first $w_k$ signs of a person's
record. Its population average is
$A(z)=\int\tanh(zx)^{w_k}\,d\mu(x)$. The coefficient of $z^k$
is a nonzero multiple of $M_k$. Other moments can mask a change
in this coefficient if we only measure the response at one scale.

Choose an integer $q>k$ so that $2\alpha q>1+\beta$. Evaluate
the Taylor polynomial through degree $q-1$ at the $q$ multiples
$v_j z$ with $v_j=j^{-\alpha}$, $1\le j\le q$. For two populations,
[interpolation](../RatiSLT/InterpolatedMoment.lean) gives

$$
z^{2k}|\Delta M_k|^2
\le C\left(z^{2q}+\sum_{j=1}^q|\Delta A(v_jz)|^2\right).
$$

In one-based indexing, the required observations for base period
$i$ occur at times $i,2i,\ldots,qi$. Use the first $\lfloor n/q\rfloor$
base periods. For each fixed multiplier, a period gets used at most
once. Different multipliers may reuse a period. Summing the squared
gaps costs at most $2q$ times the total discrimination. The weighted
Taylor errors are summable, and the base periods account for a fixed
fraction of the budget up to an additive constant. This proves
[scale coverage](../RatiSLT/ScaleCoverage.lean) and the upper bound.

For the lower bound, the same Vandermonde matrix yields a signed
perturbation of total mass zero that changes just the chosen moment
through any prescribed finite degree. Realize it by [two populations
on the same nodes](../RatiSLT/IsolatedMoment.lean). For even orders,
symmetrize both to hide the change from every single sign.
[Matching lower moments](../RatiSLT/MatchedContrast.lean) bounds
discrimination by a constant times the budget. Mixing both
populations toward their midpoint then reduces discrimination
quadratically while shrinking the moment gap linearly.
