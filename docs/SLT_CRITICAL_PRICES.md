# Matched prices at critical decay

For a demonstrator with discount mismatch $d_j=1/\sqrt j$, almost
every record contains prefixes on which the two learners disagree
on **more than 99% of decisions**, even when they agree on almost
all incoming information. The figure can be as close to 100% as
desired. The sign of the first omitted term in a price expansion
determines which learner deploys alone.

## One record, three fractions

Use [the adaptive experiment](SLT_ANYTIME.md) at zero signal and
$t_i=2+\sum_{j=1}^i1/j$. Set $\ell_i=\log t_i$ and
$g(z)=2\,\mathbb E\log|z+N|$ for a standard normal $N$. Fix $a>0$
with $b=g(a)\ne 0$. Compare the direct and latent posterior means
of $x^2$ to the [matched prices](SLT_ALIGNMENT.md)

$$
\frac{1+a^2}{t_i},\qquad
\frac{1}{\ell_i}+\frac{b}{\ell_i^2}.
$$

Deploy when the posterior cost is strictly below its price. On one
event of probability one [`critical_prices`](../RatiSLTExamples/CriticalPrices.lean)
gives the following for all such $a$.

| Weight after action $i$ | Event | Subsequential limits of the fraction |
|---|---|---|
| $\log t_{i+1}-\log t_i$ | Disagreement or either tie | $\{0\}$ |
| $t_{i+1}-t_i$ | Disagreement or either tie | $\{0\}$ |
| $1$ | Direct deploys, latent strictly prefers safety | $[0,1]$ |

The reverse disagreement is eventually impossible even counting
ties in its favor. For smaller exponents $0\le\alpha<1/2$ in
$d_j=j^{-\alpha}$, [ordinary disagreement also vanishes](SLT_ALIGNMENT.md)
at these prices.

For instance take $b=-\gamma$, where $\gamma$ is Euler's constant.
This gives the first two terms of the [mean latent risk](SLT_LATENT_PRICE.md).
[`critical_mean`](../RatiSLTExamples/CriticalPrices.lean) finds a
corresponding positive $a$. The latent learner deploys between
62.4754% and 62.4755% of the time with logarithmic weights, eventually.
Direct deployment alone has every subsequential frequency by count.
Add $\gamma^2/\ell_i^3$ to the latent price and **latent deployment
alone** has every subsequential frequency instead.

## Truncation at any finite order

The natural transformation of a positive latent cost $y$ is
$I_t(y)=\log t-1/y$. This is increasing in $y$. For a growing
bounded probe plan, put $Z_i=\sum_{j\le i}d_j a_j/\sqrt{t_i}$
with actions $a_j\in\{-1,1\}$. Almost surely, for every $q<1$,
the [direct](../RatiSLT/DirectAccuracy.lean) and
[inverse latent](../RatiSLT/InversePrice.lean) costs obey

$$
t_iD_i=1+Z_i^2+o(t_i^{-q}),\qquad
I_{t_i}(L_i)=g(Z_i)+o(t_i^{-q}).
$$

The inverse of $b$ on the positive range is $1/(\log t-b)$.
Keeping terms through $k$ gives the price
$y_k=\ell^{-1}\sum_{j=0}^k(b/\ell)^j$, with $\ell=\log t$.
The [exact remainder](../RatiSLT/PriceSeries.lean) gives

$$
\ell^k(b-I_t(y_k))=\frac{b^{k+1}}{\ell\,y_k}\longrightarrow b^{k+1}.
$$

If $b^{k+1}>0$, direct deployment alone recurs in every proportion.
If $b^{k+1}<0$, latent deployment alone does. In both cases the
opposite strict disagreement eventually disappears, even allowing
ties. [`critical_series`](../RatiSLTExamples/CriticalPrices.lean)
works simultaneously for every finite $k$ and every $a>0$.
When $b=0$ the entire remainder vanishes. The argument for
disagreement requires a nonzero remainder.
The [reciprocal price theorem](SLT_RECIPROCAL.md) resolves the
zero remainder case and gives vanishing disagreement by count at
every positive cutoff with the exact reciprocal.

## Why a small price gap matters

1. For any fixed amount $C$ of additional information, the raw
   score changes by at most $\log t$ on every sufficiently late
   [interval of that length](../RatiSLT/ProbeIntervals.lean).
   Restrict bets using the parent clock and apply a time-uniform
   bound on a countable sequence of overlapping intervals.
2. For $0<q<1/2$ the standardized score then
   [moves by at most](../Rati/Learning/SlowScore.lean) $t^{-q}$.
   Recurrence above and below the target forces arbitrarily late
   [runs](../Rati/Learning/NarrowRuns.lean) with $1\le t^q(a-Z)\le5$
   throughout the next $C$ units of information, and likewise
   with the sign reversed.
3. The [price comparison](../RatiSLT/NarrowPrices.lean) uses
   $|g(z)-g(a)|\le |z^2-a^2|$. At distance between one and five
   units on this scale, the direct decision is strict. A gap in
   inverse price larger than every constant times $t^{-q}$ makes
   the latent learner choose the opposite action on one of the two
   runs. [`SlowPath.dwell_below` and `dwell_above`](../RatiSLT/PriceRuns.lean)
   also allow general positive prices with this gap.
4. At critical decay, for every integer $K\ge1$ the gain
   $t_{Ki}-t_i$ stays bounded. The run can therefore fill $[i,Ki)$,
   at least $1-1/K$ of the first $Ki$ counts. Runs without the
   reversal also recur. [Vanishing jumps](../Rati/Learning/FractionPath.lean)
   give every intermediate limit. The [bounded gain condition](../Rati/Learning/NarrowRuns.lean)
   suffices even if the probes depend on previous actions.
