# How much value do the records retain?

Suppose the mismatch vanishes like $i^{-1/8}$. Each period
brings one person, who gives two signs. We retain both signs
and all earlier records. The two losses for predicting a new
signal $x$ are $c_n(x-1)^2$ and $(x+1)^2$.

Write $r_n=R_n(c_n)/R_0(c_n)$, where $R_n$ is the largest
integrated regret of the Bayes action over all priors on
populations. The [no-data risk](SLT_RELATIVE.md) is
$R_0(c)=4c/(1+c)$. Thus $1-r_n$ measures the fraction saved
by access to the records.

| Price | Risk left | Risk saved |
| --- | --- | --- |
| $n^{1/8}$ | Tends to zero | Tends to one |
| $n^{1/4}$ | Bounded away from both endpoints | Bounded away from both endpoints |
| $n^{1/3}$ | Tends to one | Tends to zero |

At the middle price, both columns are eventually at least
some fixed $\varepsilon>0$. The bounds leave the existence
and value of a limiting constant open. Replacing any of these
prices by its reciprocal leaves the fraction **exactly unchanged**
at every positive price, by [reflecting the population and
flipping every sign](../RatiSLTExamples/ReflectedPrice.lean).

## A test for every price path

Take the [power-law panel design](SLT_UNIFORM_PRICES.md) with
$\alpha>0$, $\beta\ge0$ and at least two signs per person.
The number of signs per person is bounded. For $k=1,2$ use
$T_{k,n}=n^{-\gamma_k/2}$ for $\gamma_k=1+\beta-2\alpha k>0$,
$1/\sqrt{\log n}$ at equality and $1$ for negative $\gamma_k$.
Calculate the uncapped expression

$$
U_n=T_{1,n}+\frac{|c_n-c_n^{-1}|}{4}T_{2,n}.
$$

The [two limits](../RatiSLTExamples/PowerValue.lean) hold for
every eventually positive price sequence.

* $r_n\to0$ if and only if $U_n\to0$.
* $r_n\to1$ if and only if $U_n\to\infty$. Equivalently,
  $\max(c_n,1/c_n) T_{2,n}\to\infty$.
* If $U_n$ stays in a compact subinterval of $(0,\infty)$,
  then $r_n$ stays in a compact subinterval of $(0,1)$.

The first equivalence also follows from the earlier rate
$r_n\asymp\min(1,U_n)$. The second requires new information
about risk close to one. The price can alternate between the
two extremes. A sequence oscillating between the regimes may
have neither limit.

For $\delta>0$ the [critical prices](../RatiSLTExamples/CriticalPrice.lean)
and [consistency thresholds](../RatiSLTExamples/PriceExponent.lean)
give the following cases.

| Price | $r_n\to0$ | Both fractions stay positive | $r_n\to1$ |
| --- | --- | --- | --- |
| $n^\delta$ | $4\alpha+2\delta<1+\beta$ | $4\alpha+2\delta=1+\beta$ | $4\alpha+2\delta>1+\beta$ |
| $(\log n)^\delta$ when $4\alpha=1+\beta$ | $\delta<1/2$ | $\delta=1/2$ | $\delta>1/2$ |

## Why the gain cannot disappear too soon

Even for arbitrary schedules and a finite horizon, the fraction
saved is strictly positive [if and only if](../RatiSLTExamples/SignValue.lean)
at least one person has supplied a sign at nonzero mismatch.
Keeping just one such sign with mismatch magnitude $d$ gives

$$
1-r_n \ge \frac{\tanh d}{(1+2d)\max(c_n,1/c_n)}.
$$

For $c\ge1$, orient that sign $z\in\{-1,1\}$ to account for
the direction of the mismatch. Choose $+1$ with probability
$(1+2d+z)/((1+2d)(1+c))$. The most costly errors happen near
the endpoints where [the sign has a predictable bias](../RatiSLT/EarlySign.lean).
The [proof of improvement](../RatiSLTExamples/SignDiscount.lean)
allows every later panel to be empty. The randomized rule gives
an upper bound on optimal Bayes regret under any prior.

When estimating the payoff gap to mean absolute error $e$,
a [second rule](../Rati/Learning/CautiousChoice.lean) gives
a complementary guarantee. If positive stakes never exceed $b$,
choose the expensive action with probability $b/(b+3e)$ when the
estimated gap is at least $-b/2-2e$, and otherwise choose the
safe action. Expected regret is at most $b-b^2/(2(b+3e))$
uniformly over the negative stakes.

Together [these rules imply](../RatiSLTExamples/RetainedValue.lean)
that eventually, simultaneously for every positive price,

$$
1-r_n\ge \frac{a}{1+\max(c_n,1/c_n)\tau_{2,n}}
$$

for a design-dependent $a>0$. Here $\tau_{2,n}$ is the
[finite-horizon spread error](SLT_MOMENT_RATES.md#what-the-information-budget-can-guarantee).
The bound assumes one informative sign and a design attaining
the first two moment bounds. This part allows records of
unbounded length.

## How the data can lose almost all their value

Suppose $c_n\to\infty$, $c_n\tau_{2,n}\to\infty$, every
record has at least two signs and per-person strength $m_i d_i^2$
is bounded. Fix $T\ge4$. For $c_n\ge4T^4$, put mass
$1-T^3/c_n$ at $+1$ in both populations. Place the rest

* at $1-1/T^2$ in the first population, and
* on the two endpoints in the second, with the same mean.

The [payoff gaps](../RatiSLTExamples/RareStakes.lean) are at
least $4-2/T$ and at most $-T$, respectively. Their means
agree, so a [record comparison](../RatiSLT/RareVariation.lean)
bounds the total variation distance of the histories by
$C_T/(c_n\tau_{2,n})$. For each fixed $T$ this goes to zero.
A prior balancing the unequal stakes forces regret at least

$$
\frac{4-2/T}{1+(4-2/T)/T}\,(1-o(1)).
$$

Now let $T\to\infty$. This [lower bound](../RatiSLTExamples/FullPriceRisk.lean)
approaches four, also the limit of the no-data risk. The
order of limits matters because $C_T$ may depend on $T$.
The worst prior can vary with the horizon.

[Holding the prior fixed](SLT_FIXED_PRICE_PRIORS.md) changes the
answer. In the opening example at the cube-root price, every
fixed prior's normalized risk tends to zero.
