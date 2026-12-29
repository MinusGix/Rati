# When does learning remove the risk of deciding without data?

Consider [sign prediction](SLT_PREDICTION.md) with losses
$c(x-1)^2$ and $(x+1)^2$ at signal $x\in[-1,1]$. Let $R_n(c)$
be worst Bayes regret after $n$ panels. Suppose $c>0$.

## The price of starting without information

[Exactly at horizon zero](../RatiSLTExamples/PredictionBaseline.lean),

$$
R_0(c)=\frac{4c}{1+c}.
$$

Always predicting $+1$ already incurs at most $4c$ regret.
Choosing $+1$ with probability $1/(1+c)$ improves this to the
displayed value. The two endpoint populations force that much
on average under a prior with mass $c/(1+c)$ on the high
endpoint and $1/(1+c)$ on the low endpoint.
[BinaryBaseline](../RatiSLT/BinaryBaseline.lean) proves the
corresponding rule for any gap in $[-a,b]$, with baseline
$ab/(a+b)$ when the extremes are attained and indistinguishable.
The [sharp upper constant](SLT_BALANCED_MARGIN.md#extreme-prices-give-the-upper-constant)
for the balanced margin follows by letting the price grow here.

If $c_n\to0$, then $R_n(c_n)\to0$ for **every** design, even
one with zero people. To ask how much the data have helped,
use the ratio

$$
\rho_n(c)=R_n(c)/R_0(c) \in [0,1].
$$

This normalizes worst Bayes regrets. The worst prior can differ
between the two horizons. The ratio does not describe the value
of information for a fixed individual prior.

## One sign from each person

Write $q(c)=|c-1|/(1+c)$ for normalized price imbalance, and
let $\omega_1$ be the [finite-sample uncertainty](SLT_PANEL_RATES.md)
of the population mean. For every strictly positive price,
including arbitrarily small and large prices,
[PredictionRelative](../RatiSLTExamples/PredictionRelative.lean) gives

$$
\frac{q(c)+\omega_1}{54}\le \rho_n(c)\le 6(q(c)+\omega_1).
$$

In particular, for eventually positive mismatches $d_i\to0$
and eventually positive prices $c_n$,

$$
\rho_n(c_n)\to0
\quad\Longleftrightarrow\quad
c_n\to1\quad\text{and}\quad
\sum_{i<n}N_i d_i^2\to\infty .
$$

No convergence of prices is assumed in the forward implication.
Even at equal prices, [the whole budget trajectory](SLT_EQUAL_BUDGET.md)
does not determine how quickly learning occurs.
The [hidden second moment](../RatiSLTExamples/PredictionImbalance.lean)
gives the explicit lower bound

$$
\rho_n(c)\ \ge\ \frac{q(c)}{(4-q(c))(1+q(c))}\ \ge\ q(c)/6.
$$

For example, as $c_n\to0$ this lower bound tends to $1/6$
regardless of the number of people. It is a lower bound on
the retained fraction, and need not be sharp. When prices
are close to equality, [the absolute regret bounds](SLT_PREDICTION_RATES.md)
give sharper constants.

## Any number of signs per person

For [power-law designs with at least two signs](SLT_UNIFORM_PRICES.md)
the fraction has an explicit rate at all positive prices, even
when the prices oscillate or diverge.
The [two limiting cases](SLT_VALUE_LIMITS.md) give separate tests
for saving almost all or almost none of the original risk.

For arbitrary record lengths the right test uses the
[stakes on opposite sides of the decision](SLT_BINARY_RATES.md).
Use gap $g_n=2(1+c_n)M_1-(c_n-1)(1+M_2)$ and scale
$b_n=4c_n/(1+c_n)$. Relative regret tends to zero exactly
when the data uniformly separate all opposed pairs with stakes
at least $\varepsilon b_n$, for every fixed $\varepsilon>0$.
This holds for irregular mismatch schedules and oscillating prices.
