# Spend two actions on one person or two?

In each period take **one pair** of signs from one person, or take
**two singles** from independent people. Both designs use two
actions at the same known mismatch $d_i=(i+1)^{-\alpha}$ with
$\alpha>0$. We retain the history. Predict a fresh person's
signal $x\in[-1,1]$ by $+1$ or $-1$ with losses $c_n(x-1)^2$ and
$(x+1)^2$. Write $R_n$ for [worst prior Bayes regret](SLT_PREDICTION_RATES.md)
relative to knowing the signal distribution.

The [equal-action comparison](../RatiSLTExamples/EqualActions.lean)
holds whenever the prices $c_n$ eventually lie in $[1/2,2]$.
Let $\delta_n=|c_n-1|$. Then

$$
\frac{R_n^{\rm pair}(c_n)}{R_n^{\rm split}(c_n)}\longrightarrow0
\quad\Longleftrightarrow\quad
\alpha\le\frac14
\quad\text{and}\quad
\delta_n n^{1/2-\alpha}\longrightarrow\infty.
$$

* At equal prices, the two designs have the same regret rate.
* At any fixed unequal price in the interval, pairing wins by a
  diverging factor exactly up to and including $\alpha=1/4$.
* Prices can approach equality and still give this separation.
  At $\alpha=1/4$ take $\delta_n=n^{-1/4}\sqrt{\log n}$ for large
  $n$. Paired regret has order $n^{-1/4}$, the same as at equal
  prices. Split regret is larger by order $\sqrt{\log n}$.

The reason is the dependence within a pair. Conditional on a
person's signal $x$, signs are independent of mean $\tanh(d_i x)$.
A pair's product has conditional mean $\tanh^2(d_i x)$, so it
reveals information about spread. Two independent people supply
no such measurement. The price imbalance is the coefficient of
the second moment in the payoff difference, up to sign.

## A price tolerance for any design

Let $\omega_{1,n}$ and $\omega_{2,n}$ denote [uncertainty](SLT_PANEL_RATES.md)
in the first and second moments. At every finite horizon both are
positive. Set $T_n=\omega_{1,n}/\omega_{2,n}$. The
[tolerance theorem](../RatiSLTExamples/PriceTolerance.lean) says

$$
R_n(c_n)=\Theta(R_n(1))\iff\delta_n=O(T_n),\qquad
\frac{R_n(1)}{R_n(c_n)}\to0\iff\frac{\delta_n}{T_n}\to\infty.
$$

These two comparisons allow oscillatory prices. There can also
be sequences satisfying neither condition. No decay assumption
on the design is needed for this theorem.

## Growing panels

Use the [power-law setup](SLT_MOMENT_RATES.md) with nondecreasing
headcounts of order $(i+1)^\beta$, $\beta\ge0$. For each positive
moment order $k$, put $\gamma_k=1+\beta-2k\alpha$. Let $t_k$ be
$n^{-\gamma_k/2}$ when $\gamma_k>0$, $1/\sqrt{\log n}$ at equality,
and $1$ when $\gamma_k<0$.

| Record length | [Regret rate](../RatiSLTExamples/PowerPrediction.lean) | [Price tolerance](../RatiSLTExamples/PowerTolerance.lean) up to constants |
| --- | --- | --- |
| One | $\Theta(t_1+\delta_n)$ | $t_1$ |
| Two or more, bounded above | $\Theta(t_1+\delta_n t_2)$ | $t_1/t_2$ |

For paired records, the tolerance simplifies to $n^{-\alpha}$ if
$4\alpha<1+\beta$. The headcount exponent cancels. At the
boundary, multiply by $\sqrt{\log n}$. Above it, the tolerance
is of order $t_1$. A bounded number of [additional signs](../RatiSLTExamples/SecondSign.lean)
beyond the second can only change constants under these assumptions.

When $4\alpha\le1+\beta$, the explicit [matched price](../RatiSLTExamples/MatchedPrice.lean)
$c_n=1+t_1/t_2$ tends to one. It preserves the equal-price rate
for paired records, and the paired-to-single regret ratio is
$\Theta(t_2)$. This matches the boundary example above.

All rates compare worst integrated regret, allowing the prior
to depend on the horizon. They give no ranking by exact constants
when the orders coincide.
