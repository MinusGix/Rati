# Prediction rates with arbitrary panels

Suppose a new person's signal $x\in[-1,1]$ has law $\mu$. Choose
one of two predictions. The losses for predicting $+1$ and $-1$
are $c(x-1)^2$ and $(x+1)^2$, respectively. Learn from independent
previous people with the same signal law, using [their retained
records](SLT_RETAINED_PANELS.md). Let $R_n(c)$ be the supremum
over priors on $\mu$ of the expected regret of the Bayes action
at horizon $n$. A prior in the supremum can change with $n$.

Write $M_k(\mu)=\int x^k\,d\mu$ and
$\omega_k=\omega_n(M_k)$. The [finite-panel modulus](SLT_PANEL_RATES.md)
$\omega_n(g)$ is the largest discrepancy in $g$ between two
populations whose one-person record laws have total triangular
discrimination $D_n\le1$, summed over people.

## Two sources of uncertainty

Let $\delta=|c-1|$. For every $1/2\le c\le2$ and every design,
[PredictionBounds](../RatiSLTExamples/PredictionBounds.lean) proves

$$
U_n(c)=2(1+c)\,\omega_1+\delta\,\omega_2,
\qquad U_n(c)/96\le R_n(c)\le U_n(c).
$$

The constants are bounds. In particular $R_n(c_n)=\Theta(U_n(c_n))$
even if the prices oscillate in this interval. The counts of
people and signs per person may vary with the panel. Neither
vanishing mismatch nor any specific rate of decay is required.

The [price tolerance and equal-action theorems](SLT_EQUAL_ACTIONS.md)
use this bound to compare sampling one person twice with sampling
two people once each.

For costs outside this range, [opposed decisions](SLT_BINARY_RATES.md)
give an alternative bound with absolute constants.
For designs attaining the moment bounds with bounded information
per person, [a uniform formula](SLT_UNIFORM_PRICES.md) covers all
positive prices.
At [equal and opposite stakes](SLT_BALANCED_MARGIN.md), the
constants are sharp and apply to every sequence of prices.
[Relative regret](SLT_RELATIVE.md) compares the result to deciding
without any data.

* With **one sign per person**, $\omega_2=1$ at every horizon.
  The population concentrated at zero and the equal mixture
  at the two endpoints induce identical records and differ by
  one in second moment. The [one-sign bounds](../RatiSLT/SingleModulus.lean)
  also control the sum of squared differences of mean responses
  $\int\tanh(d_i x)\,d\mu$ for any pair with $D_n\le1$.
* With longer records, the second moment can become learnable.
  Its contribution to regret falls with its own uncertainty,
  multiplied by the asymmetry in costs. The effects of additional
  information and changing the loss can therefore be separated.

The stronger one-sign conclusion is

$$
\frac{\delta+\omega_1}{24}\le R_n(c)
\le \frac{\delta}{4}+2(1+c)\,\omega_1 .
$$

In particular, if $c_n\to1$ through unequal prices and
$\omega_1=o(|c_n-1|)$, then $R_n(c_n)/|c_n-1|\to1/4$.
This uses the [exact hidden-spread lower bound](SLT_PREDICTION.md).
For explicit estimates of $\omega_1$ from the mismatches, see
[the sampling calculation](SLT_MOVING_COST.md).

## Why cancellation does not improve the rate

The payoff difference is
$G_c(\mu)=2(1+c)M_1(\mu)-(c-1)(1+M_2(\mu))$.
[Reflecting both populations](../RatiSLT/ReflectedModulus.lean)
changes the sign of the difference in means and preserves the
difference in second moments. This just permutes all the signs
in each record by flipping them. Thus $D_n$ is unchanged.
One of the original and reflected pairs makes both contributions
point the same way. [The exact identity](../RatiSLTExamples/PredictionModulus.lean)
for $c>0$ is

$$
\omega_n(G_c)=\max_{D_n(\mu,\nu)\le1}
\left(2(1+c)|M_1(\mu)-M_1(\nu)|+
\delta|M_2(\mu)-M_2(\nu)|\right).
$$

This uses **one pair**. Maximizing the terms independently
bounds the result from above by $U_n(c)$ and from below by
$U_n(c)/2$.

## Why the decision can be as hard as estimating the gap

The payoff gap ranges from $-4c$ to $4$. Mix each member of a
maximizing pair with the same background, retaining a third of
the original population. For $1/2\le c\le2$, the intermediate
value theorem lets us [choose that background](../Rati/Learning/BinaryModulus.lean)
to center the gaps at $\pm\omega_n(G_c)/6$. The new populations
are still close. Their history laws have overlap at least a
quarter. Their equal-weight prior forces regret at least
$\omega_n(G_c)/48$ for any rule by [BinaryRisk](../RatiSLT/BinaryRisk.lean).
Conversely estimating the gap to expected absolute error
$\omega_n(G_c)$ suffices for regret at most this large.
The [fixed-menu theorem](SLT_MENU_RATES.md) handles more than two
actions with constants depending on the menu.
