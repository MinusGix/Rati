# How much regret can a finite menu force?

For each action $a$ in a fixed nonempty menu, write $u_a(\mu)$
for its expected payoff in population $\mu$. Payoffs are continuous
and affine in the population. Regret is the difference between the
best payoff at the true population and the payoff of the chosen
action. Use the [independent panel experiment](SLT_PANEL_RATES.md)
at any horizon $n$, with arbitrary numbers of people, record lengths
and discount mismatches.

Merge actions that give identical payoffs everywhere. Call an
action **essential** if somewhere it strictly beats every other
remaining action. Compute

$$
\Gamma_n=\max_{a,b\ \mathrm{essential}}\ \omega_n(u_a-u_b),
\qquad
\omega_n(g)=\max_{D_n(\mu,\nu)\le 1}\{g(\mu)-g(\nu)\},
$$

where $D_n$ sums triangular discrimination of one person's record
law over all people. Measure $R_n$ by taking the supremum over
priors of the expected regret of the Bayes action under that prior.
Let $K$ count all actions in the original menu.

## A bound for every design

[Schedule.menu_bounds](../RatiSLT/PooledMenu.lean) gives

$$
\frac{t}{16K}\,\Gamma_n \le R_n\le\sqrt K\,\Gamma_n .
$$

Here $t\in(0,1]$ depends only on the menu and the space of
populations. For each essential action choose a population where
it wins. Mixing in a fraction $t$ of **any** other population must
preserve its optimality. A suitable common fraction exists by
[compactness, affinity and finiteness](../Rati/Learning/ActionStability.lean).
The same constants work at every horizon. A changing menu may
require a separate uniform bound on $t$.
For [polynomial payoffs](SLT_POLYNOMIAL_RATES.md), one can read
the rate directly from essential coefficient differences.
For [sign prediction](SLT_PREDICTION_RATES.md), centering a pair of
populations about the tie gives explicit constants for a range of
prices.
For [any binary decision](SLT_BINARY_RATES.md) comparing just
opposed pairs removes the dependence on the menu.
Taking [equal and opposite stakes](SLT_BALANCED_MARGIN.md)
gives sharp bounds in terms of a single margin.

Both bounds say more.

* **One rule works under every truth.** Fix an essential reference
  action and use [additive estimates](../Rati/Learning/MenuEstimator.lean)
  of each essential payoff relative to it. Choose an action with
  largest estimate. Some essential action is optimal at each truth,
  even in a tie. The square of regret is at most twice the sum of
  squared estimation errors. Each expected squared error is at
  most $\Gamma_n^2/2$. This proves the upper bound with a deterministic
  rule, including when all estimates use the same observations.
* **Two truths suffice for the lower bound.** For each design there
  is a pair such that every rule incurs at least the displayed
  lower bound on average under their equal-weight prior. The
  pair can depend on the design. See [MenuRisk](../RatiSLT/MenuRisk.lean).
  This also bounds the minimax regret of deterministic rules.

## Why a large gap discrepancy forces a decision error

A pair attaining a large payoff discrepancy might have the same
best action at both truths. To handle this, take the maximum
$H$ over all close pairs of their minimum **sum** of regrets for
a shared action. For any close pair $\mu,\nu$ and any third
population $z$, the pair

$$
(1-t)z+t\mu,\qquad (1-t)z+t\nu
$$

[remains close](../Rati/Learning/PanelMixture.lean). The difference of
the two best payoffs lies within $H$ of one of the $K$ numbers
$t(u_a(\mu)-u_a(\nu))$, by choosing an action with small summed
regret. Vary $z$ continuously between the winning populations
of two essential actions. The difference of best payoffs is
continuous and [can move at most](../Rati/Math/ApproximateRange.lean)
$2KH$ inside this union of intervals. Its endpoint difference
is precisely the change in the corresponding payoff gap times
$t$. Hence [$t\Gamma_n\le 2KH$](../Rati/Learning/MenuModulus.lean).
Two close truths have full history laws with overlap at least
$1/4$. Taking a pair attaining $H$ gives the lower bound.

In particular, $\Gamma_n\to0$ has the same meaning as vanishing
worst prior regret. When discount mismatch vanishes, this is also
equivalent to [a common optimal action on every class of populations
with identical recoverable moments](SLT_ACTIONS.md). Absolute
payoffs may stay unlearnable.
