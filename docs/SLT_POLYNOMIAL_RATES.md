# Which coefficients set the regret rate?

Suppose one person gives one sign in period $i$, the discount
mismatch is $(i+1)^{-1/8}$, and we keep all the records. Choose
between the two payoffs

$$
x^8+x^3+\delta_n x^2,\qquad x^8,\qquad |\delta_n|\le 1/2.
$$

The optimal worst prior regret is of order
**$n^{-1/8}+|\delta_n|$**. Both payoffs contain a large unknown
term, the eighth moment, whose value a single sign per person
cannot reveal. It cancels in the decision. The third moment
can be learned. The second stays hidden, and its cost is exactly
of order $|\delta_n|$. With two signs per person the regret becomes
of order $n^{-1/8}$ throughout this range of coefficients.

## A rule for finite menus

Use the [retained panels](SLT_RETAINED_PANELS.md) with
[power-law mismatch](SLT_MOMENT_RATES.md). The absolute mismatch is
$(i+1)^{-\alpha}$ with $\alpha>0$. The number of new people in a
period is nondecreasing and of order $(i+1)^\beta$ with $\beta\ge0$.
Record lengths are bounded. Assume either all records are empty,
all have one sign, or all have at least two signs.

An action $a$ earns the population average of a polynomial $p_a$.
Allow these polynomials to change with the horizon. At each horizon
merge actions with identical payoffs and keep the **essential**
ones, those that strictly win at some population. Only differences
between these actions need a common degree bound $d$.

For positive order $k$ put $\gamma_k=1+\beta-2\alpha k$. Use the
following root mean squared error for that moment, up to constants.

| Observations | Weight $T_{k,n}$ |
| --- | --- |
| Empty records, or one sign and even $k$ | $1$ |
| Otherwise, $\gamma_k>0$ | $n^{-\gamma_k/2}$ |
| Otherwise, $\gamma_k=0$ | $1/\sqrt{\log n}$ |
| Otherwise, $\gamma_k<0$ | $1$ |

Write $p_{a,k}$ for the coefficient of $x^k$. The
[polynomial menu theorem](../RatiSLTExamples/PowerProfile.lean)
gives the following order for the supremum over priors of the
expected regret of the Bayes decision.

$$
R_n \asymp \max_{a,b\ \mathrm{essential}}
  \sum_{k=1}^d |p_{a,k}-p_{b,k}|\,T_{k,n}.
$$

For fixed payoffs the formula holds without further conditions.
For a changing menu with a fixed finite action set we assume one
positive mixing fraction works eventually. Each essential action
must win somewhere and stay optimal when this fraction of its
winning population is replaced by any other population. The set
of essential actions may change. In the opening example, use the
two endpoints. Each winning margin is at least $1/2$ and every
gap has magnitude at most $3/2$, so a quarter works.

For a [fixed menu](../RatiSLTExamples/PolynomialRegret.lean)
there are three cases.

* If no positive order differs across essential actions,
  [regret is exactly zero](../RatiSLT/SlowestMoment.lean) at every
  horizon, for any design.
* If even one differing order lacks the required record length,
  regret stays of constant order.
* Otherwise the **highest differing order** gives the rate,
  including at the logarithmic boundary.

## Why the coefficients cannot hide each other

For a general schedule, write $\tau_{k,n}$ for the
[information bound](SLT_MOMENT_RATES.md#what-the-information-budget-can-guarantee)
on order $k$. For every polynomial $p$ of degree at most $d$ we have

$$
\omega_n\left(\mu\mapsto\int p\,d\mu\right)
 \ \ge\ c_d\sum_{k=1}^d |p_k|\tau_{k,n}.
$$

Here $\omega_n$ measures the biggest change between two populations
at total triangular discrimination at most one. For each $k$,
[construct a pair](../RatiSLT/PolynomialContrast.lean) matching every
other moment through $d$ and varying $M_k$ by at least a constant
times $\tau_{k,n}$. This bounds each term separately, and there are
at most $d$ terms. In particular there is no restriction on signs or
on how fast coefficients change or cross zero.

If every moment through $d$ attains its information bound up to
constants, the triangle inequality gives the reverse estimate.
[Minimax squared error](../RatiSLT/PolynomialScale.lean) for one
polynomial average then has the order of the **square** of this sum.
Applying the [finite menu comparison](SLT_MENU_RATES.md) to
[payoff differences](../RatiSLT/PolynomialMenu.lean) gives the regret
formula. Its constants can depend on the degree bound, the schedule,
the menu size and the mixing fraction. For binary menus with a
shrinking winning region, [balanced margins](SLT_BALANCED_MARGIN.md)
still apply even if there is no uniform mixing fraction.
