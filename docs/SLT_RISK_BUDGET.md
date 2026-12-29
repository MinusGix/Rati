# How much does it cost to learn under a different prior?

Use [the two priors with the same law of the mean](SLT_EQUAL_MEAN_PRIORS.md).
Both assign probability $p\in(0,1)$ to the pure population $H=\delta_1$.
Otherwise draw $u$ uniformly. The **shift** prior puts everyone
at $1-2u$. The **contamination** prior puts a fraction $u$ at
$-1$ and the rest at $+1$. In either case, predict the next
signal as $+1$ at loss $C_n(1-X)^2$ or $-1$ at loss $(1+X)^2$.

Use the same rule under both priors. The rule sees the retained
records and can randomize. Regret means the expected excess loss
over the best prediction given the true population. Average over
both the data and the stated prior, without normalizing.

[Requiring the Bayes rate](SLT_SHARED_RATES.md) under one prior
gives a different budget test, including for vanishing budgets,
when both priors are below their respective critical prices.

Let $B_n=\sum_{i<n}N_i m_i d_i^2\to\infty$, with
$\sup_i m_i d_i^2<\infty$. Set $C_n=B_n^\delta$ with
$1\le\delta<3/2$.

* Regret under the shift prior can tend to zero. Every rule
  achieving this incurs contamination regret satisfying
  $R_n/B_n^{\delta-1}\to\infty$.
* For any allowance $F_n$ eventually bounded below by a positive
  constant, there is a single rule learning under the shift prior
  with $R_n\le F_n$ eventually **if and only if**
  $B_n^{\delta-1}/F_n\to0$.
* At $\delta=1$ the allowance can diverge arbitrarily slowly.
  No finite constant works. A learner told to optimize only for
  contamination has bounded regret even without collecting data.
* For $1<\delta<3/2$, bounded contamination regret forces
  $\liminf R_{\text{shift},n}\ge4p$. On records from $H$ the
  optimal shift rule predicts $+1$ and the optimal contamination
  rule predicts $-1$ simultaneously with probability tending to one.

[`uniform_budget_iff` and `uniform_penalty`](../RatiSLTExamples/PredictionBudget.lean)
allow all the intermediate population families. If the fraction
is $u^{1-z}$ and the moving group is at $1-2u^z$, replace $1$
in the exponent of the penalty by $1+z/2$. The target family
with parameter $t$ can learn for $0<\delta<1+t/2$.
[`bounded_risk_floor` and `uniform_conflict`](../RatiSLTExamples/PredictionConflict.lean)
use the strict inequality $1+z/2<\delta$.

## The general test

Let $x$ be the unique zero of the costly action's loss $b$.
The other action costs $a$ with $a(x)>0$. Assume both losses
are nonnegative and continuous on a compact state space, prices
$C_n\to\infty$, and the two priors give $x$ positive mass. Write
$u_n(w)$ for the probability of the costly action given state $w$.

[Learning under a fixed prior](../RatiSLT/RuleLearning.lean) $\pi$
by an arbitrary rule is equivalent to the two limits

$$
u_n(x)\to1,\qquad C_n\int u_n(w)b(w)\,d\pi(w)\to0.
$$

The first limit is common to both priors. The second tests how
expensive the rule is elsewhere. The [finite bounds](../RatiSLT/RuleEnvelope.lean)
use the error of always choosing safety away from $x$. That
error vanishes by dominated convergence.

Suppose the experiment has [endpoint resolution](SLT_WEIGHTED_PRICE.md)
$1/T_n$ for discrepancy $K$. Assume in addition that every randomized
event rare at $x$ is uniformly rare for $K(w)\le A/T_n$ for each
fixed $A>0$. Let the $b$-weighted volume under $\pi$ have exponents
$\lambda>0,q$, and write

$$
s_n=C_n T_n^{-\lambda}(\log T_n)^{q-1}.
$$

[`risk_budget_iff`](../RatiSLT/RiskBudget.lean) says a rule can learn
under a target prior $\nu$ while respecting an eventual risk budget
$F_n\ge f>0$ under $\pi$ exactly when $\nu$ is learnable on its
own and $s_n/F_n\to0$. No volume law is required for $\nu$.

**Necessity.** Reliable use at $x$ forces reliable use in every
fixed multiple of the resolution. The [weighted mass](../RatiSLT/WeightedUse.lean)
in those neighborhoods grows by arbitrarily large factors as
the multiple increases. This yields the [risk penalty](../RatiSLT/PricePenalty.lean).
The [extra condition on rare events](../RatiSLT/LocalContiguity.lean)
follows for sign panels from the [likelihood second moment](../RatiSLT/EndpointContiguity.lean),
bounded by $\exp(A B_n K(w)^2)$ for a fixed $A$. The proof
multiplies [independent record bounds](../Rati/Learning/PanelSecondMoment.lean)
with each person's complete record treated as one observation.

**Sufficiency.** Begin with the target posterior decision. If
$C_n E_\pi[b\mid Y_n]>F_n/2$, choose safety. This
[cutoff](../RatiSLT/PriceScreen.lean) bounds the priced integral
under $\pi$ by $F_n/2$. At $x$, the cutoff intervenes with
probability tending to zero by the upper posterior quantiles.
It [preserves target learning](../RatiSLT/ScreenedLearning.lean)
and the remaining terms eventually fit the other half of the budget.

When $s_n\to\infty$, even [bounded risk](../RatiSLT/EndpointAbstention.lean)
under $\pi$ forces $u_n(x)\to0$. This explains the
[opposite posterior decisions](../RatiSLT/PosteriorConflict.lean)
on the same observations.
At the common atom the [two posteriors also merge in total variation](SLT_POSTERIOR_MERGING.md).
