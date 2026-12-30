# Can one decision rule match several Bayes rates?

At price $T=\sqrt{B}$, where $B$ is accumulated squared
exposure, a learner can [learn under any countable list of
priors](SLT_COMMON_RULE.md) in the retained sign experiment.
Learning here means vanishing expected regret. What if the
learner also wants to keep up with each prior's Bayes rule?

For an [interval of spike weights](SLT_INTERVAL_DECISION.md)
with a common slab, the exact ratio is available even at finite
horizons. Here the slab itself varies across the candidate priors.

## Every finite list works in this example

Let $B\to\infty$, with bounded $m_i d_i^2$. Predict a fresh
signal as $+1$ at cost $T(1-X)^2$ or $-1$ at cost $(1+X)^2$.
The learner observes the retained sign records. The prior puts
a fixed mass $0<p<1$ at the population $H$ concentrated on
$+1$. Otherwise put a fraction $v$ of the people at $-1$,
the rest at $+1$, with

$$
P(v\le r)=r^\ell,\qquad 0\le r\le1,\quad \ell>0.
$$

For example, take $v$ to be a uniform draw raised to $1/\ell$.
The learner has a list of candidate exponents. A rule matches the
Bayes rate if, for every fixed exponent on the list, its integrated
regret is at most a constant times that prior's optimal regret
eventually. Both the constant and the starting time can depend
on the exponent. Randomization is allowed.

[`contamination_family_iff`](../RatiSLTExamples/ContaminationFamily.lean)
shows that such a rule exists **exactly when the exponents are
bounded above**. This includes the whole interval $0<\ell\le M$
for every finite $M$. Each finite prefix of $1,2,3,\ldots$ is
therefore possible. The full list is impossible.

The [calculation](../RatiSLTExamples/ContaminationRates.lean)
uses $K=2v$ and $b=4v$. The volume weighted by $b$ has power
$\lambda=\ell+1$ and no logarithmic factor. Hence the priced
volume scale is $s=T^{-\ell}$. For this prior the [Bayes
regret](SLT_REGRET_CORRECTION.md) has order

$$
T^{-\ell}(\log T)^{(\ell+1)/2}.
$$

The contradiction for unbounded exponents comes from a single
observable quantity, the rule's miss probability at $H$.
Matching the rate at $\ell=1$ prevents the miss probability
from falling faster than every power of $T$. Matching the rate
at every positive integer forces exactly that.

## The loss can diverge arbitrarily slowly

Write $R_\ell(d)$ for the integrated regret of one rule and
$R_\ell^*$ for the Bayes optimum under the exponent $\ell$.
Choose **any** sequence $E_n\to\infty$ in advance. There is a
single deterministic rule, independent of $\ell$, such that for
every fixed $\ell>0$,

$$
\frac{R_\ell(d)}{R_\ell^*}\longrightarrow\infty,\qquad
\frac{R_\ell(d)}{E_n R_\ell^*}\longrightarrow 0,\qquad
R_\ell(d)=o(T^{-a})\quad\text{for all }a<\ell.
$$

So the polynomial exponent is attainable simultaneously, with
a relative loss that can grow as slowly as desired. Moreover
the first limit is **necessary** for any rule satisfying the
third condition for all $\ell$. Even achieving arbitrarily high
polynomial accuracy somewhere in the family forces that limit
at every member. See
[`contamination_tradeoff` and `contamination_penalty`](../RatiSLTExamples/ContaminationPenalty.lean).

Why does the ratio tend to infinity, instead of just having
unbounded peaks? By the endpoint atom, the rule's miss probability
must eventually be smaller than each power of $1/T$. For every
fixed $\ell$ the confidence level then grows faster than
$\ell\log T$. The [lower bound on alternatives](../RatiSLT/StrongConfidence.lean)
forces an arbitrarily large multiple of the optimal risk at
all sufficiently late horizons.

## The general comparison

Use the [endpoint decision model](SLT_WEIGHTED_PRICE.md).
The experiment, the discrepancy $K$, its inverse resolution $T$,
and the two losses $a,b$ are shared. Each
[profile](../RatiSLT/RiskProfile.lean) has its own prior,
a positive atom at the endpoint $x$, price $C_i\to\infty$,
and cost-weighted volume exponents $(\lambda_i,m_i)$.
Set

$$
s_i=C_i T^{-\lambda_i}(\log T)^{m_i-1},
\qquad U_i=\log(1/s_i),\qquad
L_i(u)=s_i u^{\lambda_i/2}.
$$

Assume $\lambda_i>0$, $s_i\to0$, and the [boundary
condition](SLT_REGRET_CORRECTION.md#the-volume-calculation)
for each profile. Assume the [confidence bounds](SLT_CONFIDENCE.md)
hold at inverse resolution $T/\sqrt{cU}$ whenever $c>0$,
$U\to\infty$ and $\log U=o(\log T)$. The
[sign experiment](../RatiSLTExamples/PredictionRates.lean)
satisfies this under the exposure assumptions above.
Then the optimal Bayes regret $R_i^*$ has order $L_i(U_i)$.

* For **two priors**, [one rule matches both](../RatiSLT/SharedRate.lean)
  exactly when $U_1=\Theta(U_2)$. A deterministic rule testing
  at $\max(U_1,U_2)$ suffices. This extends to any finite list
  of pairwise comparable levels.
* For **any family**, choose a reference member $j$.
  [One rule matches all members](../RatiSLT/RateFamilies.lean)
  exactly when there is **one** constant $M\ge1$ such that,
  for each $i$, eventually $c_i U_j\le U_i\le M U_j$ for
  some $c_i>0$. The upper constant is shared. The lower
  constants may approach zero.

For **an arbitrarily slow loss of precision**, the finite-list
test works for every family. The [equivalence](../RatiSLT/FamilyAllowance.lean)
is

$$
\bigl[\forall E_n\to\infty,\ \exists d,\ \forall i,
 R_i(d)=o(E_n R_i^*)\bigr]
 \quad\Longleftrightarrow\quad
\bigl[\forall i,\ U_i=\Theta(U_j)\bigr].
$$

For sufficiency choose $H_n=\min(E_n,U_j)$ and test at
$U_j\log H_n$. This eventually exceeds every individual $U_i$.
The [inflation in regret](../RatiSLT/AllowanceScale.lean)
is at most a constant depending on $i$ times
$(\log H_n)^{\lambda_i/2}=o(E_n)$.

Conversely, a factor of at most $U_j$ over the reference optimum
[still forces](../RatiSLT/RelaxedRate.lean) miss probability at
most $e^{-U_j/2}$ eventually. Thus $L_i(U_j)$ must be affordable
with every diverging allowance at $i$. A [sequence of bad
horizons](../RatiSLT/SlowAllowance.lean) would defeat a sufficiently
slowly growing allowance if $L_i(U_j)/R_i^*$ were unbounded.
Interchanging the priors gives comparability in both directions.

## How much can transferring the rule cost?

Fix a reference $A$ and demand $R_A=O(R_A^*)$. For another
profile $B$, a [budget](../RatiSLT/RateBudgets.lean)
$R_B=O(F)$ is achievable at the same time exactly when all
three conditions hold for some fixed $M\ge1$.

| Cost that $F$ has to cover | Source |
| --- | --- |
| $R_B^*=O(F)$ | The best rule for $B$ itself |
| $L_B(U_A)=O(F)$ | Alternatives that look like the endpoint when the rule meets the reference rate |
| $e^{-M U_A}=O(F)$ | The cost of missing the endpoint |

Here $F$ can vanish, oscillate, or grow. For many budgets
simultaneously, the **same** $M$ must work in the last row.
A deterministic test at level $M U_A$ attains the bounds.

For necessity, let $q$ be the probability of missing the free
action at $x$. Every rate-optimal rule for $A$ satisfies,
eventually,

$$
e^{-M U_A}\le q\le e^{-U_A/2}.
$$

The upper bound follows from the positive atom. To see the
[lower bound](../RatiSLT/OptimalMiss.lean), use
$V=-\log\max(q,e^{-U_A^2})$. The [truncation](../RatiSLT/ConfidenceFloor.lean)
keeps the logarithm finite, even if $q=0$. The level lies
between $U_A/2$ and $U_A^2$, so the confidence bounds apply.
The [cost on alternatives](../RatiSLT/RateTransfer.lean) gives
$L_A(V)=O(R_A)$. This forces $V=O(U_A)$, making the truncation
inactive eventually. Repeating the cost bound at $B$ proves the
second row. The atom at $B$ gives the third row.
