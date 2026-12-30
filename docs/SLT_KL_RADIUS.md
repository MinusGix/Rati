# How much decision uncertainty fits in a KL ball?

A rare population can be expensive to ignore. Suppose an analyst
has a reference prior and a bound on how far the correct prior can
be from it in relative entropy. What is the smallest worst ratio
to the Bayes regret under the correct prior?

**The order of the arguments of KL matters.** Take reference odds
$e^{-t}$ on the pure population, $t=\sqrt{\log B}$, and a budget
twice its probability $p$. Set the price $1+d$ transition widths
above the critical price, for any $d>0$. The budget tends to zero.

| Constraint on the candidate weight $q$ | Sharp limiting factor |
| --- | --- |
| $D(\pi_q\Vert\pi_p)\le 2p$ | $1+d^2$ |
| $D(\pi_p\Vert\pi_q)\le 2p$ | $1$ |
| Each divergence at most $2p$ | $1$ |
| Sum of both divergences at most $2p$ | $1$ |

See [`directional_example`](../RatiSLTExamples/DirectionalEntropy.lean)
and [`AtOffset.double_symmetric`](../RatiSLTExamples/SymmetricDecisions.lean).
The candidate-first budget can pay for removing the spike entirely.
In the other direction, the candidate must retain a fixed fraction
of the reference mass.

## Which decisions and priors are covered?

Use the [retained sign experiment](SLT_PRIOR_KL.md) with exposure
$B\to\infty$ and bounded information per person. The reference
and candidate have the **same uniform slab** on the fraction of
people with low signal. Only the mass on the pure high population
changes. KL is calculated on the full priors over populations.
The result does not cover unrestricted changes to the slab.

Write $J$ for the endpoint Fisher information and assume the price
offset $(C-\sqrt J/t)/(\sqrt J/t^2)$ tends to $u$. Let $p$ be
the reference weight and $E$ the KL budget, both eventually
positive. Suppose the following limits are finite and negative,

$$
 x=\lim\frac{\log(p/(1-p))}{t},\qquad b=\lim\frac{\log E}{t}.
$$

A [sharp factor](../RatiSLTExamples/RobustFactor.lean) $k$ has
two guarantees, for every $\varepsilon>0$ at all sufficiently
late horizons.

* A specified rule has regret at most $k+\varepsilon$ times the
  candidate's own Bayes regret, simultaneously for all candidates.
* Every randomized rule has ratio greater than $k-\varepsilon$
  at some admissible candidate.

All comparisons use the same records, the same price and the
same evaluation prior for numerator and denominator.

## Computing the guarantee

Let $H(a)=1+(a_+)^2$ and define the effective rate
$L(y)=\lim t^{-1}\log\max(y,e^{-ut})$, assuming this limit exists.
The [answer](../RatiSLTExamples/EntropyDecisions.lean) is

$$
 \boxed{k=\frac{H(u+\max(x,b))}{H(u+L(y))}.}
$$

Use the appropriate row below. The last column gives the spike
mass for training an ordinary Bayes rule. Clip to $[0,1]$ at early
horizons. These weights are sufficient upper bounds on the
candidate weights eventually. They need not be candidates themselves.

| Candidate set | Lower mass scale $y$ | Training mass |
| --- | --- | --- |
| $D(\pi_q\Vert\pi_p)\le E$ | $(-\log(1-p)-E)_+$ | $\max(e^2p,E)$ |
| $D(\pi_p\Vert\pi_q)\le E$ | $p\exp(-E/p)$ | $2(p+E)$ |
| Both directions bounded by $E$, or their sum bounded by $E$ | $p\exp(-E/p)$ | $2(p+E)$ |

When $b<x$ all factors are one. When $x<b$ they are all
$H(u+b)$. [The two directions](../RatiSLTExamples/EntropySensitivity.lean)
can separate at $x=b$. In the reference-first case, if $E/(pt)\to a$
is finite, the denominator is $H(u+x-a)$. If that quotient
tends to infinity, the denominator is one.

For a [closer look at the deletion threshold](../RatiSLTExamples/DeletionBoundary.lean),
fix $a>0$ and take $E=-\log(1-p)-p e^{-at}$.
In the candidate-first direction the factor is
$H(u+x)/H(u+x-a)$. In the other direction it is one. When
$u+x>0$, varying the shortfall therefore gives the entire
transition up to $H(u+x)$.

## Why the bounds are sharp

The [full KL constraints](../RatiSLT/SpikeEntropyBudget.lean)
reduce to binary relative entropy. The two sets below need
only agree with a containing interval at its effective
extremes. [Two feasible witnesses](../RatiSLTExamples/MassRangeDecision.lean)
give a lower bound through the [finite minimax problem](SLT_INTERVAL_DECISION.md).
The posterior trained at the outer upper bound gives the matching guarantee.

For the candidate-first orientation, let $G=(-\log(1-p)-E)_+$ and
$A=t\max(1,u)$. For sufficiently small $p,E$ and large $t$,
every feasible weight lies in

$$
 \left[\left(\frac{G-e^{-A}}{A}\right)_+,\,\max(e^2p,E)\right].
$$

The weights $\min(p,G)$ and $\max(p,E/(-\log p))$ are feasible.
The [saving compared with deleting the spike](../RatiSLT/ForwardEntropyDeficit.lean)
is at most $Aq+e^{-A}$. Above the decision cutoff the polynomial
factor $1+A$ has [zero log rate](../RatiSLT/DeficitRate.lean).
The [upper edge](../RatiSLT/ForwardEntropyUpper.lean) follows from
$D(\pi_q\Vert\pi_p)\ge q\log(q/p)+p-q$.

For [reference-first KL](../RatiSLT/ReverseEntropyBounds.lean),
every feasible weight lies in $[pe^{-E/p-1},2(p+E)]$. The weights
$pe^{-E/p}$ and $\max(p,E/2)$ are feasible. Even for the
[sum of the divergences](../RatiSLT/SymmetricEntropyBounds.lean),
two feasible weights are

$$
 p\exp\!\left(-\frac{(E-2p)_+}{p}\right),\qquad
 \max\!\left(p,\frac{E}{2-\log p}\right).
$$

They have the [same effective rates](../RatiSLT/SymmetricEntropyRange.lean)
as the outer bounds. A separate cap in each direction gives an
intermediate set and inherits the same sharp answer.

Run `lake build RatiSLTExamples.SymmetricDecisions` for all the
cases above or `bash tools/check_slt.sh` for the full proof audit.
