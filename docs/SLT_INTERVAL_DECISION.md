# Choosing one rule for an interval of priors

Suppose you know how the population varies except for the weight of
one possibility. You have a range of plausible weights. How close
can one decision rule come to the Bayes rule for each weight?

There are two useful answers. The exact finite answer works with
general measurable states, finite observations and finite actions.
For [retained signs](SLT_RECORD_INFORMATION.md) in the price
transition, an ordinary posterior also attains the sharp asymptotic
guarantee. It only needs the **upper** endpoint of the interval.

A [KL bound around a reference weight](SLT_KL_RADIUS.md)
can also specify the set. Explicit training weights achieve
the sharp ratio without solving for the exact endpoints.

## A finite decision problem

Fix the experiment and a bounded nonnegative measurable loss.
Take any two probability measures $\mu,\nu$ and let
$\pi_x=(1-x)\mu+x\nu$. Write $R_f(x)$ for expected loss under
$\pi_x$, $B(x)$ for its Bayes optimum and $M_f(x)=R_f(x)/B(x)$.
Allow any rule $f$ randomized given the observation. Suppose
$0\le p\le q\le1$ and $B(p),B(q)>0$.

The [exact minimax ratio](../RatiSLT/PriorInterval.lean) is

$$
 \boxed{\min_f\max_{p\le x\le q} M_f(x)=
 \max_{0\le a\le1}
 \frac{B((1-a)p+aq)}{(1-a)B(p)+aB(q)}.}
$$

The right side compares the Bayes risk curve to its chord. It
only involves one real variable. Both extrema are attained.

* Each fixed rule has [affine risk](../RatiSLT/DecisionSegment.lean)
  and the optimum over rules is concave. Thus the worst ratio of any
  rule is [attained at an endpoint](../RatiSLT/EndpointDecision.lean).
  The chord comparison gives a lower bound for every rule.
* Group the deterministic rules according to which endpoint
  has the larger ratio, including equality on both sides. The
  priors where either group has a minimizer form two closed sets
  covering the interval. The sets meet by [connectedness](../RatiSLT/DecisionCrossing.lean).
* At a meeting point $x_*$ choose one optimal rule from each group.
  [Mix the two rules](../RatiSLT/BalancedDecision.lean) until the
  endpoint ratios agree. Both rules minimize posterior expected loss
  at $x_*$ [for every record](../RatiSLT/DecisionLottery.lean).
  Randomization can only affect ties. The mixture stays optimal at
  $x_*$ and attains the [chord bound](../RatiSLT/DecisionDual.lean).

These are existence and characterization theorems. They do not
require enumerating deterministic rules to state the value. If one
endpoint has zero optimum, a relative guarantee there requires
separate treatment.

## The retained signs transition

Use the [spike and uniform slab model](SLT_PRIOR_KL.md). The spike
means every person has sign $+1$. Otherwise the fraction of people
with sign $-1$ is uniform on $[0,1]$. The loss is regret for predicting
the sign of a fresh person. Each horizon has its own interval $[p,q]$
of possible spike weights. Assume bounded information per person,
total exposure $B\to\infty$, and write $J$ for endpoint Fisher
information. Set $t=\sqrt{\log B}$. Suppose

$$
 \frac{C-\sqrt J/t}{\sqrt J/t^2}\to u,\qquad
 \frac{\log\max(p/(1-p),e^{-ut})}{t}\to v,\qquad
 \frac{\log\max(q/(1-q),e^{-ut})}{t}\to z.
$$

The two [effective displacements](SLT_PROTECTION_FLOOR.md) may
include zero weights. Both weights must eventually be less than
one, $p\le q$ eventually, and all three limits must be finite.
Now write $R^*(x)$ for the Bayes regret and $M_f(x)=R_f(x)/R^*(x)$.
With $H(a)=1+(a_+)^2$ and $f_q$ the posterior trained at $q$,

$$
 \boxed{\lim_n\min_f\max_{p\le x\le q}M_f(x)=
 \lim_n\max_{p\le x\le q}M_{f_q}(x)=\frac{H(u+z)}{H(u+v)}.}
$$

[`AtOffset.interval_iff`](../RatiSLTExamples/IntervalLimit.lean)
gives the exact attainable budgets. A single rule can have ratio
$1+o(1)$ uniformly exactly when $v=z$. Different actual weights
can have the same effective displacement.

## Why the upper endpoint suffices

In Fisher units, the risk $L_f(x)=J R_f(x)/(2(1-x)(1+C))$ satisfies

$$
 L_f(x)=L_f(0)+\frac{x}{1-x}A_f,\qquad
 A_f=\frac{2J}{1+C}\Pr_0(f\text{ predicts low}).
$$

A bounded regret ratio at $q$ forces enough protection against
false alarms that [the continuous part alone](../RatiSLTExamples/CompetitiveProtection.lean)
has $\liminf L_f(0)\ge H(u+z)$. The upper-endpoint posterior
has $L_{f_q}(0),L_{f_q}(q)\to H(u+z)$. Monotonicity in the odds
puts every lighter weight between those two limits.

The [uniform comparison](../RatiSLTExamples/PriorDominance.lean)
is stronger. For any sequence of randomized rules $f$ with
$M_f(q)$ eventually bounded, and every $\varepsilon>0$, eventually

$$
 R_{f_q}(x)\le (1+\varepsilon)R_f(x)\qquad\text{for every }0\le x\le q.
$$

## What exact balancing costs

At each sufficiently late horizon choose an
[exact equalizer](../RatiSLTExamples/IntervalEqualizer.lean) from
the finite theorem. Its endpoint ratios both tend to
$k=H(u+z)/H(u+v)$. For **every** such equalizer $g$ the
[false-alarm charges](../RatiSLTExamples/EqualizerCost.lean) satisfy

$$
 L_g(0)\to H(u+z),\qquad
 \frac p{1-p}A_g\to0,\qquad
 \frac q{1-q}A_g\to(k-1)H(u+z).
$$

The ordinary posterior $f_q$ has ratio one at $q$ and the same
limiting worst ratio $k$. In the [KL example](SLT_PRIOR_KL.md),
$u=2,v=-2,z=-1$. The following table compares expected regret
with the optimum for each column.

| Rule | Light prior | Heavy prior | Worst in the interval |
| --- | --- | --- | --- |
| Light posterior | $1$ | $e^{(1+o(1))t}$ | $e^{(1+o(1))t}$ |
| Heavy posterior | $2+o(1)$ | $1$ | $2+o(1)$ |
| Exact equalizer | $2+o(1)$ | $2+o(1)$ | $2+o(1)$ |

[`entropy_interval`](../RatiSLTExamples/EntropyInterval.lean)
gives the general factor $1+d^2$ for the two moving priors with
displacement gap $d>0$. Their KL agreement can be as fast as
desired on the $t$ scale.

Run `lake build RatiSLTExamples.EntropyInterval` for the worked
case or `lake build RatiSLT.PriorInterval` for the finite theorem.
