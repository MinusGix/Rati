# What does protection against a false alarm cost?

A false alarm means predicting low when **every** person has
the high signal. How much less often can a learner make this
mistake without sacrificing accuracy on heterogeneous populations?
The answer also quantifies the cost of training with the wrong
prior probability of a pure population.

Use the [retained sign experiment](SLT_SEGMENT_MAXIMUM.md).
Assume bounded information $\sup_i m_i d_i^2<\infty$ per
person and exposure $B\to\infty$. Let $J$ be the
[information at the pure population](SLT_RECORD_INFORMATION.md).
Use a price within a fixed number of
[information widths](SLT_TRANSITION_CONSTANT.md) of the transition,

$$
 t=\sqrt{\log B},\qquad C_*=\sqrt J/t,\qquad
 \frac{C-C_*}{\sqrt J/t^2}\to u.
$$

For any predictor $f$, possibly randomized, write $a_f$ for
the false-alarm probability. Let $R_f(p)$ be its expected
regret with weight $p$ at the pure high population and weight
$1-p$ uniformly distributed over all contamination fractions.
For $0\le p<1$ use the normalized risk

$$
 L_f(p)=\frac{J R_f(p)}{2(1-p)(1+C)}.
$$

The price, data law at each fraction, learner and sample size stay
fixed when the **evaluation** weight changes.

## The attainable pairs

Call $v$ an achievable confidence correction if
$\sqrt B\,e^{s t}a_f\to0$ for every $s<v$. This convention
allows zero probabilities and arbitrary factors at the boundary.
For any real $v,r$, the
[exact frontier](../RatiSLTExamples/AlarmFrontier.lean) is

$$
 \boxed{\exists f:\quad \text{correction }v,\qquad
 \limsup L_f(0)\le r
 \quad\Longleftrightarrow\quad r\ge H(u+v),\quad
 H(x)=1+(x_+)^2.}
$$

Here $x_+=\max(x,0)$. In particular the best correction
compatible with the uniform-prior optimum $L_f(0)\to1$ is
$-u$. A posterior trained with odds $e^{vt}$ at the pure
population attains the boundary for every $v$. When $u+v\ge0$,
**every** learner meeting the two boundary budgets has
[the same log probability](../RatiSLTExamples/AlarmSlope.lean)

$$
 \log a_f=-\tfrac12\log B-vt+o(t).
$$

## Hitting the frontier without knowing the price limit

Choose a continuous risk budget $1+d^2$ with $d\ge0$.
Multiply the [adaptive cutoff](SLT_ADAPTIVE_PRIOR.md) odds by
$e^{dt}$. The resulting [posterior](../RatiSLTExamples/TiltedCutoff.lean)
uses the current design and price. It needs neither the price
limit $u$ nor the true evaluation weights. At every finite offset
$u$ the continuous risk tends to $1+d^2$, and the rule achieves
the [largest possible](../RatiSLTExamples/OptimalTilt.lean)
correction $d-u$. In particular the original cutoff rule ($d=0$)
is efficient under the uniform prior.

Indeed, for $w=1/(1+C)$, the
[divergence expansion](../RatiSLTExamples/OffsetDivergence.lean)
gives $D_{\rm KL}(P_w\Vert P_0)=Jw^2/2+o(1)$, and
$\sqrt J w=t-u+o(1)$. The log odds of the original rule are
$-ut+o(t)$. The multiplier takes them to $(d-u)t+o(t)$.

## The cost of a wrong prior

Write $R_*(q)$ for optimal Bayes regret under evaluation
weight $q$. Let the training and evaluation weights be interior
eventually, with

$$
 \frac{\log(p/(1-p))}t\to v,\qquad
 \frac{\log(q/(1-q))}t\to z.
$$

Take any rule that is efficient for $p$, meaning
$L_f(p)\to H(u+v)$. This includes the posterior minimizer.
Compare it with the optimal rule **on the same population law**,
using $M_f(q)=R_f(q)/R_*(q)$.
The [mismatch theorems](../RatiSLTExamples/OffsetMismatch.lean)
give the following conclusions.

* If $z<v$, then $M_f(q)\to H(u+v)/H(u+z)$.
* If $z>\max(v,-u)$, then $M_f(q)\to\infty$.
* When $u+v\ge0$, for every $z$ we have
  $\log M_f(q)/t\to(z-v)_+$.
* If the evaluation odds are at most a constant times the
  training odds, the [same leading constant](../RatiSLTExamples/WindowEfficiency.lean)
  holds for $L_f(q)$ as for $L_f(p)$. In particular $M_f(q)\to1$
  for any two fixed interior weights. Equality of the two log
  offsets alone allows unbounded odds ratios.

For the posterior rule itself the [protection floor](SLT_PROTECTION_FLOOR.md)
covers arbitrary small or zero masses on either side. The uniform
posterior already achieves correction $-u$.

With the budget $1+d^2$ above, the tilted rule attains
$\log M_f(q)/t\to(u+z-d)_+$ simultaneously for every $z$.
For any randomized rule that stays within this budget the
liminf is at least $(u+z-d)_+$.

Take $u=2$. The [two-learner example](../RatiSLTExamples/MismatchExample.lean)
uses a fixed interior atom and an atom whose odds are $e^{-t}$.

| Training odds | Evaluation odds | Relative regret |
| --- | --- | ---: |
| Fixed positive | $e^{-t}$ | $\to 5/2$ |
| $e^{-t}$ | Fixed positive | $\exp((1+o(1))t)$ |

The price and the experiments are identical across the two
comparisons. In the first case the fixed atom raises the continuous
cost from 2 to 5. In the second case the smaller atom permits too
many false alarms for the fixed evaluation weight.

## Why the bound applies to all learners

For any fixed rule, normalized risk is
[affine in the odds](../RatiSLTExamples/PolicyComponents.lean),

$$
 L_f(p)=L_f(0)+\frac p{1-p}\frac{2J}{1+C}a_f.
$$

Halve the training odds. The [optimal limit](SLT_TRANSITION_CONSTANT.md)
stays the same. The risk of an efficient rule drops by exactly half
its endpoint term and still dominates the new optimum. Thus its
endpoint term tends to zero. The whole leading cost is paid on the
continuous population, even when the atom changes that cost.

For the converse, test a learner with correction $v$ at odds
$e^{st}$ for any $s<v$. The endpoint term vanishes, so the
continuous part must pay at least $H(u+s)$ in the limit.
Let $s$ increase to $v$. On the increasing part of the frontier
the same argument in reverse gives a positive lower bound on the
endpoint term at any larger offset. Multiplying by a further odds
ratio gives the [divergence bound](../RatiSLTExamples/PriorAmplification.lean)
and the strict exponential tests that determine the log rate.
