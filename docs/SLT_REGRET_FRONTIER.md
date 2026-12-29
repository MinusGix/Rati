# The price of learning every population

With the same number of signs and the same vanishing mismatch,
grouping observations by person can improve the best average regret
from power **2/9** to **1/2** if the learner must also succeed
uniformly. The difference persists even if the learner can randomize
after reading every record.

[One cutoff rule](SLT_ADAPTIVE_PRIOR.md) achieves both powers
without knowing the limiting information per sign or the limiting
price ratio. It uses the current price and experiment.

## What can a learner achieve?

Use the [retained panel](SLT_RETAINED_PANELS.md) with a fraction
$v$ of low-signal people and the rest high. The two expected costs
of predicting high and low are $4Cv$ and $4(1-v)$. Regret is the
chosen cost minus the smaller one. For any rule $f$ let $r_f(v)$
be its expected regret over the data and any internal randomization.
Evaluate the **same rule** in two ways.

$$
 R_f=p\,r_f(0)+(1-p)\int_0^1 r_f(v)\,dv,\qquad
 W_f=\sup_{0\le v\le1}r_f(v).
$$

Fix $0<p<1$. Assume independent people, uniformly bounded
$m_i d_i^2$, and diverging exposure. As in the
[worst population calculation](SLT_WORST_POPULATION.md), write

$$
 B=\sum_{i<n}N_i m_i d_i^2,\quad
 J=\sum_{i<n}N_i[(1+4\sinh^2 d_i)^{m_i}-1],\quad
 C_*=\sqrt{J/\log B},\qquad C/C_*\to b>0.
$$

An [exponent](../RatiSLT/RegretExponent.lean) of $a$ means
$B^t R_f\to0$ for **every** $t<a$. It permits logarithmic factors.
A worst-regret budget $w\ge0$ requires $W_f\le w+\epsilon$
eventually for every $\epsilon>0$.

[`regret_frontier`](../RatiSLTExamples/RegretFrontier.lean)
proves a rule meeting both requirements exists **if and only if**

$$
 \boxed{a\le\min\left(\frac12,\frac{(1+w/4)^2}{2b^2}\right).}
$$

| Requirement | Sharp consequence |
| --- | --- |
| Uniform success, $W_f\to0$ | Largest average exponent $\min(1/2,1/(2b^2))$ |
| Average exponent $1/2$ | Smallest worst-regret budget $4(b-1)_+$ |
| $b=3/2$ and budget $w=1$ | Largest average exponent $25/72$ |

The [first two equivalences](../RatiSLTExamples/UniformExponent.lean)
explain why changing the rule can remove the positive worst regret of
the ordinary posterior only at a cost when $b>1$.

## Why randomization cannot improve the exponent

The atom charges $4p$ times the probability of predicting low at
$v=0$. Consider a moving population with $(1+C)v\to u$.
The [KL cost](../RatiSLTExamples/MovingDivergence.lean) of confusing
its records with the pure population is asymptotic on the log scale to
$(u/b)^2/2$, meaning $D_v/\log B\to(u/b)^2/2$.

If this coefficient is below $a$, a
[likelihood bound](../RatiSLT/DecisionObstruction.lean) forces the
probability of predicting low to vanish here too. It applies to every
response in $[0,1]$. The [resulting regret](../RatiSLTExamples/ForcedPrediction.lean)
tends to $4(u-1)_+$. If the second bound in the box fails, we can
choose $u>1+w/4$ with the strict KL inequality. This gives a
[concrete moving witness](../RatiSLTExamples/RegretObstruction.lean)
whose limiting regret exceeds the budget. The
[continuous component](../RatiSLTExamples/EndpointExponent.lean)
separately rules out any power above one half.

## One rule attains the boundary

Set $d=(1+w/4)^2/(2b^2)$. Before looking at the data,
[choose the prior odds](../RatiSLTExamples/TunedPrior.lean)

$$
 \frac{p_n}{1-p_n}=\frac{1+C}{B}(B^d-1)
$$

for $B>1$ and positive prices. Use the posterior decision for that
mass and the same uniform continuous prior. Keep the **evaluation**
weight $p$ fixed. This choice sets the information budget
$U=d\log B$ exactly. Lean proves

$$
 W_f\to 4(b\sqrt{2d}-1)_+=w,\qquad
 R_f=O\!\left(\log B\,\left(B^{-d}+B^{-1/2}\right)\right).
$$

The [maximum limit](../RatiSLTExamples/CalibratedMaximum.lean)
and [finite risk bound](../RatiSLTExamples/PriorMismatch.lean)
hold for any fixed $d\ge0$, with the equality to $w$ for the
specified choice. The same rule attains the boundary simultaneously
for all interior evaluation weights. The theorem does not optimize
logarithmic factors or require the budget at each finite horizon.

## A matched design

At round $i\ge1$, record $i$ signs at mismatch $1/\sqrt i$.
At price $3\sqrt{n/\log n}$, both designs have $B=n$.
[`unitRecords_frontier`](../RatiSLTExamples/UnitFrontier.lean)
gives the exact powers under uniform success.

| Design | $J/B$ limit | $b$ | Best exponent |
| --- | --- | --- | --- |
| $i$ different people | $4$ | $3/2$ | $2/9$ |
| One person, $i$ signs | $e^4-1$ | $3/\sqrt{e^4-1}$ | $1/2$ |

For ordinary Bayes regret alone the advantage is
[one logarithm](SLT_GROUPING_GAIN.md). Requiring uniform success
makes the advantage a change in the power of exposure.
