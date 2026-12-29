# When does the posterior predict well for every population?

A rule can have small regret averaged over its prior while making
expensive mistakes at some populations. Here we first fix a single
rule and then choose the most costly true population. That order
matters. [Taking the worst prior](SLT_UNIFORM_PRICES.md) lets each
prior choose its own rule.

[No fixed population witnesses the worst loss](SLT_WORST_POPULATION.md)
gives the limiting curve and a test using a price-independent radius.
[One prior rule for changing prices](SLT_ADAPTIVE_PRIOR.md)
extends the minimax comparison to randomized competitors and
simultaneously optimizes average regret on the logarithmic scale.

Consider the [retained sign experiment](SLT_EFFECTIVE_SWITCH.md).
A fraction $v$ of the population has signal $-1$, the rest $+1$.
Expected losses of predicting high and low are $4Cv$ and $4(1-v)$.
Write $w=1/(1+C)$ for the oracle switch and $P_v$ for the law of the
data. For any deterministic rule $f$, let

$$
 r_f(w,v)=|v-w|\,P_v(\text{wrong side of }w),\qquad
 W(f)=4(1+C)\max_{v\in[0,1]}r_f(w,v).
$$

At equality the loss gap is zero. The
[maximum is attained](../RatiSLTExamples/SegmentMaximum.lean).
The population realizing it may depend on the sample size.

## What is achievable?

Assume $C\ge2$, $B=\sum_{i<n}N_i m_i d_i^2>0$ and
$\sup_i m_i d_i^2<\infty$. The prior puts mass $p$ on $v=0$ and
spreads $1-p$ uniformly over the interval. Write $f_p$ for its
posterior action and $W_p=W(f_p)$.

The [minimax bounds](../RatiSLTExamples/SegmentMinimax.lean) give

$$
 \inf_f W(f)\ \asymp\ W_0\ \asymp\
 \min\left(1,\frac{1+C}{\sqrt B}\right).
$$

In particular [`segment_competitive`](../RatiSLTExamples/ActionErrorRate.lean)
compares the uniform-prior rule to **each** competitor with the same
constant, independent of price and horizon. For the lower bound choose
two fractions equally far from $w$, separated by order
$\min(w,1/\sqrt B)$. The two data laws are close enough that a
learner must often err at one of those populations.

## Which priors achieve uniform consistency?

Suppose $B\to\infty$ and let both $C$ and $p$ change with the horizon.
For $p<1$ define

$$
 U=\log\left(1+\frac{pB}{(1-p)(1+C)}\right),\qquad
 D(v)=D_{\rm KL}(P_v\Vert P_0).
$$

Use the unique $\tau\in[0,1/2]$ such that
$D(\tau)=\min(U,D(1/2))$ and put $z=\max(w,\tau)$.
The [exact criterion](../RatiSLTExamples/UniformPrediction.lean) is

$$
 \boxed{\displaystyle
 W_p\to0\quad\Longleftrightarrow\quad
 p<1\ \text{eventually},\qquad
 \frac{1+C}{\sqrt B}\to0,\qquad
 (1+C)(z-w)\to0.}
$$

Only the middle condition is necessary for **some** sequence of
predictors to succeed, and it is sufficient. The last condition
measures how much the prior changes the decision. At $p=1$ every
record is possible under the pure population, the learner always
predicts high, and [$W_1=4C$](../RatiSLTExamples/PurePrediction.lean).

The criterion even covers a budget beyond $D(1/2)$.
[Lowering that budget](../RatiSLT/MaximumRadius.lean) to $D(1/2)$
can only reduce protection of the pure population. This yields a
lower bound at the cap, with no approximation to the KL.

## A pointwise guarantee

When $D(\tau)=U$, let $E$ be the average disagreement with the
**effective** cutoff, integrated with respect to uniform $v$.

$$
 E=\int_0^z P_v(f_p=\mathrm{low})\,dv+
    \int_z^1 P_v(f_p=\mathrm{high})\,dv.
$$

Then [`actionError_rate`](../RatiSLTExamples/ActionErrorRate.lean)
and [`posterior_pointwise`](../RatiSLTExamples/PosteriorOrder.lean) give

$$
 \max_v r_{f_p}(z,v)\ \le\ E\ \asymp\ \min(z,1/\sqrt B).
$$

The same two-population lower bound works at $z$. At any fixed or
moving fraction with $|v-z|\sqrt B\to\infty$, the learner takes the
action specified by $z$ with probability tending to one.

Why does an average imply a pointwise guarantee? The probability
of predicting low increases with $v$. Below the cutoff, the error
at $v$ is therefore a lower bound on the error throughout $[v,z)$.
The opposite inequality for predicting high handles the other side.

* [Affine observation laws](../Rati/Learning/AffineLikelihoodOrder.lean)
  order observations by strict likelihood comparisons. This order of
  expected responses [survives independent products](../Rati/Learning/ProductLikelihoodOrder.lean)
  and [whole panels](../Rati/Learning/PanelOrder.lean).
* [Changing a single action](../RatiSLT/SwitchGain.lean) gives its signed
  gain. The gain comparison shows that [any optimizer](../RatiSLT/MonotoneSwitch.lean)
  respects the strict order, even when some decisions are tied.

Finally, set $\Delta=4(1+C)(z-w)$ and $e=4(1+C)E$. The
[displacement bound](../RatiSLT/MaximumDisplacement.lean) gives

$$
 |W_p-\Delta|\le e+2\sqrt{\Delta e}.
$$

For the lower estimate take a population midway between $z$ and
$w+W_p/[4(1+C)]$ when this lies below $z$. Either the posterior
makes frequent mistakes relative to $z$ there, or it incurs nearly
the full cost of the displacement relative to $w$.
