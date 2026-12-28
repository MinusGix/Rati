# Can vanishing interventions separate reward from bias?

Yes. Even the **sign** of a small adjustment can decide whether recovery
is possible. Consider two demonstrations per round. The unknown bias adds
$d_i y/2$ to the normalized discount mismatch in both. A known adjustment
adds $d_i/2$ in the first and either $d_i/2$ or $-d_i/2$ in the second.
The unknown reward $x$ and bias $y$ lie in $[-1,1]$.

Let $B=\sum_i d_i^2$. Use a uniform prior on the square and evaluate the
posterior at true reward zero. Both experiments then produce independent
fair actions. They can even use the same stream of random bits.

| | Repeat the adjustment | Reverse it |
| --- | --- | --- |
| First mismatch | $d_i(y+1)/2$ | $d_i(y+1)/2$ |
| Second mismatch | $d_i(y+1)/2$ | $d_i(y-1)/2$ |
| Posterior mean of $x^2$ at zero, order in probability | $1/\log(4+B)$ | $1/(4+B)$ |
| Worst-case mean squared error of the best estimator of $x$ | Exactly $1$ | $\Theta(1/(4+B))$ |
| Mean squared error of a posterior draw, averaged over the prior and data | Bounded away from zero | $\Theta(1/(4+B))$ |

With repetition, $y=-1$ cancels both adjustments for every reward. With
reversal the difference of the two log odds is $2d_i x$, free of $y$.
The learner sees one random action per demonstration, so the log odds
are not themselves observations. The [finite-sample proof](../RatiSLTExamples/PairedProbes.lean)
works directly with the random actions.

The [schedule theorems](../RatiSLTExamples/PairedSchedules.lean) include
a fresh batch of $n$ pairs with $d_i=n^{-\beta}$ and a history retaining
$d_i=i^{-\beta}$. For $\beta>0$ the discount error vanishes. With sign
reversal the first design learns every reward for $\beta<1/2$ and the
second for $\beta\le1/2$. At $\beta=1/2$, retaining the history gives
$B=H_n$. The two orders at zero are then $1/\log\log n$ and $1/\log n$.
Only the reversed experiment also learns at every reward and bias.

## General design and decision

In the [shaped MDP](SLT_IRRATIONALITY.md), the environment discount is
$1/2$. The immediate reward gap in a one-step transfer task is $4x$.
Squared error in that gap is 16 times squared error in $x$. The shaped
rewards remain policy equivalent at the original discount.

A fixed finite design chooses known numbers $a_i,b_i$ with
$|a_i|+|b_i|\le1$. The demonstrator uses discount
$1/2-(b_i+a_i y)/4$. The [Bellman calculation](../RatiSLTExamples/PairedProbes.lean)
gives log odds $2x(b_i+a_i y)$. Conditional on the parameters, the
actions are independent. The bias $y$ is shared throughout. The schedules
can change arbitrarily with the horizon.

## Recovering the reward across truths

Write $A=2+\sum a_i^2$, $m=\sum a_i b_i/A$. The [effective information](../RatiSLT/Intervention.lean)
for reward estimation is

$$
T=2+\sum b_i^2-\frac{(\sum a_i b_i)^2}{2+\sum a_i^2}
 =2+\min_{s\in\mathbb R}\left\{\sum (b_i-sa_i)^2+2s^2\right\}.
$$

The residual measures how much of the adjustment cannot be imitated by
changing the bias. The penalty accounts for the bounded parameter range.
For example, simply projecting $b$ off the span of $a$ would discard all
information in a proportional design, even if $a$ were tiny compared
with $b$. The constants of two keep the scale positive at zero information.

For $\kappa=1/(2\cosh^2 1)$ the [minimax bounds](../RatiSLT/InterventionRisk.lean)
are

$$
\frac{1}{64T}\le
\inf_{\hat x}\sup_{|x|,|y|\le1}\mathbb E_{x,y}[(\hat x-x)^2]
\le\frac{32+2/\kappa^2}{T}.
$$

A constrained maximum likelihood fit achieves the upper bound. The
[regression argument](../RatiSLT/DiagonalRisk.lean) works for any finite
number of columns when a diagonal quadratic form dominates prediction
error with bounded excess on feasible differences. Here the coordinates
are $(x,x(y+m))$. Completing the square gives an excess of precisely twice
the squared change in the original coordinates $(x,xy)$.

The lower bound pairs $(x,y)$ with
$((1-h)x,(y+hm)/(1-h))$, where $h=1/\sqrt{8T}$. The predictor difference
is $hx(b_i-ma_i)$. Pinsker's inequality bounds total variation by $1/2$.
These pairs fit in the square for $|y|\le1/2$. Their transformation
preserves area, giving an [integrated lower bound](../RatiSLT/InterventionAverage.lean)
of $1/(4096T)$ even if risk is capped at one.

Thus one estimator sequence can be mean-square consistent at every
fixed truth **if and only if $T\to\infty$**. This is also necessary for
consistency at almost every truth under the uniform prior. The constructive
direction gives uniform consistency.

There is a [general Bayesian identity](../RatiSLT/PosteriorRisk.lean) for
finite observations and integrable prior moments. The excess integrated
risk of an estimator over the posterior mean is its expected squared
distance from that mean. An independent posterior draw has exactly twice
the integrated risk of the mean. Hence [both risks](../RatiSLT/InterventionBayes.lean)
are of order $1/T$ here when the truth is drawn from the uniform prior.

## What is special about zero?

At zero reward, write $X=\mathbb E[x^2\mid\text{actions}]$. This is the
conditional squared error of a posterior draw. Define

$$
d=T+A\max(|m|-1,0)^2
  =\min_{|y|\le1}\left\{2+2y^2+\sum_i(b_i+a_i y)^2\right\}.
$$

The [noisy posterior theorem](../RatiSLT/InterventionPosterior.lean) gives

$$
X=\Theta_P\!\left(\frac{1}{d\log(2+A/d)}\right).
$$

For each confidence level, positive multiples bound $X$ with that
confidence. The constants are uniform over finite designs. This includes
bounded, diverging and oscillating schedules, with the optimal cancelling
bias inside the square, on the boundary or outside it.

The [quadratic comparison](../RatiSLT/QuadraticPosterior.lean) uses
$t(y)=T+A(y+m)^2$. At each $y$, integrating the likelihood ratio over
$x$ gives order $1/\sqrt{t(y)}$. Weighting by $x^2$ gives order
$t(y)^{-3/2}$. [Integration over the bias](../RatiSLT/ShiftedQuadratic.lean)
gives respective orders $\log(2+A/d)/\sqrt{d+A}$ and $1/(d\sqrt{d+A})$.
The random multiplicative bounds come from the two projected scores.
They need no independence between the scores.

The [resulting consistency criterion](../RatiSLT/InterventionScale.lean)
is particularly simple. Both $X\to0$ in probability and
$\mathbb E_0 X\to0$ hold exactly when $\sum_i(a_i^2+b_i^2)\to\infty$.
The [sharp mean theorem](SLT_RARE_RECORDS.md) explains when the
displayed typical rate also describes the average over action records.
It does so for the two equal-magnitude experiments above. With a
weaker adjustment than loading, the mean can exceed the typical scale
by a factor growing like $\log\log n$.

## Reproducing the checks

Run `lake build RatiSLTExamples.PairedSchedules` for the model,
risk proofs, posterior rate and comparison. Run `bash tools/check_slt.sh`
for the full library and the [axiom audit](../tools/CheckSLT.lean).
The example namespace is `Rati.SLT.DiscountProbe.Intervention`.
