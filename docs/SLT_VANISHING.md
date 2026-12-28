# How quickly can irrationality vanish?

An agent can become arbitrarily close to using the correct discount and
still reveal a reward that a perfectly matched demonstrator would hide.
Which demonstrations the learner keeps matters. At mismatch $1/\sqrt i$,
retaining the history lets the learner recover the reward at zero.
Replacing the history with equally many demonstrations at the latest
mismatch loses that guarantee.

## Experiment

In the [shaping example](SLT_IRRATIONALITY.md), the environment discounts
by $1/2$. Write $x$ for the reward coefficient. The immediate reward gap
is $4x$, although $x$ has no effect on policy regret at the original
discount. We observe independent actions $a_i\in\{-1,1\}$ with law

$$
p_i(a_i\mid v)=\frac{\exp(a_i d_i v)}{2\cosh(d_i v)}.
$$

The learner knows each $d_i\in[-1,1]$. There are two models.

| Model | Demonstrator discount | Signal $v$ | Unknowns |
| --- | --- | --- | --- |
| Known mismatch | $1/2-d_i/4$ | $x$ | $x$ |
| Shared unknown amplitude | $1/2-d_i y/4$ | $xy$ | $x,y$ |

The second model uses one $y$ throughout the experiment.
[`attenuated_policy`](../RatiSLTExamples/Vanishing.lean) connects this
law to the Bellman fixed point. The observations are noisy even when the
mismatch is known.

## The threshold and the rates

Take independent uniform priors on the unknown coordinates in $[-1,1]$.
At the true reward $x=0$ all actions are fair. We study the **posterior
mean of $x^2$**, conditional on the observations. Multiplying by 16 gives
the mean squared error of a posterior draw of the immediate reward gap.
A point estimator such as the posterior mean of $x$ has a different loss.

Write $B_n=\sum_{i=1}^n d_{n,i}^2$. The row of multipliers can depend on
the horizon. [Both models](../RatiSLTExamples/Vanishing.lean) learn in
this sense **if and only if $B_n\to\infty$**. For every schedule the
posterior means have respective orders

$$
\Theta_P\big((2+B_n)^{-1}\big),\qquad
\Theta_P\big(1/\log(2+B_n)\big).
$$

For any fixed confidence level, positive lower and upper multiples of the
given scale hold with that confidence at each sufficiently large $n$.
The offset keeps both expressions defined for completely uninformative
experiments. The statements allow dependence between rows.

[Polynomial schedules](../RatiSLTExamples/Schedules.lean) make the
distinction concrete. A fresh batch sets every $d_{n,i}=n^{-\alpha}$.
A cumulative experiment keeps the actions taken at $d_{n,i}=i^{-\alpha}$.

| Schedule | $B_n$ | Known, order in probability | Shared unknown, order in probability |
| --- | --- | --- | --- |
| Either, $0\le\alpha<1/2$ | $\Theta(n^{1-2\alpha})$ | $n^{2\alpha-1}$ | $1/\log n$ |
| Fresh, $\alpha=1/2$ | $1$ | $1$ | $1$ |
| Cumulative, $\alpha=1/2$ | Harmonic sum $H_n$ | $1/\log n$ | $1/\log\log n$ |
| Fresh, $\alpha>1/2$ | Tends to zero | Limit $1/3$ | Limit $1/3$ |
| Cumulative, $\alpha>1/2$ | Bounded | $1$ | $1$ |

An order of 1 rules out convergence to zero. It leaves room for randomness.
For a general cumulative design the criterion is exactly failure of square
summability (`cumulative_diverges_iff`).

## Why squared mismatch?

For true signal $u$, the [finite-design identity](../RatiSLT/ProbeDesign.lean)
splits the log likelihood ratio into the centered score and a deterministic
sum of KL divergences.

$$
\log\frac{L(v)}{L(u)}
=(v-u)\underbrace{\sum_i d_i(a_i-\tanh(d_i u))}_{S}
-\underbrace{\sum_i D_{\rm KL}(p_{i,u}\Vert p_{i,v})}_{K(u,v)}.
$$

The score has second moment $\sum_i d_i^2(1-\tanh^2(d_i u))\le B$,
with equality at zero. For $|u|,|v|\le1$, Taylor's theorem gives

$$
\frac{B(v-u)^2}{2\cosh^2(1)}\le K(u,v)\le\frac{B(v-u)^2}{2}.
$$

One score bound therefore controls every candidate signal at once.
[`designCost_rate`](../RatiSLT/ProbeDesign.lean) works for any bounded
measurable signal $v=f(w)$ for which the two sublevel laws exist.
If $(f-u)^2$ has pairs $(\lambda,m)$ and $(\lambda_g,m_g)$ under
the prior and its weighting by the cost $g$, the posterior mean has order
$t^{\lambda-\lambda_g}(\log t)^{m_g-m}$ with $t=2+B$.
The [uniform Laplace bounds](../RatiSLT/Uniform.lean) hold over the entire
range $t\ge2$. This includes sequences that oscillate between informative
and uninformative experiments.

For $f=x$ the weight $x^2$ raises the power exponent by one.
For $f=xy$ at zero it only lowers the multiplicity by one.
A nonzero $x$ paired with $y=0$ gives exactly the same action law as the
crossing. The contraction result is pointwise and cannot establish reward
identification throughout the latent model.

## When data wash out

If $B_n\to0$, [`uniform_prior_limit`](../RatiSLT/WeakDesign.lean) gives
convergence of all posterior expectations to their prior values at once,
over measurable costs in $[0,1]$. This includes event probabilities.
It needs a finite nonzero prior on the parameter region and a bounded
measurable signal. There is no sublevel-law hypothesis. The argument
combines the score bound with [posterior stability](../RatiSLT/Stability.lean)
under uniform perturbations of log likelihoods.
[`supercritical_batch_limits`](../RatiSLTExamples/WeakLimits.lean) evaluates
the prior integral for the two models above.

## The critical batch is a Gaussian experiment in the limit

For a fresh batch with $d_i=1/\sqrt n$, the data retain one unit of
information. Let $Z$ be standard normal. In either model, the posterior
mean of $x^2$ converges **in distribution** to the following function of
$Z$, with $f(x,y)=x$ or $xy$ respectively.

$$
C_f(Z)=
\frac{\int_{[-1,1]^2}x^2\exp(Z f-f^2/2)\,dx\,dy}
     {\int_{[-1,1]^2}\exp(Z f-f^2/2)\,dx\,dy}.
$$

[`critical_batch_no_constant`](../RatiSLTExamples/Critical.lean) rules
out convergence in probability to **any constant**. The key is that
$C_f$ is continuous, is strictly below 1 at zero and tends to 1 for large
positive inputs. Sets near $(1,1)$ have positive prior mass and both
signals satisfy $f^2\le x^2$. These are the properties used in the
[nondegeneracy proof](../RatiSLT/GaussianCost.lean).

The [general limit](../RatiSLT/GaussianDesign.lean) allows nonzero truth
$u$, unequal signed probes with $|d_{n,i}|\le r_n\to0$, and
$B_n\to b<\infty$. Take $Z\sim N(0,b)$ with variance $b$ and replace the
exponent by $Z(f-u)-b(f-u)^2/2$. This applies to any bounded measurable
signal with values in $[-1,1]$ and any measurable cost in $[0,1]$.
Using the observed score in place of $Z$, the absolute error in the
posterior mean is at most

$$
\exp\big(4(|B_n-b|+r_n^2 B_n)\big)-1
$$

for **every** data set. This bound compares two posterior kernels
evaluated at the same score. The convergence in distribution of the
score comes from the [bounded triangular array CLT](../RatiSLT/BoundedCLT.lean).
For $B_n\to\infty$, [`score_clt_divergent`](../RatiSLT/ProbeInformation.lean)
gives a separate normal limit for the score divided by the square root
of Fisher information. The singular posterior need not be Gaussian.

## One retained history

The cumulative result is stronger than convergence in probability.
For each fixed sequence $|d_i|\le1$,
[`cumulative_ae_iff`](../RatiSLTExamples/RetainedHistory.lean) puts both
models on the **same event of probability one**. On that event, both
posterior costs tend to zero exactly when $\sum_i d_i^2=\infty$.

* With finite total strength, the centered score converges almost surely
  to some $Z_\infty$. Write $K_\infty$ for the sum of the individual KL
  divergences. The limiting density relative to the prior is proportional
  to $\exp(Z_\infty(v-u)-K_\infty(u,v))$. The convergence is uniform
  over measurable costs in $[0,1]$. The [prior comparison](../RatiSLT/Cumulative.lean)
  bounds each limiting posterior probability above and below by finite,
  strictly positive multiples of the prior probability. In particular
  both limiting costs are strictly positive. This limit uses the actual
  early probes. A Gaussian approximation would need additional hypotheses.
* With infinite total strength, the [strong law](../RatiSLT/IndependentSeries.lean)
  gives $S_n/B_n\to0$ almost surely. For a prior with positive mass near
  the true signal, [`ae_signal_recovery`](../RatiSLT/SignalRecovery.lean)
  then gives consistency for bounded costs uniformly small near that signal.

The latent model needs one more step. A small product alone is compatible
with large $x$. For **every** positive continuous likelihood depending only
on $xy$, the [uniform square prior](../RatiSLTExamples/ProductRecovery.lean)
gives the following comparison for $0<\delta<1$, where expectations are
under the posterior.

$$
\mathbb E[x^2]\le
\frac{2}{\log(1/\delta)}+\frac{\mathbb E[(xy)^2]}{\delta^2}.
$$

To see the logarithm, fix $x>0$ and change variables from $y$ to $v=xy$.
Every $x\in[\delta,1]$ covers $[-\delta,\delta]$ with Jacobian $1/x$.
Integrating over $x$ gives $\log(1/\delta)$ in the denominator. The
weight $x^2$ makes the corresponding numerator integral bounded. First
let $n$ grow for fixed $\delta$, then let $\delta$ decrease. This proof
does not require an almost sure rate for the score fluctuations.
