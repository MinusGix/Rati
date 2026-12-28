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
