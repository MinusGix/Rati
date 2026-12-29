# Which priors allow reward learning?

Take the [vanishing discount experiment](SLT_VANISHING.md) at true
reward $x=0$. The direct learner sees a noisy signal of $x$. The latent
learner sees a noisy signal of $xy$, with one independent uniform
amplitude $y$ shared across the entire record. Both learners use the
same finite reward prior $\mu$ with positive mass in $U=[-1,1]$.
Normalization of the prior cancels.

For a bounded adaptive [probe plan](SLT_ANYTIME.md), define
$B_n=\sum_{i<n}d_i^2$. Each $d_i$ can depend on previous actions.
On paths where $B_n\to\infty$, the following criteria hold almost surely
**simultaneously for every fixed prior**. Learning means the posterior
mean of $x^2$ tends to zero. Equivalently, every continuous payoff on
the real line converges in posterior expectation to its value at zero.

| Learner | Necessary and sufficient condition |
| --- | --- |
| Direct | $0\in\operatorname{supp}(\mu)$ |
| Latent | $M=\int_U |x|^{-1}\,d\mu(x)=\infty$ |

When $B_\infty<\infty$, either learner recovers zero exactly when
$\mu(U\setminus\{0\})=0$. [`Follows.ae_learn_prior_iff`](../RatiSLT/AdaptivePrior.lean)
covers both cases on the same event. The [finite-information limit](SLT_FINITE_HISTORY.md)
also gives the probability of learning when the first action determines
the decay schedule.

An atom at zero contributes infinity to $M$. Without an atom, any
combination of continuous and discrete mass is allowed. The second
condition implies the first. A hole around zero bounds the reciprocal
and puts a positive floor under the squared error for both learners.
See [`Follows.ae_prior_criteria`](../RatiSLT/ProbePrior.lean) and
[`SublogScore.direct_continuous` and `latent_continuous`](../RatiSLT/PriorCriteria.lean).

## The entire posterior when learning fails

For $M<\infty$, the latent posterior converges in total variation to

$$
d\nu(x)=\frac{\mathbf 1_U(x)}{M|x|}\,d\mu(x).
$$

Thus the limiting squared error is **strictly positive**, equal to
$\int_U |x|\,d\mu(x)/M$. The estimate in
[`Typical.uniform_tilt`](../RatiSLT/ProbePrior.lean) controls all measurable
payoffs in a common bounded interval. Even a payoff selected from the
observed record satisfies the same error bound.

For $M=\infty$ the convergence to the point mass at zero is weak.
With an atomless prior, taking the indicator of the singleton $\{0\}$
shows why a total variation conclusion would fail.

## Why the reciprocal appears

Let $F_n$ be the empirical likelihood of a signal, and let $Q_n$ be its
direct posterior with a uniform prior on $U$. Normalize the latent
likelihood by the same evidence for every reward. For $x\ne0$, the
substitution $v=xy$ gives

$$
K_n(x)=\frac{\int_U F_n(xy)\,dy}{\int_U F_n(v)\,dv}
      =\frac{Q_n([-|x|,|x|])}{|x|}.
$$

If $D_n=\mathbb E_{Q_n}[v^2]$, the
[finite-record bounds](../RatiSLT/SliceWeight.lean) are

$$
1/|x|-D_n/|x|^3\le K_n(x)\le 1/|x|.
$$

As $D_n\to0$, these converge pointwise off zero. At the origin
$K_n(0)=2F_n(0)/\int_U F_n(v)\,dv$. This peak
[diverges on the empirical paths](../RatiSLT/ProbeSlice.lean) because
the squared score divided by $2+B_n$ is $o(\log(2+B_n))$. The score
can keep oscillating.

Write $m_n=\int_U K_n\,d\mu$. [Dominated convergence and Fatou's lemma](../RatiSLT/SliceLimit.lean)
give $m_n\to M$ in the finite and infinite cases respectively.
When $M$ is finite, the [domination inequality](../RatiSLT/PosteriorDomination.lean)
bounds the posterior error for any $a\le g\le b$ by
$(b-a)(1-m_n/M)$. For either value of $M$,
[`SliceLimit.scaled`](../RatiSLT/SliceCost.lean) gives

$$
m_n\big(\mathbb E_n[g(x)]-g(0)\big)
\longrightarrow\int_{U\setminus\{0\}}\frac{g(x)-g(0)}{|x|}\,d\mu(x)
$$

for continuous $g$ with integrable centered quotient off zero. In
particular the numerator for $g(x)=x^2$ tends to $\int_U |x|\,d\mu(x)$.
This yields the criterion and the positive limiting error above.

## Any residual cost below one

Take density proportional to $|x|^p$, $p>-1$. Every such prior
supports zero. For $p\le0$ both learners recover zero. For $p>0$ the
latent limiting density is proportional to $|x|^{p-1}$, so the limiting
cost is $p/(p+2)$. The [power integrals](../RatiSLT/PowerMeasure.lean)
include negative exponents. The [posterior tilt](../RatiSLT/PowerReward.lean)
also covers $0<p<1$, where the limiting density is unbounded near zero.

For example, on the critical schedule $d_i=1/\sqrt{i+1}$ choose any
$c\in[0,1)$ and set $p=2c/(1-c)$. The direct cost tends to zero and the
latent cost tends to $c$. For every fixed safe price strictly between
zero and $c$, the two learners eventually make opposite strict choices.
[`critical_residual`](../RatiSLTExamples/RewardSupport.lean) puts all
these comparisons on one event of probability one. As in the
[transfer example](SLT_IRRATIONALITY.md), multiplying the squared reward
loss by 16 gives the mean squared error of a posterior draw of the
immediate reward gap.
