# What a learner sees along one adaptive history

A learner can make the demonstrator's discount progressively more
accurate, pause to observe perfectly matched choices, or choose how
much mismatch to request after each observation. When does that
particular history suffice to learn reward?

For the [discount experiment](SLT_IRRATIONALITY.md) with uniform priors,
the answer at zero reward is **exactly when the realized sum of squared
mismatches diverges**. [Other reward priors](SLT_REWARD_SUPPORT.md)
can separate the two learners. The answer can vary across histories
of the same plan.
The [sharp fluctuations](SLT_SWITCHING.md) also tell us when each
learner will keep changing its decision even as its cost approaches zero.
The [frequency theorem](SLT_FREQUENCY.md) gives the limiting fraction
of disagreements when each doubling of information gets equal weight.

## One history, two decisions

At step $i$ choose $d_i\in[-1,1]$ as a function of the preceding
actions. The action $a_i\in\{-1,1\}$ has conditional probabilities
$e^{a_i d_i u}/(2\cosh(d_i u))$. The actual signal is zero, so a
single sequence of independent fair signs realizes any fixed plan.

Use a uniform reward $x\in[-1,1]$. In the direct model $u=x$.
In the latent model $u=xy$ with an independent uniform amplitude
$y\in[-1,1]$ shared across the history. Let $D_n,L_n$ be the respective
posterior means of $x^2$. Define

$$
t_n=2+\sum_{i=1}^n d_i^2,\qquad
S_n=\sum_{i=1}^n d_i a_i,\qquad Z_n=S_n/\sqrt{t_n}.
$$

The offset keeps both logarithms defined from time zero. On a set of
probability one for each plan,

$$
D_n\to0\quad\Longleftrightarrow\quad t_n\to\infty
\quad\Longleftrightarrow\quad L_n\to0.
$$

Suppose deploying incurs loss $x^2$ and the safe action costs $p$.
On every growing path in that set, eventually **every price** in

$$
\left[\frac{c\log\log t_n}{t_n},\ \frac b{\log t_n}\right],
\qquad c>2,\quad 0<b<1
$$

makes the direct learner deploy and the latent learner choose safety.
The interval is eventually nonempty for each such pair. The price can
be chosen after reading the history. See
[`anytime_reversal`](../RatiSLTExamples/Anytime.lean) and
[`Follows.ae_learn_iff`](../RatiSLT/ProbePath.lean).

## Why the whole history matters

A fixed-time bound does not generally survive repeated looks at the
score. Here a shift of the signal by $\theta$ gives a coherent likelihood
ratio on the [binary tree](../RatiSLT/BinaryAnytime.lean). For any true
signal $u$, replace $S_n$ by the centered score
$\sum_{i\le n}d_i(a_i-\tanh(d_i u))$. The probability of ever crossing
$\theta S_n-t_n\theta^2/2\ge v$ is at most $e^{-v}$. This uses the
[realized design](../RatiSLT/ProbeCrossing.lean) at every prefix.

Cover the information axis by intervals $[a^j,a^{j+1}]$, $a>1$.
For $r>1$, $v\ge0$ let $K_a=\log(1/\log a+1/\log 2)$.
The [time-uniform inequality](../Rati/Learning/TimeUniform.lean) gives

$$
\Pr_u\!\left(\exists n:\frac{S_n^2}{t_n}
\ge 2a\{v+r(K_a+\log\log t_n)\}\right)
\le 2e^{-v}\sum_{j\ge1} j^{-r}.
$$

Letting $a,r$ approach one gives the almost sure eventual upper bound
$S_n^2/t_n\le c\log\log t_n$ for every $c>2$ on growing histories.
The probability-one set can depend on the feedback plan. It does not
require a bound on how long the learner takes to gather information.

## Following the moving score

Write $t=t_n$, $Z=Z_n$, and let $K_n$ be the latent-to-direct marginal
likelihood ratio. For $G$ standard normal put
$\ell(z)=2\,\mathbb E\log|z+G|$. On the same growing histories,

$$
\begin{aligned}
tD_n &= 1+Z^2+o(1),\\
2K_n &= \log t-\ell(Z)+o(1),\\
L_n &= \frac1{\log t}+\frac{\ell(Z)+o(1)}{(\log t)^2}.
\end{aligned}
$$

These [approximations](../RatiSLT/ModerateCorrection.lean) apply to
any sequence of bounded designs and records with $t\to\infty$ and
$Z^2=o(\log t)$. They allow the score to keep changing. The exact
identity $2K_n L_n=1-D_n$ transfers the correction from evidence to
loss. Evaluating the evidence lower bound at $t/\log t$ controls the
quadratic remainder.

More generally, [`SublogScore.report_limit`](../RatiSLT/ModerateReport.lean)
approximates the direct posterior expectation of $f_n(\sqrt t\,x)$ by
$\mathbb E f_n(Z+G)$ with error $o(t^{-q})$ for every $q<1$. The
measurable tests can vary with the record under a common
[observable envelope](../RatiSLT/LocalObservable.lean). This includes
all indicators, powers and the log moment above.

## What if the learner stops exploring?

There are finite lower bounds even for the most favorable action record.
With $B=t-2$ and $M_m$ the direct posterior mean of $x^{2m}$,

$$
(2m+1)M_m\le(2m+3+B)M_{m+1}.
$$

The [moment proof](../RatiSLT/MomentFloor.lean) pairs opposite rewards
and integrates the score against $x^{2m+1}(1-x^2)$. The inequality is
exact for $B=0$. In particular $D_n\ge1/(3+B)$. The
[latent bound](../RatiSLT/ProductFloor.lean) gives
$L_n\ge1/(1+\log t+4\sqrt e)$. Bounded information therefore prevents
learning zero on every such history.

For experiments that need not share prefixes, the
[finite protocol result](SLT_FEEDBACK.md) instead tests growth in
probability. On a [single retained history](SLT_FINITE_HISTORY.md)
the posterior has an explicit limiting density when information stays
finite, even if the plan chose each probe using previous actions.
