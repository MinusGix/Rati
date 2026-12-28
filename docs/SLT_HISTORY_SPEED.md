# Two weighted counts recover reward when the speed is unknown

An agent uses discount $1/2-i^{-\alpha}/4$ at time $i=1,2,\ldots$.
Its reward coefficient is $x\in[-1,1]$. We see independent action signs
with mean $\tanh(xi^{-\alpha})$ and know their times. Both $x$ and the
fixed exponent $\alpha\ge 0$ are hidden.

For example, suppose $\alpha\in[0.20,0.21]$. A [fresh batch](SLT_UNKNOWN_SPEED.md)
of $n$ actions all at time $n$ cannot consistently distinguish $x=1/4$
from $x=1/2$ at every speed in the interval. With one action at each
time from 1 through $n$, **two integer counts suffice to recover the
whole reward coefficient**, even if we enlarge the interval to $[0,1/2]$.
For the original narrow interval, [how much the learner knows about
speed](SLT_SPEED_BANDS.md) determines the price of extrapolation.
The answer depends on the decision threshold.

## Boundary and risk

Write $L=\log(n+1)$ and let $R_n$ be the expected squared error in $x$.
For $L\ge4$, the [minimax theorem](../RatiSLTExamples/HistoryRisk.lean)
gives, with the positive curvature constant $\kappa$ from the binary model,

$$
\frac{1}{12L}
\le \inf_{\widehat x}\sup_{|x|\le1,\,0\le\alpha\le1/2} R_n(\widehat x;x,\alpha)
\le \sup_{|x|\le1,\,0\le\alpha\le1/2} R_n(\mathrm{rule};x,\alpha)
\le \frac{144}{\kappa^2 L}.
$$

The lower bound allows any real-valued estimate from the entire record.
It already holds when the speed is known to be $1/2$. The uniform
upper bound covers speeds that vary with $n$ across experiments.

* For **any** set of nonnegative speeds, one rule is mean-square
  consistent at every fixed reward and speed exactly when every
  allowed speed is at most $1/2$. Even one speed above this boundary
  leaves only finite total information.
* On one growing history, the same rule [converges almost surely](../RatiSLTExamples/HistoryStrong.lean)
  at each fixed parameter in the rectangle. At $x=0$ the exponent
  itself is unidentifiable. Recovering the reward still works.

## Why observations of two ages suffice

Put $p=1/2-\alpha$. After factoring out the known $i^{-1/2}$, the signal
inside the hyperbolic tangent is $x i^p$. Set $m=\lfloor n^{1/4}\rfloor$.
Use the following ideal summaries of signs $a_i\in\{-1,1\}$.

$$
C_1=\sum_{i\le m}\frac{a_i}{\sqrt i},\qquad
C_2=\sum_{\lfloor\sqrt n\rfloor<i\le n}\frac{a_i}{\sqrt i}.
$$

Take two candidates with $x\ge y$ and $p,q\ge0$. The
[power comparison](../RatiSLTExamples/PowerSeparation.lean) gives a
dichotomy. Either $x i^p-y i^q\ge(x-y)/3$ throughout the early window,
or $y i^q-x i^p\ge(x-y)/3$ throughout the late window. For positive
rewards a faster growing second curve that nearly catches up by $m$
must overtake by $m^2$. Negative rewards follow by reversing signs and
order. This prevents cancellation in at least one of the two sums.

The slope of $\tanh$ on $[-1,1]$ is bounded below by $2\kappa$.
Each [window](../RatiSLTExamples/HistoryWindows.lean) contains at least
$L/4$ harmonic weight, while the total variance is at most $1+L$.
Thus the expected count vectors $D(w)$ for candidates $w=(x,\alpha)$
are [separated](../RatiSLTExamples/HistoryFit.lean) in at least one
coordinate by $s|x-y|$ with $s=\kappa L/6$.

The [general estimator](../RatiSLT/ContrastRisk.lean) extends the reward
function from expected vectors to arbitrary observed counts $b$ by

$$
\widehat x(b)=\inf_{w=(x,\alpha)}\left(x+\frac{\|b-D(w)\|_2}{s}\right).
$$

The triangle inequality bounds its absolute error at the truth $w$ by
$\|b-D(w)\|_2/s$. For almost sure convergence the two centered counts
are differences of prefixes of a single weighted sum. Its fluctuations
divided by the harmonic sum go to zero almost surely.

## What actually has to be stored?

The [encoder](../RatiSLTExamples/IntegerHistory.lean) uses integer
arithmetic. For each chosen index it adds the signed integer square root
of $\lfloor(2n)^2/i\rfloor$ to the corresponding tally, then rounds the
tally divided by $2n$ to an integer. Lean bounds the error by one unit
per count. Each output is in $[-n-1,n+1]$, so the pair takes at most
$(2n+3)^2$ values. The sample size is known.

This is compression at a given horizon. The two windows and weights
depend on $n$. The proof does not give a streaming update from the
previous pair alone. The decoder involves a real infimum over candidates.

## Exact conditioning on the integers

Take any joint prior supported on the rectangle, including priors with
atoms or dependence. Let $g$ be a continuous cost with
$|g(w)-g(v)|\le K|w_1-v_1|$ throughout the rectangle. For example, use
$K=1$ for reward or $K=2$ for squared reward. With $W$ drawn from the
prior and $B$ either the full record or the pair of encoded integers,

$$
\mathbb E[(\mathbb E[g(W)\mid B]-g(W))^2]\le K^2\frac{144}{\kappa^2 L}.
$$

An independent posterior draw has twice the integrated squared error
of the posterior mean. The [transfer proof](../RatiSLT/PosteriorTransfer.lean)
uses this identity and optimality of the posterior mean. For the two
counts, [the likelihood](../RatiSLTExamples/HistoryBayes.lean) sums
over all action records giving that code. Equal orders of error do
not imply that the code is a sufficient statistic. These risk bounds
average over the prior and observations.

## At the fixed truth of zero reward

Here is a question the prior average leaves open. What if the true
reward is exactly zero and the speed is unknown? At this truth all
actions are fair. Use a uniform reward prior and an independent speed
prior supported on $[0,1/2]$. In the latent version the demonstrator's
discount is $1/2-y i^{-\alpha}/4$ and $y$ has an independent uniform
prior on $[-1,1]$. Both $\alpha$ and $y$ are shared throughout a history.

Condition on the **full** action record. The cost is the posterior
mean of $x^2$, or equivalently the squared error of a posterior reward
draw averaged over the posterior. The expectation below averages over
fair histories with the true reward held fixed.

| Signal in the log odds | Almost sure limit of cost | Worst expected cost over speed priors |
| --- | ---: | ---: |
| $x$ | $0$ | $\Theta(1/\log n)$ |
| $xy$ | $0$ | $\Theta(1/\log\log n)$ |

The [lower bounds](../RatiSLTExamples/HistoryZero.lean) use the single
prior $\delta_{1/2}$. The upper bounds hold even if the learner selects
a speed distribution after seeing the data, possibly a different one
at every step. Such selection defines a rule. A fixed speed prior gives
the ordinary Bayesian interpretation. [Allowing speeds above the critical
exponent](SLT_HISTORY_BOUNDARY.md) changes the limit even if the prior
gives them arbitrarily little mass. The probability-one event for priors
supported on the original interval works
simultaneously for every sequence of choices.

This makes a sharp distinction with a [fresh batch](SLT_ZERO_SPEED.md).
With a uniform speed prior up to $1/2$, every fresh record with $n>1$
has direct cost at least $1/18$. With retained data the cost converges
to zero almost surely under the same priors at the same truth.

### Why estimating the speed is unnecessary at zero

Write $M_n=\max_{k\le n}|\sum_{i\le k} a_i/\sqrt i|$. At a candidate
speed $\alpha$ let $p=1/2-\alpha$, $S=\sum_{i\le n} a_i i^{-\alpha}$
and $B=\sum_{i\le n} i^{-2\alpha}$. Summation by parts and the harmonic
weight in the late window [give](../RatiSLTExamples/HistoryScore.lean)

$$
|S|\le 2n^p M_n,\qquad B\ge n^p L/4.
$$

The [finite maximal inequality](../Rati/Learning/Maximal.lean) gives
$\mathbb E[M_n^2]\le4\sum_{i\le n}1/i$, and $M_n/L\to0$ almost surely.
For any bounded scalar signal $f$ with ordinary sublevel exponents for
$f^2$, the [conditional posterior](../RatiSLTExamples/HistoryMixture.lean)
satisfies

$$
\mathbb E[f^2\mid a,\alpha]
\le A\left(\frac{1}{2+B}+\frac{S^2}{(2+B)^2}\right)
\le A\left(\frac{4}{L}+\left(\frac{8M_n}{L}\right)^2\right).
$$

The final expression is independent of $\alpha$. It survives
[mixing with the correct evidence weights](../RatiSLT/PosteriorMixture.lean).
For $f=xy$, the [coordinate inequality](../RatiSLTExamples/ProductRecovery.lean)
turns this signal bound into the slower reward bound. In particular,
at any $0<\delta<1$,

$$
\mathbb E[x^2\mid a]\le
\frac{2}{-\log\delta}+\delta^{-2}\mathbb E[(xy)^2\mid a].
$$

Take $\delta=L^{-1/4}$ for the expected rate. For almost sure recovery
one can take the limit in $n$ at each fixed $\delta$, then let $\delta$
decrease to zero.

When the speed prior has sublevel exponents at its upper endpoint,
[the free-energy calculation](SLT_HISTORY_EVIDENCE.md) gives matching
lower bounds. It also measures how fast the speed posterior approaches
that endpoint even though the true zero law is the same at every speed.
