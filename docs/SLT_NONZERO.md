# What does a history identify when the signal is nonzero?

Suppose the true log odds at age $i$ are $2x i^{-b}$, where
$0<|x|\le1$ and $0\le b\le1/2$. Keep one independent action at
each age. The signal $x$ can come from a reward $R=x$ or from a
reward and a shared amplitude with $RY=x$. In the
[discount experiment](SLT_VANISHING.md#experiment) the latter
demonstrator discounts by $1/2-Yi^{-b}/4$.

**The posterior learns the signal and the decay speed. It can still
be undecided about the reward.** For example, take signal $1/2$,
equal model odds and the same uniform speed prior on $[0,1]$ in both
models. Even though half the prior is above the critical speed, the
following limits hold almost surely.

| Quantity | Limit |
| --- | ---: |
| Posterior probability of the direct model | $1/(1+\log 2)\approx0.591$ |
| Cost of deployment in that model | $1/4$ |
| Cost in the latent model | $3/(8\log 2)\approx0.541$ |
| Cost averaged over both models | $5/(8+8\log 2)\approx0.369$ |

Deployment costs $R^2$. At a safe alternative of $1/3$, selecting the
more probable model eventually recommends deployment. Averaging the
costs eventually recommends safety. [Lean checks the three strict
inequalities on the same history](../RatiSLTExamples/SignalReversal.lean).
They hold for every true speed through $1/2$ and a wider class of
speed priors described below.

## Assumptions on the prior

Allow an arbitrary finite prior $\mu$ with measurable signal $f(w)$
and exponent $\alpha(w)$. Assume $|f|\le1$ and $\alpha\ge0$ almost
everywhere. The candidate log odds are $2f(w)i^{-\alpha(w)}$. For
the fixed truth $(x,b)$ assume that for some integer $p\ge0$ and
every sufficiently small $r>0$,

$$
\mu\{w: |f(w)-x|\le r,\ |\alpha(w)-b|\le r\}\ \ge\ r^p.
$$

This is [a condition on the observable pair](../RatiSLTExamples/SignalLocality.lean).
It allows dependence, atoms, many hidden parameters giving the same
pair, and arbitrary prior tails above $1/2$. A positive constant in
the lower bound can be absorbed by increasing $p$.

* [Besicovitch differentiation](../RatiSLT/PolynomialMass.lean) gives
  mass at least $c r^d$ at almost every center under any finite
  measure on a $d$-dimensional real normed space, with $c>0$ depending
  on the center. Differentiate Haar measure with respect to the
  given measure. Apply this to the distribution of $(f,\alpha)$ to
  get the assumption at prior-almost every truth.
* For the two reward models take independent uniforms on $[-1,1]$
  for the reward and, when present, the amplitude. Take an independent
  probability prior $\nu$ on nonnegative speeds. [Both models satisfy
  the condition at every signal](../RatiSLTExamples/SignalSupport.lean)
  if $\nu([b-r,b+r])\ge r^q$ eventually for some integer $q\ge0$.
  This holds at [every atom and every point of a uniform interval](../RatiSLTExamples/SignalPrior.lean),
  including endpoints. For the product, a rectangle around $(x,1)$
  already suffices.

## Posterior rates on one history

Here $b$ denotes the true speed. Define

$$
h=4+(1-2b)\log n/4,\qquad T=\log n/h,\qquad I=n^{1-2b}T.
$$

$I$ is comparable to $\sum_{i=1}^n i^{-2b}$ by the
[window bounds](SLT_SPEED_BANDS.md). Let $\Pi_n$ mean posterior
expectation given the record. The [simultaneous rate theorem](../RatiSLTExamples/SignalConsistency.lean)
gives a deterministic $C$ such that almost surely, eventually,

$$
\begin{aligned}
\Pi_n[(f-x)^2] &\le C(1+h)^2\log I/I,\\
\Pi_n[\min(1,(\alpha-b)^2)] &\le C\log I/(I T^2).
\end{aligned}
$$

The start of the guarantee may depend on the whole history. These
are upper bounds for squared errors of posterior draws. Clipping the
speed permits unbounded priors. No uniformity as $x\to0$ is claimed.

| True exponent | Signal bound up to a constant | Speed bound up to a constant |
| --- | --- | --- |
| Fixed $0\le b<1/2$ | $(\log n)^3/n^{1-2b}$ | $\log n/n^{1-2b}$ |
| $b=1/2$ | $\log\log n/\log n$ | $\log\log n/(\log n)^3$ |

With [local volume assumptions](SLT_SIGNAL_RATES.md), the two-sided
rates in probability and in mean are sharper by a factor of
$\log I$. Those estimates also determine how rapidly the evidence
selects the direct model at a maximal signal.

The [bound at zero](SLT_HISTORY_BOUNDARY.md) behaves differently.
At zero the observations are fair for every $b$. Under the independent
uniform reward priors, any positive speed mass above $1/2$ makes both
limiting costs positive almost surely. The very same speed prior
can learn every nonzero signal through $1/2$.

## What survives model averaging

The [direct and latent limits](../RatiSLTExamples/SignalCosts.lean) are

$$
D_\infty=x^2,\qquad L_\infty=G(x)=\int_0^1(x^2)^s\,ds.
$$

At $0<|x|<1$, $G(x)=(1-x^2)/(-2\log|x|)$ lies strictly between
$x^2$ and $1$. At $|x|=1$, $G(x)=1$. The proof integrates out
the hidden amplitude [on each record](../RatiSLT/ProductDecision.lean)
before applying contraction. No choice of a conditional distribution
on a null fiber is needed.

Let $\rho$ be the prior odds of latent against direct. The
[finite identity](SLT_MODEL_CHOICE.md) $2K_n L_n=1-D_n$
determines the latent-to-direct Bayes factor $K_n$. Since
$G(x)>0$, the [almost sure limits](../RatiSLTExamples/SignalOdds.lean)
are

$$
K_\infty=-\log|x|,\qquad P_\infty=\frac{1}{1+\rho K_\infty},\qquad
A_\infty=P_\infty\left[x^2+\frac{\rho}{2}(1-x^2)\right].
$$

$P$ is the probability of direct and $A$ is the averaged cost.
The limits also apply to converging nonnegative odds with finite
limit $\rho$. At an interior signal and a safe price $x^2<t<G(x)$,
the [odds threshold](../RatiSLT/ProductOddsLimit.lean) is

$$
\rho_*=\frac{t-x^2}{(-\log|x|)(G(x)-t)}.
$$

With fixed odds below $\rho_*$ the averaged decision eventually
deploys. Above it, the averaged decision eventually chooses safety.
At equality the limiting costs tie.

## How the block test works

The posterior uses the complete record. Two weighted counts at the
start of each block are enough for the proof. Their weights may depend
on the truth. The counts compare the candidate and true logits near
age $n$ and at log distances of order $T$ earlier. One detects the
[clipped discrepancy](../RatiSLTExamples/SignalGeometry.lean)

$$
e=\min\left(1,\max\left\{
\left|\frac{f n^{b-\alpha}}{x}-1\right|,\ T|b-\alpha|
\right\}\right)
$$

at level $c_x I e^2$ with $c_x>0$. This is
[uniform over candidate speeds](../RatiSLTExamples/SignalDetection.lean).
When $e<1$ we have $|f-x|\le(1+h)e$. The factor $h$ is the cost of
extrapolating the signal back to the first age.

For general binary log odds $2u_i$ and alternatives $2v_i(w)$ define

$$
Z_m=\int\exp\left(-\sum_{i=1}^m(v_i(w)-u_i)^2\right)\,d\mu(w).
$$

[Reflect each predictor](../RatiSLT/BinaryMirror.lean) to $2u_i-v_i$,
weight its prior by the integrand above, and take the geometric mean
with the original evidence. This dominates the true likelihood
times $Z_m$ at every earlier time. A [first crossing argument](../RatiSLT/BinaryCrossing.lean)
then controls the chance of large posterior mass anywhere in the
block. For $J$ tests detecting a set $S$ at level $H$ at age $k$,

$$
\Pr\{\exists n\in[k,m]:\Pi_n(S)\ge\delta\}
\le \frac{\sqrt{2J}\,\mu(\text{all})\,e^{-H/2}}{\delta Z_m}.
$$

The [general theorem](../RatiSLT/PosteriorCrossing.lean) needs no
independence across tests or blocks. For $m=2k$, a ball of radius
$I_k^{-2}$ gives $Z_m\ge I_k^{-p'}$ for a fixed $p'$. Take $S$ where
$e^2$ exceeds a sufficiently large multiple of $\log I_k/I_k$ and
$\delta=I_k^{-4}$. The [exceptional probabilities](../RatiSLTExamples/SignalTail.lean)
are summable at $k=2^j$ even at $b=1/2$, where $I_k$ grows only
linearly in $j$. [Comparison across each block](../RatiSLTExamples/SignalRates.lean)
gives the rates at all sufficiently large horizons.
