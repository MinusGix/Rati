# What an unknown speed hides at zero reward

Consider the [fresh-batch experiment](SLT_UNKNOWN_SPEED.md) with action log
odds $2n^{-\alpha}x$. The learner puts a uniform prior on $x\in[-1,1]$
and an independent prior $\mu$ on the speed $\alpha\ge0$. A single speed
is shared by all actions in the batch. The true reward here is **zero**.
Every speed then generates independent fair actions. Batches can be
arbitrarily dependent.
[Retaining observations at different times](SLT_HISTORY_SPEED.md#at-the-fixed-truth-of-zero-reward)
gives a different answer even with the same priors.

The deployment cost is $x^2$. The learner compares its posterior mean
$C_n=\mathbb E[x^2\mid A]$ with a fixed cost for a safe action. Squaring
the posterior mean of $x$ would give a different decision problem.

## A decision that survives the limit of experiments

Compare two learners on the same records. Both speed priors are
absolutely continuous and give probability one to $0<\alpha<1/2$.

| Speed prior | Posterior deployment cost at true zero | Decision at safe cost $1/20$ |
| --- | --- | --- |
| Uniform on $[0,1/2]$ | At least $1/18$ on **every** record for $n\ge2$ | Choose safety |
| $\alpha=(1-1/U)/2$ with $U-1$ exponential of mean one | Tends to zero in probability | Deploy with probability tending to one |

The [comparison theorem](../RatiSLTExamples/SpeedDecisions.lean) gives the
same disagreement at **any** fixed price strictly between zero and $1/18$.
The first row also works for any uniform interval $[a,1/2]$ with
$0\le a<1/2$.

On every fixed finite menu of rewards, the two experiments have deficiency
tending to zero in both directions. Each reduces to observing the reward
sign, including zero. At zero their record laws even agree exactly at
every sample size. Why can the decisions differ? Under a continuous uniform
reward prior the limiting zero output has probability zero. Prior-averaged
control of posterior error leaves room for distinct behavior at this fixed
truth. The finite records still have positive probability and both
posteriors are well defined there.

## Exact consistency test for any speed prior

Set

$$
w_n(\alpha)=n^{-\max(1/2-\alpha,0)},\qquad
M_k(n)=\int w_n(\alpha)^k\,d\mu(\alpha),\qquad
R_n=\frac{M_3(n)}{M_1(n)}.
$$

The [posterior comparison](../RatiSLTExamples/ZeroMixture.lean) proves
$C_n=\Theta_P(R_n)$ and hence

$$
C_n\xrightarrow{P}0\quad\Longleftrightarrow\quad R_n\to0.
$$

At any desired confidence, positive constant multiples of $R_n$ bound
$C_n$ above and below for all sufficiently large $n$. No density or
regularity is required here. In particular the test allows atoms.

The [width](../RatiSLTExamples/ZeroWindow.lean) is comparable to the
inverse square root of $2+n^{1-2\alpha}$. For every candidate speed
the score at zero is a multiple of the same signed count. One event
therefore controls the likelihood simultaneously over the entire speed
prior. On this event the [two integrals over reward](../RatiSLTExamples/ZeroSlices.lean)
have orders $w_n$ and $w_n^3$. Integrate each of these over the speed
prior before dividing. Averaging the conditional posterior costs directly
would omit the speed-dependent evidence.

### When the usual SLT exponents exist

Let $b\le1/2$ be an upper bound for $\min(\alpha,1/2)$ almost surely.
Consider the loss $K_b(\alpha)=\max(b-\alpha,0)$. Suppose that as
$\varepsilon\downarrow0$,

$$
\mu\{K_b\le\varepsilon\}
\asymp\varepsilon^\lambda(-\log\varepsilon)^{m-1}.
$$

The [speed exponent theorem](../RatiSLTExamples/SpeedExponents.lean)
applies the SLT Laplace estimate at inverse temperature $\log n$ to
the loss $kK_b$. For every positive integer $k$,

$$
M_k(n)\asymp w_n(b)^k(\log n)^{-\lambda}
                   (\log\log n)^{m-1}.
$$

The logarithmic factors cancel. Thus $C_n=\Theta_P(n^{2b-1})$.
At $b=1/2$ this rules out recovery even for a density that vanishes
polynomially at that endpoint. If the prior stays below some $b<1/2$,
the elementary upper bound $R_n\le w_n(b)^2$ already gives consistency
without any sublevel hypothesis.

For a [uniform speed](../RatiSLTExamples/UniformSpeed.lean) on $[a,b]$
with $b\le1/2$, direct integration for $n>1$ gives

$$
R_n=\frac{w_n(b)^2+w_n(a)w_n(b)+w_n(a)^2}{3}.
$$

At $b=1/2$ this deterministic ratio tends to $1/3$. The random posterior
cost has a different limit law.

## The critical distribution

Suppose the speed prior has a bounded density $p$ on $[a,1/2]$ that is
continuous from the left and positive at $1/2$. For a continuous cost
$g$ in $[0,1]$ define

$$
H_g(z)=\int_0^\infty\int_{-1}^1 g(x)
  \exp\!\left(z e^t x-\tfrac12 e^{2t}x^2\right)\,dx\,dt .
$$

The [limit theorem](../RatiSLTExamples/CriticalSpeed.lean) gives

$$
\mathbb E[g(x)\mid A]\ \Longrightarrow\ H_g(Z)/H_1(Z),
\qquad Z\sim N(0,1).
$$

To see the origin of the mixture, write $t=(1/2-\alpha)\log n$.
At fixed $t$ the normalized signal is $e^t x$. The
[exact binary likelihood](../RatiSLTExamples/LocalSpeed.lean) approaches
a Gaussian likelihood in this signal, with the normalized signed count
as its statistic. The [prior density](../RatiSLTExamples/SpeedDensity.lean)
contributes $p(1/2)/\log n$ to leading order in each integral.
A [bound proportional to $e^{-t}$](../RatiSLT/LogScale.lean) controls
large $t$ uniformly on bounded sets of scores. These estimates allow the
[report to vary with sample size](../RatiSLT/MovingReport.lean) when
applying the central limit theorem.

For $g(x)=x^2$, the [limiting function](../RatiSLT/LogGaussian.lean)
lies strictly between zero and $1/3$ at every finite $z$ and tends to
$1/3$ as $z\to+\infty$. Consequently the posterior cost does not converge
in probability to **any** constant.

### Why every record obeys a lower bound

For a continuous nonnegative likelihood $F$ let
$A_k(t)=\int_{-1}^1 x^k F(e^t x)\,dx$. For even $k$ the
[endpoint identity](../RatiSLT/ScaleIdentity.lean) gives

$$
\int_0^T (A_0(t)-(k+1)A_k(t))\,dt
  =(A_0(0)-A_k(0))-(A_0(T)-A_k(T)).
$$

The endpoint terms from the expanding interval cancel when the two
moments are subtracted. Both $e^t A_0(t)$ and $e^t(A_0(t)-A_k(t))$
are nondecreasing. This gives a [finite inequality](../RatiSLT/LogScaleFloor.lean)
for $T>0$ and positive initial mass,

$$
\frac{\int_0^T A_k(t)\,dt}{\int_0^T A_0(t)\,dt}
  \ \ge\ \frac{1}{k+1}\frac{A_k(0)}{A_0(0)}.
$$

For every binary record the initial critical likelihood on $[-1,1]$
lies between $\tfrac12 e^{zx}$ and $e^{zx}$ for its normalized score $z$.
A [symmetric exponential tilt](../RatiSLT/SymmetricTilt.lean) has second
moment at least $1/3$. The two comparisons give the
[uniform lower bound](../RatiSLTExamples/SpeedFloor.lean) $1/18$.

## A speed prior outside the power and log regime

The [second prior in the table](../RatiSLTExamples/ThinSpeed.lean) has

$$
\Pr(\alpha>1/2-\varepsilon)=\exp(1-1/(2\varepsilon)),
\qquad 0<\varepsilon\le1/2.
$$

Every neighborhood of $1/2$ has positive mass. With
$r_k=\sqrt{k\log n/2}$, the exact speed integral becomes

$$
M_k(n)=\int_1^\infty \exp(1-u-r_k^2/u)\,du
  \sim \sqrt{\pi r_k}\,\exp(1-2r_k).
$$

The [Laplace proof](../RatiSLT/InverseLaplace.lean) uses
$u+r^2/u=2r+(u-r)^2/u$ and $u=r+\sqrt r\,t$. The rescaled integrand
converges to $e^{-t^2}$ with an integrable bound. The resulting
[rate](../RatiSLTExamples/ThinRate.lean) is

$$
R_n\sim 3^{1/4}\exp\!\left(-(\sqrt6-\sqrt2)\sqrt{\log n}\right),
\qquad C_n=\Theta_P(R_n).
$$

The leading constant belongs to the deterministic ratio. The proof
also rules out every pair of ordinary power and log sublevel exponents
for this prior at the critical endpoint.
