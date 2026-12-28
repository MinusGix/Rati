# Predicting the latent learner’s largest corrections

In the [adaptive discount experiment](SLT_ANYTIME.md), write $D$ and
$L$ for the direct and latent posterior means of the deployment loss
$x^2$, with information $t=2+\sum d_i^2$. Define

$$
A=tD,\qquad R=\log t\,(\log t\,L-1).
$$

At true signal zero, for each bounded feedback plan, almost surely on
growing histories the two costs satisfy

$$
\boxed{A-\exp R\longrightarrow 2
\quad\text{along every subsequence with } A\longrightarrow\infty.}
$$

So the latent correction recovers the direct level to vanishing absolute
error by $A=\exp R+2+o(1)$, even as both grow arbitrarily large. For
bounded subsequences use the [joint limit curve](SLT_SWITCHING.md).
Both statements concern the same record and the uniform priors of the
discount example.

## A decision from the other learner’s report

Let $B$ be any boundary growing to infinity. On the history above, fix
$c>2$. At all sufficiently late times with $A\ge B+c$ the latent
learner chooses safety at price

$$
p=\frac1{\log t}+\frac{\log B}{(\log t)^2}.
$$

Indeed $p<L$ exactly when $\log B<R$. The
[uniform gap estimate](../RatiSLT/PeakSeries.lean) implies $\exp R>B$.
This allows $B$ to depend on the history.

The [upper endpoint](../RatiSLT/LatentPeak.lean) is

$$
\limsup_{n\to\infty}\{R-\log\log\log t\}=\log 2.
$$

At price $1/\log t+(\log\log\log t+b)/(\log t)^2$, $b>\log 2$
therefore gives eventual deployment. For $b<\log 2$, both decisions
occur infinitely often. See the [price theorems](../RatiSLTExamples/PeakPrice.lean).
At $b=\log 2$ the [series test](SLT_BOUNDARY.md) gives both strict
choices infinitely often as well.
The [next term](SLT_ITERATED.md) in the upper envelope for $R$ is
$\frac32(\log W)/W$ with $W=\log\log t$.

## Where the constant two comes from

Let $Z$ be the standardized score and $g(z)=2\,\mathbb E\log |z+G|$
for standard normal $G$. As information grows,

$$
A=1+Z^2+o(1),\qquad R=g(Z)+o((\log\log t)^{-p})
$$

for every fixed natural $p$. The [accuracy bound](../RatiSLT/PathAccuracy.lean)
comes from keeping $g(Z)$ inside the denominator of the latent estimate.
The [score bound](../RatiSLT/ProbeLIL.lean) ensures that multiplying the
second error by any fixed power of $Z$ still gives a vanishing error.

For $|z|\to\infty$,

$$
g(z)=2\log|z|-\frac1{z^2}-\frac{3}{2z^4}+o(z^{-4}).
$$

Consequently on large excursions $R=\log A-2/A+o(1/A)$. One unit of
the gap comes from the posterior variance term in $A$. The second
comes from the first inverse-power term of $g$.

## All finite orders

Put $a_0=1$, $a_{k+1}=(2k+1)a_k$. For any fixed $m\ge0$, on any
subsequence with $|Z|\to\infty$,

$$
|Z|^{2m+2}\left(R-2\log|Z|
  +\sum_{j=1}^m\frac{a_j}{j|Z|^{2j}}\right)
\longrightarrow -\frac{a_{m+1}}{m+1}.
$$

The [Gaussian proof](../RatiSLT/LogShiftSeries.lean) starts from
$u'=1-zu$ for $u=g'/2$. Multiplying the residual after truncation by
the normalizing mass $\sqrt{2\pi}\exp(z^2/2)$ cancels the linear
term. A [derivative comparison](../Rati/Learning/DerivativeRatio.lean)
then gives the first omitted coefficient. To fix the additive constant
in $g$, the [tail proof](../RatiSLT/LogShiftTail.lean) separates an
integrable singularity on $[-1,1]$ from a Lipschitz function. The
[posterior transfer](../RatiSLT/PeakSeries.lean) uses only the fixed
finite expansion requested. No convergence of the infinite series is
assumed.
