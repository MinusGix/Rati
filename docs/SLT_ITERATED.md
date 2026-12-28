# How far above the leading price do decisions keep switching?

In the [adaptive discount experiment](SLT_ANYTIME.md) set
$t=2+\sum d_i^2$, $W=\log\log t$. Write $D$ and $L$ for the
direct and latent posterior means of deployment loss $x^2$.
At zero signal, take any fixed bounded feedback plan.
Almost surely on the histories with $t\to\infty$,

$$
\begin{aligned}
\limsup \frac{tD-2W}{\log W} &= 3,\\
\limsup \frac{W\{\log t\,(\log t\,L-1)-\log(2W)\}}{\log W}
  &= \frac32 .
\end{aligned}
$$

There is a decision consequence at equality. For the two prices

$$
p_D = \frac{2W+3\log W}{t},\qquad
p_L = \frac{1}{\log t}+
      \frac{\log(2W)+\frac32(\log W)/W}{(\log t)^2}
$$

**both learners choose safety infinitely often and both deploy
infinitely often**, strictly, on the same record. Adding an arbitrary
constant $c$ to the direct numerator and $c/(2W)$ to the numerator
of the latent correction preserves this conclusion. Increasing the
coefficient $3$ by any fixed positive amount, and the coefficient
$3/2$ by half that amount, gives eventual deployment by both learners.

See [`Follows.ae_refined`](../RatiSLT/IteratedCost.lean) for the common event
and [`second_endpoints`](../RatiSLTExamples/IteratedPrice.lean) for the
strict comparisons at the displayed prices.

## All finite depths

Start with any row of the following table. Use $p\ge0$, $c\in\mathbb R$,
and let $Y$ be the expression in the right column plus $c$.

| Depth | Boundary before the constant shift |
| --- | --- |
| 0 | $2W+(1+2p)\log W$ |
| 1 | $2W+3\log W+2p\log\log W$ |
| 2 | $2W+3\log W+2\log\log W+2p\log\log\log W$ |

Each row starts at the previous row's critical value $p=1$ and adds
$2p$ times the next logarithm. Use the two safety prices

$$
\frac{Y}{t},\qquad
\frac1{\log t}+\frac{\log(2W)+(Y-2W)/(2W)}{(\log t)^2}.
$$

The [price theorem](../RatiSLTExamples/IteratedPrice.lean) gives
simultaneous deployment infinitely often for every row. Simultaneous
safety recurs exactly for $p\le1$. For $p>1$ both deploy eventually.
One probability-one event covers all finite depths and all the stated
$p,c$ for each fixed plan. The index of the last exception can depend
on the depth, parameters and history.

## An integral test and a simpler series

For any eventually nondecreasing $B(t)\to\infty$, the
[series test](SLT_BOUNDARY.md) is equivalent to finiteness on a tail of

$$
\int^\infty \sqrt{B(t)}\exp[-B(t)/2]\,\frac{dt}{t}.
$$

The [integral theorem](../Rati/Learning/BoundaryIntegral.lean) uses
$x=\log t$ and monotonicity on the tail. It needs no differentiability
of $B$. To see where the critical coefficient comes from, take

$$
B(t)=2W+\log W+2f(W).
$$

For $f$ eventually nondecreasing and $0\le f(x)\le x$ on a tail,
the [penalty test](../Rati/Learning/LogPenalty.lean) reduces convergence
to $\sum_n e^{-f(n)}<\infty$. Indeed, with $dW=dt/(t\log t)$ the
remaining factor $\sqrt{B/W}$ is bounded above and away from zero.
The formal proof uses [Cauchy condensation](../Rati/Learning/TailSeries.lean).

* For $f(x)=p\log x$ this is the ordinary $p$-series.
* Replacing $f(x)$ by $\log x+f(\log x)$ leaves the answer unchanged
  by one more condensation. This gives the
  [recursion](../Rati/Learning/IteratedBoundary.lean) in the table.
* Countably many rational coefficients above one and the critical
  case suffice for the [simultaneous result](../Rati/Learning/IteratedLaw.lean)
  by monotonicity. At each critical value the surplus is unbounded.

## Why the affine latent price works

Let $R=\log t\,(\log t\,L-1)$. The common series test already works
for the transformed level $e^R$ by the [bounded gap](SLT_PEAKS.md).
The new prices compare $Y$ with the tangent
$J=2W+2W\{R-\log(2W)\}$ instead. The [tangent bound](../Rati/Learning/LinearizedBoundary.lean)
is

$$
0\le e^R-J\le (e^R-2W)^2/e^R.
$$

On excursions with $e^R\ge 2W$, eventually $e^R<2W+5\log W$.
The right side therefore tends uniformly to zero on these excursions.
This preserves even fixed additive margins. Away from them, the
one-sided inequality $J\le e^R$ suffices.
