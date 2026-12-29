# Posterior ranks under adaptive probing

The mismatch $d_j=j^{-1/2}$ tends to zero. Information still grows,
slowly enough that each new order of magnitude in sample size buys
only a constant amount of information. At any true signal $|u|<1$,
a central 95% equal-tailed posterior region contains $u$ with
limiting frequency 95% when each doubling of offset Fisher
information gets equal weight.

[`critical_coverage`](../RatiSLTExamples/PosteriorRanks.lean)
is a statement about repeated decisions on **one history**. Use
posterior rank membership in $[1/40,39/40]$ as the coverage rule.
The claim concerns a logarithmically weighted frequency. It supplies
neither a fixed-count guarantee nor a confidence sequence valid at
arbitrary stopping times.

## What stays random as information grows?

Use the [score $S_i$, information $I_i$ and weights $w_i$](SLT_FISHER.md)
of a fixed bounded adaptive probing plan. Let $Q_i$ be the posterior
on the scalar signal $v\in[-1,1]$, using the actual actions up to
time $i$. The prior density $f$ is measurable, bounded on this
interval, continuous at the true signal $u$ and positive there.
It can vanish away from $u$.

Set $Z_i=S_i/\sqrt{I_i}$ and write $\Phi$ for the standard normal
distribution function. There is an event of probability one on
which, whenever $\sum d_j^2=\infty$,

$$
Q_i(v\le u)=\Phi(-Z_i)+o(1).
$$

For the posterior mass inside a symmetric interval, the
[endpoint calculation](../RatiSLT/FisherCoverage.lean) gives

$$
Q_i(|v|\le r)=
\begin{cases}
o(1) & 0\le r<|u|,\\
\Phi(-Z_i)+o(1) & r=u>0,\\
\Phi(Z_i)+o(1) & r=-u>0,\\
1+o(1) & r>|u|.
\end{cases}
$$

At $r=u=0$ a density assigns zero mass to the singleton.
For either nonzero boundary and for the one-sided rank at the
truth, the weighted empirical law tends to the uniform distribution
on $[0,1]$. Every point of this interval is a subsequential limit,
including zero and one. In particular, recovery of $u$ leaves real
uncertainty for decisions that turn on which **side** of $u$ the
parameter falls on.

[`NormalSignal.truth_rank` and `magnitude_rank`](../RatiSLT/SignalRanks.lean)
hold for every such density on the same event. If $R_i$ is either
rank, [`strict_curve` and `weak_curve`](../Rati/Learning/RankFrequencies.lean)
give

$$
\sup_{0\le p\le1}
\left|\frac{\sum_{i<n}w_i\,\mathbf1_{R_i<p}}{\sum_{i<n}w_i}-p\right|
\longrightarrow0,
$$

also with $\le$ in place of $<$. Each finite record may use its own
cutoff $p$ when evaluating the whole empirical curve. This does not
permit changing the cutoff separately at each summand.

## The normal approximation behind the calculation

The [deterministic theorem](../RatiSLT/FisherPosterior.lean)
uses bounded probes, $|u|<1$, $I_i\to\infty$ and
$S_i^2/I_i^{3/2}\to0$. These [conditions](../RatiSLT/FisherRegular.lean)
hold almost surely on the growing paths of the feedback plan.
With $m_i=u+S_i/I_i$, the empirical posterior satisfies

$$
\sup_{|g|\le1}
\left|
\int g(\sqrt{I_i}(v-m_i))\,dQ_i(v)-\mathbb E[g(G)]
\right|\longrightarrow0,\qquad G\sim N(0,1).
$$

The supremum ranges over measurable tests. This is a pathwise
Bernstein–von Mises result in total variation. The center is a
theoretical quantity in the proof. Computing $Q_i$ from the
record does not require $u$.

The [divergence estimate](../RatiSLT/FisherExpansion.lean) freezes
curvature at $u$ while allowing both arguments to move. It bounds
the remaining normalized score at $m_i$ even on large excursions.
A [Gaussian envelope](../RatiSLT/FisherKernel.lean) then gives
integrated convergence of the likelihood in local coordinates,
including its normalizing constant. [Posterior stability](../RatiSLT/PosteriorL1.lean)
turns this into uniform control of payoffs. Finally the [Gaussian
rank calculation](../Rati/Learning/NormalRank.lean) converts the
pathwise score frequencies into coverage.
