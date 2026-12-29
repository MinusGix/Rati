# When a small atom changes a decision rate

A fraction $v$ of people have signal $-1$ and the rest have
signal $+1$. With probability $p$ the population is pure
($v=0$). Otherwise $v$ is uniform on $[0,1]$. We use the
[retained signs](SLT_PREDICTION_VOLUME.md) at exposure
$B=\sum_{i<n}N_i m_i d_i^2$. Information per person
$m_i d_i^2$ is bounded. In the asymptotic examples $B\to\infty$.

Predict a new person's sign. The two expected costs are $4Cv$
for predicting $+1$ and $4(1-v)$ for predicting $-1$.
The oracle switches at $w=1/(1+C)$. Let $R(p,C)$ be the
[Bayes regret](../RatiSLTExamples/SwitchRisk.lean), averaged over
the prior and all observations, relative to the oracle that knows
$v$. Each Bayes rule uses its own prior and price.

## The cost of a shrinking atom

At $C=T=\sqrt B$, take **any sequence** $0\le p\le 1/2$. Then

$$
\frac{R(p,T)}{R(0,T)}=\Theta(1+\log(1+pT)),
\qquad R(0,T)=\Theta(1/T).
$$

[`atom_penalty_rate` and `atom_penalty_diverges`](../RatiSLTExamples/ShrinkingAtom.lean)
give the order and prove that the ratio tends to infinity if and
only if $pT\to\infty$. The bound on $p$ only needs to hold eventually.

| Mass on the pure population | Order of the ratio | Order of Bayes regret |
| --- | --- | --- |
| $0$ or $1/T$ | $1$ | $1/T$ |
| $(\log T)/T$ | $\log\log T$ | $(\log\log T)/T$ |
| $1/\sqrt T$ | $\log T$ | $(\log T)/T$ |
| $1/2$ | $\log T$ | $(\log T)/T$ |

For example, $p=B^{-1/4}$ makes the prior approach the uniform
one in total variation, yet the ratio grows at the full logarithmic
order. Both regrets tend to zero. The comparison varies the prior
used to generate and interpret the data. See
[transferring a rule](SLT_EQUIVALENT_PRIORS.md) for the separate
problem of using the wrong prior.

The [averaged posterior cutoff](SLT_MOVING_ATOM.md) also depends on
the size of a point mass relative to a local volume. That result
averages a posterior cost over records from the distinguished state.
Here we optimize a sign decision and average its regret over the
whole prior.

## Other prices

* With **no atom**, for all $C\ge2$ the
  [sharp order](../RatiSLTExamples/SwitchSlab.lean) is
  $\min\{1/(1+C),(1+C)/B\}$. A high price can make the
  problem cheap even for a rule that never looks at the data.
* For each **fixed** $p<1$, there is a schedule-dependent $k>0$
  such that $C\ge2$ and $C^2\log B\le kB$ eventually imply
  $R(p,C)=\Theta(C/B)$. This [covers](../RatiSLTExamples/SlowSwitchRates.lean)
  all prices $C=B^\delta$ with $0<\delta<1/2$.
* For $0<p<1$ fixed and $1/2\le\delta<1$, the
  [weighted volume result](SLT_REGRET_CORRECTION.md) gives
  $\Theta(B^{\delta-1}\log B)$ instead. At $\delta=1$ the regret
  remains bounded away from zero. See
  [the price threshold](SLT_EQUAL_MEAN_PRIORS.md).

## Finite bounds with a moving prior and price

For $B>0$, $C\ge2$ and $0\le p<1$ put

$$
s=\frac{(1-p)(1+C)}{B},\quad
M=B w^2,\quad U=\log(1+p/s).
$$

Here $s$ is the cost of a squared resolution on the uniform part
of the prior. $M$ is the squared distance of the switch from zero
in resolution units. Define

$$
F_k=s\left[\min(M,1)+\min\{B,(U-kM)_+\}\right].
$$

The [finite inequalities](../RatiSLTExamples/MovingAtom.lean)
are $d F_K\le R(p,C)\le D F_k$ with positive constants $d,D,K,k$
depending only on the schedule. At $p=1$ both sides are taken as
zero and the oracle action is known. The two coefficients of $M$
can differ. These inequalities alone do not locate a sharp constant
in the transition region $U\asymp M$.

[The KL formula](SLT_SWITCH_INFORMATION.md) resolves that remaining
region. It replaces the exposure comparison by a difference of square
roots using the divergence at the actual decision threshold.

At or above $1+C=\sqrt B$ we have $M\le1$, so the bounds
[agree up to constants](../RatiSLTExamples/FastSwitch.lean) with

$$
s\left[M+\min(B,U)\right].
$$

This includes prices much larger than $B$ and priors concentrating
on the pure population. At $C=\sqrt B$ with $p\le1/2$, $s$ is
of order $1/T$ and $M$ is of order one. This gives the first table.

## Proof

1. The [loss for a wrong sign](../RatiSLTExamples/ContaminationSwitch.lean)
   is $4(1+C)|v-w|$. A window of width proportional to
   $\min(w,1/\sqrt B)$ on each side of the switch is
   [hard to distinguish](../RatiSLT/SegmentVariation.lean).
   One side costs at least a constant times its squared width
   after dividing by $4(1+C)$. This gives the first term of $F_k$.
2. For an [affine family of record laws](../RatiSLT/PanelThreshold.lean),
   the score uses each outcome's difference in expected counts
   between the endpoints divided by their sum. Its slope along
   the segment controls the second moment. The test designed for
   $w+a$ has error bounded by $\exp(-b B(v-w-a)^2)$ away from
   that threshold for some $b>0$.
3. For a fixed rule let $I(w)$ be its integrated regret on the
   uniform part divided by $4(1+C)$. The function $I(w)-w^2/2$
   is affine in $w$. The [exact identity](../RatiSLT/ThresholdShift.lean)
   $I(w)+I(w+2a)=2I(w+a)+a^2$ bounds the cost of deliberately
   moving the test. The [upper bound](../RatiSLTExamples/SwitchTradeoff.lean)
   pays order $s(1+B a^2)$ on the uniform part and at most
   $4p\exp(-bB(w+a)^2)$ at the atom.
4. Conversely, if the rule rarely misses at zero, a likelihood
   second moment bound forces it to predict $+1$ with probability
   at least $1/2$ on $[w+a,w+2a]$. This yields a
   [lower bound](../RatiSLT/ThresholdTradeoff.lean) from either the
   miss probability at zero or the cost of errors on this interval.
5. Choose $B a^2$ proportional to the positive part of $U-kM$,
   capped at a constant times $B$. The two constant actions handle
   extreme prior weights. The [lower](../RatiSLT/SwitchEnvelope.lean)
   and [upper](../RatiSLT/SwitchCeiling.lean) calculations need only
   real inequalities.
