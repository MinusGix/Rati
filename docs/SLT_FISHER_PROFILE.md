# A sharp profile for action frequency and regret

Consider the [retained sign experiment](SLT_RECORD_INFORMATION.md).
A fraction $v$ of people have signal $-1$, the rest $+1$. The
prior puts mass $p$ at $v=0$ and spreads the rest uniformly over
$[0,1]$. The two actions cost $4Cv$ and $4(1-v)$ on average at
population $v$. Let $R$ be the expected regret of the posterior
action relative to the oracle who knows $v$.

Define an observable property of the decision rule by averaging
its probability of choosing high over a **uniform** population
fraction, even when the learner uses an atom.

$$
 F=\int_0^1 P_v\{\text{posterior chooses high}\}\,dv.
$$

The integral includes the randomness in people and their records.
It measures the fraction of the population interval effectively
assigned to the high action. It does not describe a hard switch
in any one realized data set.

## The result

Let $J$ be the information in the whole design for detecting
contamination at zero. Let $G=\sqrt J$. Use the finite design
and the actual price and prior to compute

$$
 \begin{aligned}
 a &= \frac{G}{1+C}, &
 U &= \log\left(1+\frac{pJ}{(1-p)(1+C)}\right),\\
 m &= \max(a,\sqrt{2U}), &
 b &= m-a.
 \end{aligned}
$$

Assume the information per person $m_i d_i^2$ is bounded, where
$m_i$ is record length and $d_i$ is the mismatch. The sequences
$C\ge0$ and $0\le p<1$ may both vary. Suppose

$$
 G\to\infty,\qquad m\to\infty,\qquad m^3/G\to0 .
$$

Then the [posterior profile](../RatiSLTExamples/FisherProfile.lean)
satisfies

$$
 \boxed{\displaystyle
 GF=m+o(1),\qquad
 \frac{J R}{2(1-p)(1+C)}=1+b^2+o(1+b).}
$$

In particular, the ratio of normalized regret to $1+b^2$ tends
to one even when the price crosses the transition repeatedly.
When $b\to u$ the normalized regret tends to $1+u^2$.
At $p=0$, $b=0$ and the coefficient is exactly one in the limit.
A positive atom can change both the displacement and the mass
$1-p$ multiplying the continuous part of the risk.

The condition on $m$ is local. For example, a bounded price
keeps the oracle cutoff away from zero and is outside this
result. The [all-price rate](SLT_SWITCH_INFORMATION.md) covers
that case.
The [finite-width limit](SLT_TRANSITION_CONSTANT.md) gives
explicit constants in terms of the price and prior odds.

## Proof

The [normalization](../RatiSLTExamples/FisherNormalization.lean)
writes normalized regret as twice the abstract loss $L$ of the
[finite comparison](SLT_FINITE_PROFILE.md). This normalization
uses Fisher information in place of the exposure clock throughout.

1. At oracle cutoff $m/G$ the stake is covered by construction.
   The [centered limit](../RatiSLT/CenteredLimits.lean) gives
   $\min L\to1/2$ by taking a large interval and a small tolerance.
   The half-unit lower bound also applies at $(m\pm d)/G$ for
   each fixed $d>0$, by ignoring the nonnegative endpoint loss.
2. At a fixed stake, moving the oracle cutoff gives the exact
   [identity](../RatiSLT/ActionShift.lean)
   $$
     L_f(a/G)=L_f(m/G)+b^2/2+b(GF_f-m).
   $$
   Applying it at both nearby cutoffs shows that any rule attaining
   the half-unit limit at the center has $GF_f-m\to0$. In particular
   the calibrated optimizer does.
3. [Optimality at both cutoffs](../RatiSLT/CenterComparison.lean)
   bounds the original rule's frequency from above by the calibrated
   frequency. If $b>0$ then $U=m^2/2$. A rule with risk at most
   $4m^2$ has exponentially small error at zero. Transfer that
   error to the interval $[0,2m/G]$. The
   [frequency estimate](../RatiSLT/EndpointFrequency.lean) gives,
   for any fixed $d>0$ and all sufficiently late experiments,
   $$
     m-GF_f\le d+\frac1m+\frac{8E}{d}+16m^3e^{-md/4},
     \qquad E=\sqrt{16Km^3/G}+16Km^3/G .
   $$
   Here $K$ bounds the [likelihood error budget](SLT_COUPLED_LIKELIHOOD.md)
   per unit of Fisher information. This proves the lower bound
   on frequency after sending $d$ to zero.
4. In the identity, bound the optimal risk at the original cutoff
   using the calibrated rule above and the original rule below.
   Both linear coefficients vanish. The resulting
   [remainder estimate](../RatiSLT/RiskProfileLimit.lean)
   handles arbitrarily growing or oscillating displacements
   in the stated range.

The abstract results apply to finite experiments satisfying
`ScoredFamily` with continuous probabilities. The observation
space may change with the horizon.
