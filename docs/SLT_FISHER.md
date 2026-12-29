# Gaussian score frequencies on one adaptive history

A demonstrator chooses $a_j\in\{-1,1\}$ after observing a probe
$d_j\in[-1,1]$. At signal $u\in[-1,1]$, the conditional mean action
is $\tanh(d_j u)$. The probe may depend on all earlier actions.

Fix the plan and the true signal. Define the score, conditional
Fisher information and standardized score after $i$ actions by

$$
S_i=\sum_{j=1}^i d_j(a_j-\tanh(d_j u)),\qquad
I_i=\sum_{j=1}^i d_j^2\operatorname{sech}^2(d_j u),\qquad
Z_i=S_i/\sqrt{I_i}.
$$

Use $Z_i=0$ while $I_i=0$. Weight the prefix ending at $i$ by

$$
w_i=\log(8+I_{i+1})-\log(8+I_i).
$$

Each doubling of $8+I$ gets equal weight. For a given candidate
$u$, the weight is known before action $i+1$. The calibration
claim is at the **true** $u$. It does not require the learner to
know $u$, and it does not justify substituting an estimate for it.

## Limit law

[`Follows.ae_normal_signal`](../RatiSLT/NormalSignal.lean) gives
one event of probability one. On every history in this event with
$\sum_j d_j^2=\infty$, for every standard normal continuity set $A$,

$$
\frac{\sum_{i<n} w_i\,\mathbf 1_{Z_i\in A}}
     {\log(8+I_n)-\log 8}
\longrightarrow \Pr(G\in A),\qquad G\sim N(0,1).
$$

All moments converge too. Every real number is a subsequential
limit of the score and both signs have arbitrarily large excursions.
This applies even at the endpoints $u=\pm1$. It includes probes
$d_j=j^{-1/2}$, for which $I_n$ grows logarithmically, and plans
that [decide from the data](SLT_FINITE_HISTORY.md) whether to keep
gathering information. It makes no claim on the finite-information
branch. A count of actions and a logarithmic average can behave
[very differently](SLT_RUNS.md).

## Why the choice of clock is justified

Write $x_j=d_j(a_j-\tanh(d_j u))/2$ and let
$y_j^2=d_j^2\operatorname{sech}^2(d_j u)/4$ be its conditional second
moment. Both increments have magnitude at most one. The offset of
eight comes from using the clocks

$$
V_i=2+\sum_{j\le i}x_j^2,\qquad
T_i=2+\sum_{j\le i}y_j^2=(8+I_i)/4.
$$

1. [Predictable changes of the log odds](../RatiSLT/AdaptiveContrast.lean)
   give time-uniform bounds for centered action sums. Both possible
   [score magnitudes](../RatiSLT/WeightedScore.lean) dominate a fixed
   positive multiple of the probe magnitude. Thus the observed squares
   supply a clock for any predictable transform of the score.
2. [Self-normalization](../Rati/Learning/SelfNormalizedLimit.lean)
   gives Gaussian moments for $\sum_{j\le i}x_j/\sqrt{V_i}$ under
   the increments of $\log V$. This part uses only line-crossing
   bounds for the increments and their predictable power transforms.
3. In the [binary model](../RatiSLT/FisherClock.lean),
   $x_j^2-y_j^2=-d_j\tanh(d_j u)x_j$. Hence the same method controls
   both the discrepancy of the clocks and the discrepancy of their
   increments weighted by powers of the current score.
4. [Changing weights](../Rati/Learning/ChangeWeights.lean) and
   [replacing the clock](../Rati/Learning/PredictableClock.lean)
   transfer every moment to $\log T$ and remove the offset in
   the score denominator. The ratio $T_i/V_i\to1$ controls the
   normalization. The weighted discrepancy bound is what allows
   replacing the sampling weights even when individual increments differ.
5. [Recurrence](../Rati/Learning/OccupationSupport.lean) follows
   from the positive limiting mass of each open interval.

The events may depend on the plan and on the true signal. At zero
signal the [earlier result](SLT_FREQUENCY.md) also gives the joint
law of two scaled posterior costs with a different initial offset.
