# Three oscillating frequencies and one calibrated frequency

Take $d_i=(i+1)^{-\alpha}$, $0\le\alpha\le 1/2$, and a fixed interior
signal $u$. Observe a single infinite sequence of choices. Before action
$i$ the observer has already formed the posterior from the first $i$
actions. Write $I_i$ for Fisher information so far and
$w_i=I_{i+1}-I_i=d_i^2/\cosh^2(d_i u)$.

The [verified power-schedule examples](../RatiSLTExamples/FisherRuns.lean)
give the following answers for the **same sequence of decisions**.

| Weight of decision $i$ | Central 95% coverage | Negative posterior preference |
| --- | --- | --- |
| $1$ | Every limit in $[0,1]$ | Every limit in $[0,1]$ |
| $d_i^2$ | Every limit in $[0,1]$ | Every limit in $[0,1]$ |
| $w_i$ | Every limit in $[0,1]$ | Every limit in $[0,1]$ |
| $\log(8+I_{i+1})-\log(8+I_i)$ | Converges to $19/20$ | Converges to $1-1/a$ |

Here a limit in the first three rows means a subsequential limit of
the weighted fraction. Each column holds almost surely. For coverage
use the [posterior rank at the truth](SLT_POSTERIOR_RANKS.md) for any
admissible prior density. For preference take $0<u<1$, uniform latent
amplitude and [prior odds $a>1$](SLT_REWARD_EDGE.md) for reward $-u$
against $1$. For example, $a=4$ gives a calibrated negative preference
frequency of $3/4$.

The contrast between weighting rules remains for $\alpha=0$, when
the first three rules give identical fractions at every positive
sample size. At $\alpha=1/2$ there is a stronger
[restriction on simultaneous limits across prices and odds](SLT_SIGNAL_COUNTS.md).
For $\alpha<1/2$, [every monotone curve](SLT_POWER_CURVES.md)
occurs, including curves with several jumps.

At the [outer radius of a diffuse reward prior](SLT_ENDPOINT_FREQUENCIES.md),
even logarithmic Fisher weighting can give every limiting preference
share. For that construction each price curve has only one jump under
all four rules.

## Adaptive probes

Let the action law use a predictable probe $d_i$ with $|d_i|\le1$.
Under signal $u\in[-1,1]$ the centered sign is
$\xi_i=\operatorname{sign}(A_i)-\tanh(d_i u)$. Pick two more predictable
weights $g_i,j_i$ with $|j_i|\le1$ and
$|j_i|\le|g_i|\le C|j_i|$ for a fixed $C\ge1$. Write

$$
S_n=\sum_{i<n} g_i\xi_i,\qquad T_n=2+\sum_{i<n}j_i^2 .
$$

[`Follows.ae_contrast_support`](../RatiSLT/SignalVisits.lean) proves that
almost surely, if $T_n\to\infty$, then for **every** continuous
$f:[0,1]\to\mathbb R$ with $f(0)=0$, and every $\epsilon>0$, there are
arbitrarily large scales $b$ for which

$$
\left|\frac{S_n}{b}-f\left(\frac{T_n}{b^2}\right)\right|<\epsilon
\quad\text{for all }n\text{ with }T_n<b^2.
$$

The plans are fixed before taking the full-measure event. The target
curves can be chosen on that event. The theorem includes pauses of
arbitrary length and imposes no sample-size rate on $T_n$.

* A [moving interval](../Rati/Learning/TubeMotion.lean) gives a
  nonnegative potential whose conditional mean is at least its
  present value. Near a boundary the inward jump has a guaranteed
  probability and magnitude relative to the clock step.
* [Reinvesting](../RatiSLT/BinaryWager.lean) under the actual binary
  probabilities produces a fair capital process bounded by the
  potential. After reaching zero it stays there. Taking the opposite
  side of disjoint bounded positions proves recurrence without
  independence of the blocks.
* The [comparison estimates](../RatiSLT/ProbeVariance.lean) apply to
  centered binary actions. [The block construction](../RatiSLT/SignalTube.lean)
  uses the clock $T$, so each block can start and finish at random
  observation counts. The score from earlier blocks becomes negligible
  on the new scale. Countably many tests then suffice for all continuous
  targets.

For the [Fisher score](../RatiSLT/FisherWindows.lean), take $g_i=d_i$
and $j_i=d_i/\cosh(d_i u)$. Then $T_i=2+I_i$. A target $f(t)=z\sqrt{t}$
gives long runs near $z$ for $S_i/\sqrt{I_i}$. The discarded initial
fraction of information can be arbitrarily small. The same is true in
squared-probe time because the clocks are comparable.

[`SignalRuns`](../RatiSLT/SignalRuns.lean) transfers this conclusion to
posterior ranks and reward costs. For any bounded adaptive plan with
diverging information the middle two rows of the table apply. For the
ordinary-count row it suffices that the realized probe magnitudes are
nonincreasing. Under a general finite reward prior with mass both at
and beyond $|u|>0$, every strictly interior deployment price has the
same oscillation property.

Run `lake build RatiSLTExamples.FisherRuns` to check the comparison.
