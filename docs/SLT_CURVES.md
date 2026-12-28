# Which deployment curves can two learners share?

Suppose two learners have deployed on **25%** and **75%** of one long
history. Is that gap possible if they use the same data and both know
their own model? With the [prices below](#prices-and-assumptions) it
depends only on which learner has the higher threshold in score units.

Let $x_n(b)$ and $y_n(c)$ be the direct and latent fractions of
deployments after prefixes of lengths $0,\ldots,n-1$. The arguments
$b,c$ shift a common cutoff in raw score units. For a fixed positive
base cutoff, the following table holds on one event of probability
one, simultaneously in both shifts.

| Shifts | Joint subsequential limits of $(x_n(b),y_n(c))$ |
|---|---|
| $b<c$ | $0\le x\le y\le 1$ |
| $b=c$ | $0\le x=y\le 1$ |
| $b>c$ | $0\le y\le x\le 1$ |

Thus the 25% and 75% shares in that order occur to any accuracy on
arbitrarily long prefixes exactly when $b<c$. On those prefixes,
roughly a quarter of decisions deploy under both models, half under
the latent model alone and a quarter under neither. The reverse
disagreement [eventually disappears](SLT_TANGENT.md).

## More than two shifts

An entire curve can be prescribed on **one subsequence**. For example,
both share curves can converge to $F(b)=\max(0,\min(1,b))$, including
for $b$ chosen from the prefix. They can also both converge pointwise
to the constant $1/2$, even though each finite curve runs from zero
to one.

[`ProfilePath.curves`](../RatiSLT/DeploymentCurves.lean) and
[`ProfilePath.uniform_curves`](../RatiSLT/PriceThresholds.lean)
classify every possible pair of limiting curves.

| Mode of convergence | Exactly the possible pairs |
|---|---|
| At each real shift | $(F,F)$ for any nondecreasing $F:\mathbb R\to[0,1]$ |
| Uniformly over the real line | $(F,F)$ for such $F$ continuous, with $F(-\infty)=0$ and $F(+\infty)=1$ |

For pointwise convergence, the value of $F$ at each jump may be
chosen anywhere between the one-sided limits. Both conclusions
allow arbitrary decisions at ties. For a uniform limit the same
subsequence even works [uniformly over tie policies](../RatiSLT/PriceThresholds.lean)
chosen separately on each prefix. There is no claim of a short
waiting time. The [log-clock frequencies](SLT_FREQUENCY.md) use
different weights and do converge along the whole history.

## Prices and assumptions

Use the [zero-signal experiment](SLT_ANYTIME.md) with any bounded
predictable probing plan. Write $d_j$ for its realized mismatches,
$\sigma_j$ for the signed actions, $t_i=2+\sum_{j\le i}d_j^2$ and
$S_i=\sum_{j\le i}d_j\sigma_j$. Fix $a>0$. Use the [slope rule](SLT_TANGENT.md)
with displacements $b$ for the direct learner and $c$ for the latent
learner. At time $t$ the prices for safety are

$$
P_D=\frac{1+a^2+2ab/\sqrt t}{t},\qquad
P_L=\frac{1}{\max(1,\log t-g(a)-g'(a)c/\sqrt t)}.
$$

Each learner deploys when its own posterior cost is strictly lower
than its price and chooses safety when it is strictly higher.
The [critical example](../RatiSLTExamples/DeploymentCurves.lean) uses
$d_j=1/\sqrt j$. The [adaptive theorem](../RatiSLT/CountSupport.lean)
applies whenever $j d_j^2$ is eventually bounded above and bounded away
from zero. The bounds may depend on the realized history. The probability-one
event can depend on the plan and on $a$.

## How the proof works

1. [Change the clock](../RatiSLT/PacedRestart.lean) in the
   [local path theorem](SLT_LOCAL_SUPPORT.md). The target follows
   $2+\log(i+1)$ while the exponential bound uses actual information.
   Truncating the [target increment](../RatiSLT/PacedTrial.lean) to a
   constant times the information increment protects the bound on the
   full tree. On the paths in question a large enough integer constant
   eventually leaves every increment unchanged.
2. A fixed log-count interval can cover all but a small initial
   fraction of the observations. For every continuous profile $f$
   on $[0,1]$, tolerance $\varepsilon>0$ and $\delta>0$, there are
   [arbitrarily large prefixes](../Rati/Learning/CountProfile.lean)
   of length $n$ on which
   $|\,|S_i|-a\sqrt{t_i}-f((i+1)/n)|<\varepsilon$
   whenever $\delta\le(i+1)/n\le1$.
3. For finitely many thresholds $b$, [combine continuous ramps](../Rati/Learning/CountApproximation.lean)
   into a profile that crosses each $b$ near fraction $F(b)$ of
   the prefix. A [diagonal subsequence](../Rati/Learning/CountCurve.lean)
   controls the rational thresholds and all discontinuities of $F$.
   Monotonicity fills in the other points.
4. The [agreement estimate](../RatiSLT/TangentAlignment.lean) transfers
   those score counts to both learners. For continuous limits with
   the stated tails, [finitely many quantiles](../Rati/Learning/QuantileCurve.lean)
   control the entire curve. Conversely each fixed shift ties on a
   vanishing fraction of observations, so the jumps of a finite curve
   [cannot persist at a fixed point under uniform convergence](../Rati/Learning/UniformCountCurve.lean).
