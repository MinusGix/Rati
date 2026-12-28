# Matching decisions at the square-root scale

Consider the [direct and latent learners](SLT_IRRATIONALITY.md) on the
same fair history, with $d_j=1/\sqrt j$ and $t=2+\sum_{j\le n}d_j^2$.
Suppose that a direct learner raises its price for safety. How far
should a latent learner move its own price to keep the decisions aligned?

For a fixed $a>0$ let $g(a)=2\,\mathbb E\log|a+G|$ with $G$ standard
normal. Take the two prices

$$
P_D(t)=\frac{1+a^2+u/\sqrt t}{t},\qquad
P_L(t)=\frac{1}{\max(1,\log t-g(a)-v/\sqrt t)}.
$$

The maximum only matters for early observations. Each learner deploys
when the posterior cost is below its price. We count every tie as a
possible disagreement. Each decision after $i=0,\ldots,n-1$ observations
gets equal weight.

## The matching rule

For almost every history the ordinary fraction of disagreements or
ties tends to zero **if and only if**

$$
v=\frac{g'(a)}{2a}\,u.
$$

When the equation fails, the fraction has every subsequential limit
in $[0,1]$. The direction has a simple interpretation. Divide the
price shifts by the slopes of their respective limiting reports,

$$
b=\frac{u}{2a},\qquad c=\frac{v}{g'(a)}.
$$

* For $b<c$ the latent learner alone deploys with every subsequential
  frequency. A direct deployment, even with a tie, eventually implies
  strict latent deployment.
* For $c<b$ the direct learner alone deploys with every subsequential
  frequency. The reverse implication holds with the roles exchanged.

The [critical example](../RatiSLTExamples/TangentPrices.lean) proves
the rule for every pair $(u,v)$ on one event for each fixed $a>0$.
The [adaptive version](../RatiSLT/TangentBoundary.lean) holds for a
bounded predictable plan whenever its realized squared mismatches
are eventually bounded above and below by positive multiples of $1/j$.
The agreement bound is [uniform](../RatiSLT/TangentAlignment.lean)
over $a\ge\delta>0$ and $b=c$ in any fixed bounded interval. The
uniform statement keeps one choice of the pair throughout a prefix.
The [full joint limit set](SLT_CURVES.md) describes which shares of
deployment can occur together at all displacements.
At the [zero cutoff](SLT_ORIGIN.md) both slopes vanish and a
squared-score comparison gives the replacement rule.

## The power threshold

Keep $u=0$ and replace $v/\sqrt t$ by $k/t^r$ in the latent price.
For every real $r$ and $k$, [`BoundaryPath.power_iff`](../RatiSLT/TangentShifts.lean)
gives vanishing disagreement exactly for $k=0$ or $r>1/2$. Otherwise
the limit set is $[0,1]$. For $r\le 0$ the maximum in the price formula
can stay active. This result concerns ordinary counts. Weighting by
[information](SLT_ALIGNMENT.md) or on the [log clock](SLT_FREQUENCY.md)
can give different limits.

## Why the slopes matter

1. Put $Y_i=|S_i|-a\sqrt{t_i}$, where $S_i=\sum_{j\le i}d_j\sigma_j$
   and $\sigma_j$ is the signed action. Both comparisons become
   [score cutoffs](../Rati/Learning/DecisionCutoff.lean) on $Y_i$, at
   $b$ and $c$. The [Gaussian log moment](../RatiSLT/LogShiftTaylor.lean)
   has strictly positive derivative at $a>0$ and a global quadratic
   error bound. At $a+b/\sqrt t$ the [linear approximation](../RatiSLT/TangentPrice.lean)
   costs at most $2b^2/t$ on each report scale.
2. At $b=c$, late disagreements require
   $|Y_i-b|\le1/(2\log^2 t_i)$. On a bounded information interval one can
   [freeze the intercept](../Rati/Learning/OffsetOccupation.lean)
   by adding $b/\sqrt{t_{\rm start}}$ to $a$. The other half of the
   band covers the drift. The [local occupation estimate](SLT_RECIPROCAL.md)
   makes these counts negligible.
3. At $b\ne c$, [local path support](SLT_LOCAL_SUPPORT.md) gives
   arbitrarily late intervals of any fixed information length with
   $Y_i$ strictly between the cutoffs, away from both. It also gives
   intervals below both cutoffs. Either type can account for almost
   the entire history by count. A single new observation changes the
   fraction by at most $1/(n+1)$, giving all intermediate limits.
