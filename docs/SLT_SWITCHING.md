# A consistent learner can keep changing its decision

For a deterministic schedule with growing information, the latent
learner deploys at price $1/\log t$ with limiting probability about
[79.87%](SLT_LATENT_PRICE.md). Follow a single history instead. At
that same price the learner **deploys infinitely often and chooses
safety infinitely often**, almost surely. This remains true if past
actions determine how quickly information grows.

[Weighting each doubling of information equally](SLT_FREQUENCY.md)
gives a deployment frequency of about 79.87% along the same growing
history. For [ordinary counts under decreasing mismatch](SLT_RUNS.md),
every fraction from zero to one recurs as a subsequential limit.

## Which prices lead to switching?

Use the [feedback experiment](SLT_ANYTIME.md) at zero signal.
Write $t=2+\sum_{i\le n}d_i^2$ with $|d_i|\le1$. Each multiplier is
fixed by the preceding actions. Under a uniform prior on $x\in[-1,1]$
the direct signal is $x$. The latent signal is $xy$ with independent
uniform $y\in[-1,1]$ fixed across observations. Write $D,L$ for the
respective posterior means of the deployment loss $x^2$.

For each plan there is one probability-one event on which the following
hold whenever $t\to\infty$. All comparisons are strict. A switch in the
table means that both strict choices occur infinitely often.

| Model | Safe price | Eventually safe | Switches | Eventually deploys |
| --- | --- | --- | --- | --- |
| Direct | $b/t$ | $b\le 1$ | $b>1$ | |
| Latent | $1/\log t+b/(\log t)^2$ | $b\le -\gamma-\log 2$ | $b>-\gamma-\log 2$ | |
| Direct | $c\log\log t/t$ | | $0<c\le2$ | $c>2$ |
| Latent | $1/\log t+(\log\log\log t+b)/(\log t)^2$ | | $b\le\log 2$ | $b>\log 2$ |

Here $\gamma$ is Euler's constant. The [series test](SLT_BOUNDARY.md)
settles the equalities in the last two rows, including simultaneous
switching. The safe price changes with information.
At any fixed positive price both learners eventually deploy.

The [switching theorems](../RatiSLTExamples/Switching.lean) use
[`Follows.ae_typical`](../RatiSLT/ProbeOscillation.lean).
For $c>2$ see [`Follows.ae_direct_upper`](../RatiSLT/ProbePath.lean).

## The two costs move together

Let $G$ be standard normal, $g(z)=2\,\mathbb E\log|z+G|$, and define

$$
A=tD,\qquad R=\log t\,(\log t\,L-1).
$$

The finite subsequential limits of $(A,R)$ form exactly the curve

$$
\{(a,g(\sqrt{a-1})): a\ge 1\}.
$$

In particular $\liminf A=1$, $\liminf R=-\gamma-\log 2$, and each
variable is unbounded above. The direct cost has sharp upper scale

$$
\limsup_{n\to\infty}\frac{tD}{\log\log t}=2.
$$

For [unbounded excursions](SLT_PEAKS.md), $A-\exp R\to 2$ along every
subsequence with $A\to\infty$. The upper limit of $R-\log\log\log t$
is $\log 2$.

The [curve theorem](../RatiSLT/ReportPath.lean) uses the moving
approximations $A=1+Z^2+o(1)$ and $R=g(Z)+o(1)$ with
$Z=S/\sqrt t$, $S=\sum_{i\le n} d_i a_i$ for fair signs $a_i$.
A large excursion of either sign forces a crossing of every fixed
level $z\sqrt t$ on the way to an excursion of the opposite sign.
The [bounded-step argument](../Rati/Learning/ScoreCluster.lean) makes
the standardized overshoot arbitrarily small.

### Why the endpoint decisions are strict

* **Direct.** Keeping the fourth moment in the
  [integration by parts](../RatiSLT/MomentFloor.lean) gives
  $1\le(B+3)D-B\,\mathbb E[x^4\mid\text{record}]$ with $B=t-2$.
  The same recurrence gives $(B+5)\mathbb E[x^4\mid\text{record}]\ge 3D$.
  Hence $tD>1$ for every record with $B>5/2$.
* **Latent.** The [relative approximation](../RatiSLT/LatentMargin.lean)
  gives $(\log t-g(Z))L=1+o(t^{-q})$ for every $q<1$.
  With $b=g(0)<0$, multiplying the endpoint price by $\log t-b$
  gives $1-b^2/(\log t)^2$. This is eventually strictly less than
  $(\log t-b)L$, since $g(Z)\ge b$.

## Why sharp excursions survive feedback

The [two-sided law of the iterated logarithm](../RatiSLT/ProbeLIL.lean)
gives the endpoints $\pm\sqrt2$ for $S/\sqrt{t\log\log t}$.
The [upper bound](../Rati/Learning/TimeUniform.lean) uses a sum of
crossing probabilities. The lower bound needs a separate argument.

1. Restrict a likelihood ratio to each [information block](../RatiSLT/ProbeBlock.lean)
   $[r^j,r^{j+1})$, including a probe exactly when its **parent**
   clock lies there. With $M=r^{j+1}-r^j$, a completed block collects
   between $M-1$ and $M+1$ squared mismatch.
2. For the block likelihood ratio $Q_u$ against fair data, choose
   $u=\beta\sqrt{\log(j+1)/M}$, $v=\varepsilon u$. The [bet](../RatiSLT/ProbeBet.lean)
   $F_j=1-(Q_u-(Q_{u-v}+Q_{u+v})/4)/(j+1)$ starts at
   $1-1/(2(j+1))$. If $(1+5\varepsilon)\beta^2\le2$ and $j$ is
   large, it stays nonnegative. A completed block with $F_j<1$
   requires an [increment](../RatiSLT/BlockTilt.lean) of at least
   $(1-4\varepsilon)\beta\sqrt{M\log(j+1)}$ in $S$.
3. At most one factor changes at each node. Every finite product of
   these bets therefore preserves conditional expected capital. The
   [initial products](../RatiSLT/BinaryCapital.lean) on each tail tend
   to zero. The chance that every sufficiently late factor eventually
   stays at least one is zero.
4. [Large increments recur](../RatiSLT/BlockRecurrence.lean). Take $r$
   large enough to control the starting score by the upper bound.
   Let $\varepsilon$ decrease and $\beta$ approach $\sqrt2$. Reversing
   all probes gives the negative excursions under the same fair law.
