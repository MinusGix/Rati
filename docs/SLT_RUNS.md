# How long can a learner keep making the same decision?

At $d_i=1/\sqrt i$ the demonstrator approaches the correct discount,
and a learner who retains the history learns the reward at zero.
At the leading safety price $1/\log t$, count how often the latent
learner deploys over the first $n$ decisions. On almost every record
some arbitrarily long prefixes have fewer than 1% deployments, and
others have more than 99%. **Every share in $[0,1]$ is a subsequential
limit.** The same record has a [logarithmically weighted frequency](SLT_FREQUENCY.md)
of about 79.87%.
When individual steps vanish, a [local path theorem](SLT_LOCAL_SUPPORT.md)
also controls distances to a moving threshold in raw score units.

## Three ways of counting

Use the [fair feedback experiment](SLT_ANYTIME.md). After $i$ actions,
the next mismatch $d_{i+1}$ is known. Write $t_i=2+\sum_{j=1}^i d_j^2$
and denote the two posterior means of $x^2$ by $D_i,L_i$. Each row
uses the same deployment rule $L_i<1/\log t_i$ for $0\le i<n$.

| Weight at count $i$ | Subsequential limits of the weighted fraction | Assumptions |
|---|---|---|
| $\log t_{i+1}-\log t_i$ | One number in $(0.798662,0.798663)$ | Any growing record on the full-measure event |
| $t_{i+1}-t_i=d_{i+1}^2$ | $[0,1]$ | Same |
| $1$ | $[0,1]$ | Also require nonincreasing $|d_i|$ |

Here $|d_i|\le1$ and growing means $t_i\to\infty$. The event is
for each fixed plan. [`power_frequencies`](../RatiSLTExamples/DecisionCounts.lean)
gives all three results together for $d_i=i^{-\alpha}$, $0\le\alpha\le1/2$.

The last two rows extend to every fixed price parameter in the
[switching regime](SLT_SWITCHING.md). For $D_i<a/t_i$ the criterion
is $a>1$. For $L_i<1/\log t_i+b/(\log t_i)^2$ it is
$b>-\gamma-\log 2$. At and below each endpoint, the corresponding
learner eventually chooses safety.

There is also a consequence for disagreement. Let $p,q$ be the two
[limiting deployment frequencies](SLT_FREQUENCY.md) on the log clock.
If $p>q$, direct deployment alone has all subsequential frequencies
on the information clock, and on the ordinary clock under the third
row's assumption. Latent deployment alone is eventually impossible.
If $q>p$, interchange the learners. These strict-gap results use
[an interval of scores](../RatiSLT/WindowFrequency.lean) where the
limiting recommendations differ.
For equal limiting frequencies, [matching prices](SLT_ALIGNMENT.md)
give vanishing disagreement by information, and by ordinary counts
for subcritical power schedules.

## A path theorem behind the result

Write $S_i=\sum_{j=1}^i d_j a_j$ and $Z_i=S_i/\sqrt{t_i}$. For
$r_j=\exp(10\cdot2^j)$, [`Follows.ae_universal`](../RatiSLT/ProbeVisits.lean)
proves the following on one event of probability one whenever
information grows. For every continuous $f:[0,1]\to\mathbb R$ with
$f(0)=0$ and every $\varepsilon>0$, infinitely many $j$ satisfy

$$
\left|\frac{S_i}{r_j}-f\!\left(\frac{t_i}{r_j^2}\right)\right|
<\varepsilon \quad\text{for every }i\text{ with }t_i<r_j^2.
$$

This controls every observed point of a whole rescaled history.
Take $f(u)=z\sqrt u$. Then for any desired accuracy and any $\delta>0$,
there are arbitrarily late [windows](../Rati/Learning/ScoreWindows.lean)
$[i,k)$ where $Z$ stays near $z$ and $t_i\le\delta t_k$.

A decision that is stable near $z$ occupies nearly all of those windows.
For weights $w_n\in[0,1]$ with diverging total $M_n=\sum_{i<n}w_i$,
a sufficient condition for the windows to dominate the average is

$$
M_i/t_i\le M_k/t_k \quad(i\le k).
$$

It holds for information increments since $M_n=t_n-2$. For ordinary
counts with nonincreasing squared mismatches, $t_n/n$ decreases.
[`ClockWeights.frequencies`](../Rati/Learning/ClockWeights.lean)
uses two scores supporting opposite decisions. Once both endpoint
frequencies recur, [vanishing jumps](../Rati/Learning/FractionPath.lean)
give every intermediate frequency. The logarithmic weights give a
decreasing ratio eventually, so this argument does not apply to them.

## Proving recurrence under feedback

* On the block $[r_j,r_j^2)$ of information, rescale the increment of
  score by $r_j$ and that of information by $r_j^2$. The upper endpoint
  is exactly $r_{j+1}$. Only probes with a parent clock in the block
  participate, including the last step crossing its upper end.
* For a $K$-Lipschitz target and inverse tolerance $a\ge1$, multiply the
  tracking error by $a$ to get $x$. In one step $x$ changes by $\pm d-v$,
  where $|v|\le Kd^2$. A [one-step inequality](../Rati/Learning/TubePotential.lean)
  for $\phi(x)=(\max(0,1-x^2))^2$ gives
  $2\phi(x)\le e^{16(2K+4)^2d^2}(\phi(x+d-v)+\phi(x-d-v))$
  for sufficiently small steps.
* Multiplying by the accumulated exponential factor produces a
  [bounded potential](../RatiSLT/ProbeTube.lean) with conditional
  mean at least its current value. A [fair bet](../RatiSLT/BinaryPotential.lean)
  below this potential stays zero after any exit. The disjoint
  block recurrence argument gives infinitely many whole blocks
  without exits. It never assumes independence of the blocks.
* The [earlier history](../Rati/Learning/TubePath.lean) is negligible
  on this scale by the time-uniform score bound. A
  [countable family of Lipschitz approximations](../Rati/Learning/TubeTargets.lean)
  extends the assertion to all continuous target paths simultaneously.
