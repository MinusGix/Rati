# The decay exponent changes which decisions can coexist

Take a positive signal $0<u<1$ with independent uniform latent amplitude.
Give reward $-u$ prior odds $a>1$ against $1$. For a fixed record, count
how often the posterior mean reward was negative before each action.
Repeat the calculation for every $a$ on exactly the same record.

For $d_i=(i+1)^{-\alpha}$, $0\le\alpha\le 1/2$, each individual fraction
has [every subsequential limit between zero and one](SLT_FISHER_RUNS.md).
Keeping the subsequence common to all odds distinguishes two regimes.

| Probe decay | Possible limiting fractions across all $a>1$ |
| --- | --- |
| $0\le\alpha<1/2$ | Every nondecreasing function into $[0,1]$ |
| $\alpha=1/2$ | One step from zero to one with any value at the jump, including constant zero or one |

For example, with $d_i=(i+1)^{-1/4}$ there are arbitrarily late prefixes
with roughly **25%** negative preferences at odds $2$ and **75%** at
odds $4$. The fractions can approach those targets together. At the
critical exponent $1/2$, if the first tends to $25\%$ the second must
tend to $100\%$. Both exponents give the same [logarithmic Fisher
frequencies](SLT_REWARD_EDGE.md) of $50\%$ and $75\%$, respectively.

## Prices and probability-one quantifiers

Let $0<|u|<1$ and keep the independent uniform amplitude. The finite
reward prior $\mu$ must put positive mass both at $|x|=|u|$ and at
$|x|>|u|$ within $[-1,1]$. Let $C_i$ be the posterior expectation of
$x^2$. Index the safe price by $p\in[0,1]$ using the strictly decreasing
[response $f_\mu(p)$](SLT_REWARD_EDGE.md) of that cost to radial rank.
Write

$$
D_n(p)=\frac{1}{n}\sum_{i<n}\mathbf 1\{C_i<f_\mu(p)\}.
$$

[`power_curves`](../RatiSLTExamples/PowerCurves.lean) works almost surely
for every such prior and target function on the same history, with the
exponent and true signal fixed. The possible pointwise limits of $D_n$
on $0<p<1$ along a single subsequence are exactly

* **Below $1/2$**, all nonincreasing functions into $[0,1]$. At a
  discontinuity any value between the one-sided limits is allowed.
* **At $1/2$**, [a cutoff](SLT_SIGNAL_COUNTS.md) with value one below
  some $r\in[0,1]$, zero above it and an arbitrary value in $[0,1]$ at $r$.

In particular, $D_n$ has a subsequence converging **uniformly on $[0,1]$**
to the logarithmic Fisher curve $1-p$ if and only if $\alpha<1/2$.
This says nothing about the speed of finding such prefixes. For
$u>0$ the [exact finite-history identity](../RatiSLTExamples/EdgeCounts.lean)
for the prior with equal weights at $u,1$ identifies $p=1/a$ with the
negative preference test above. `power_prior_curves` records the result
in reciprocal odds.

## What does the current posterior tell us about past decisions?

Let $q_n$ be the current radial rank, the direct posterior probability
of $[-|u|,|u|]$ under the uniform prior. Compare the ordinary fraction
to the log-Fisher prediction across the whole price range,

$$
E_n=\sup_{0\le p\le1}|D_n(p)-(1-p)|.
$$

[`power_errors` and `power_error_range`](../RatiSLTExamples/PowerErrors.lean)
classify the joint subsequential limits of $(q_n,E_n)$ almost surely.

| Decay | Joint limits $(q,e)$ | Possible limiting errors |
| --- | --- | --- |
| $0\le\alpha<1/2$ | The full square $[0,1]^2$ | $[0,1]$ |
| $\alpha=1/2$ | The graph $e=\max(q,1-q)$ | $[1/2,1]$ |

For the [two equal atoms at $1/2$ and $1$](SLT_REWARD_EDGE.md), take
$u=1/2$. On prefixes where the posterior cost approaches $3/4$, the
rank approaches $1/4$. At critical decay the worst error must approach
$3/4$ as well. Below critical decay every limiting error is possible
at this very same cost. This is `half_errors`.

At critical decay the [difference $E_n-\max(q_n,1-q_n)$ tends to zero](../Rati/Learning/CutoffError.lean).
Consequently the log-Fisher fraction of prefixes with $E_n\le t$
tends to $2t-1$ uniformly over $t\in[1/2,1]$. For example, half the
log-Fisher weight falls on prefixes with errors exceeding **75 percentage
points**. The inner count defining $E_n$ still gives equal weight to
each of the first $n$ decisions.

Below critical decay [`StableSignal.current_and_past`](../RatiSLT/DeploymentError.lean)
allows a prescribed limiting rank **at the same time** as the full
target deployment curve for a countable family of priors. One can
[change a short final segment](../Rati/Learning/FinalScore.lean) of a
continuous score profile to reach any final score. The effect on
all the counted shares tends to zero as the segment shrinks.
[Choosing the curve](../Rati/Learning/ProfileError.lean)
$\min(1,1-p+e)$ gives worst error $e$. A [dense set of price
comparisons](../Rati/Learning/PriceDiscrepancy.lean) controls the
supremum despite possible jumps of the empirical curves.

Run `lake build RatiSLTExamples.PowerErrors` to check these claims.
See [the joint empirical laws](SLT_REPORT_LAWS.md) for the possible
distributions of all earlier report values at any given current cost.

## Why the exponent matters

For $\alpha<1/2$ put $\beta=1-2\alpha$. [Accumulated squared probes](../RatiSLTExamples/PowerClock.lean)
grow like $n^\beta/\beta$. [Fisher information](../RatiSLT/SignalProfile.lean)
has the same power with a positive constant factor. Thus the clock
fraction at relative index $s$ approaches $s^\beta$, uniformly away
from zero. Given a continuous target $g(s)$ for the standardized score,
ask the [adaptive path theorem](SLT_FISHER_RUNS.md) for the raw score
profile $\sqrt{t}\,g(t^{1/\beta})$ in relative Fisher time $t$.
[Undoing the change of clock](../Rati/Learning/PowerProfile.lean)
fits the target along arbitrarily long prefixes, after discarding an
arbitrarily small initial fraction.

[Approximate threshold tests](../Rati/Learning/ThresholdFamily.lean)
only need to agree with the intended decision eventually at every fixed
positive margin. One can fit finitely many shares by continuous ramps,
then handle a dense set and every discontinuity by diagonal selection.
[`NormalSignal.common_deployment`](../RatiSLT/PosteriorCurves.lean)
gives **one subsequence for any countable family of priors**, using
both strict and weak deployment tests at all interior prices. The same
rank index and target curve apply to each prior.

At $\alpha=1/2$, information grows logarithmically. Over any fixed
last fraction of a prefix, the rank eventually moves arbitrarily
little. A price on either side of its limiting value has a forced
decision on almost the entire prefix.

Run `lake build RatiSLTExamples.PowerCurves` to check the classification.
