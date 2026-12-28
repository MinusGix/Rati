# When choosing a prior from the record reverses two averages

In the [zero-reward experiment](SLT_PRIOR_RECOVERY.md), adding a latent
model can change the agent's estimate of the cost of deployment. Consider

$$
i_t=\mathbb E[1-Y/A],\qquad j_t=1-\mathbb E Y/\mathbb E A,
$$

where $Y$ is the baseline risk and $A$ the risk with the latent model.
If both weights are fixed before observing the actions, then $i_t>j_t$
eventually at critical latent odds. **Selecting the null weight from
the record can reverse that inequality.** This can happen even when
all permitted null weights tend to zero.

## An example with one score cutoff

Use independent fair signs within a row, deterministic $|d_i|\le1$,
$t=2+\sum_i d_i^2\to\infty$ and standardized score
$Z_t=\sum_i d_i\sigma_i/\sqrt t$. The null, direct and latent signals are
$0,x,xy$. Give them weights $r:1:\rho$. For this example take $\rho=2/t$.

Fix the largest permitted value of $r$ to be $16/\sqrt t$. Compare
two rules for $r$. Each rule uses the same chosen $r$ in $Y$ and $A$.

* Always use the full cap.
* Use zero if $|Z_t|$ is below about $0.769$, and the full cap otherwise.

Here are approximate limits for that cap and several others.
The mean relative change $i_t$ tends to **0.37894** throughout.

| Scaled cap | Cutoff for absolute score | $j_t$ using the full cap | Largest limiting $j_t$ |
| ---: | ---: | ---: | ---: |
| 0 | 1.00000 | 0.33333 | 0.33333 |
| 4 | 0.90004 | 0.27860 | 0.35586 |
| 8 | 0.84174 | 0.25882 | 0.36920 |
| 12.12875 | 0.79935 | 0.24673 | 0.37894 |
| 16 | 0.76869 | 0.23879 | 0.38597 |
| 23.32481 | 0.72466 | 0.22826 | 0.39602 |
| 32 | 0.68637 | 0.21977 | 0.40468 |
| 64 | 0.60119 | 0.20242 | 0.42347 |

The decimals are numerical illustrations. Run
`python3 tools/selection_budget.py --c 2` with SciPy to reproduce them.
The [calculator](../tools/selection_budget.py) checks the roots by
integrating the selected risks directly. The [Lean example](../RatiSLTExamples/AdaptiveAverages.lean)
proves the symbolic limits and the crossover independently.

## The optimal limit

Suppose $t\rho\to c>0$ and the deterministic cap $B_t$ satisfies
$\sqrt t B_t\to a\ge0$. Allow any measurable $0\le r\le B_t$.
These are data-dependent model weights. Their use changes the decision
rule and has no interpretation as a fixed prior Bayesian update.

For $Z\sim N(0,1)$ let

$$
V=1+Z^2,\qquad H=\sqrt{\pi/2}\exp(Z^2/2),\qquad W_a=H/(a+H).
$$

Define $\ell(a)$ as the unique solution in $[1,2]$ of

$$
\mathbb E\min\{V-\ell(a),\ W_a(V-\ell(a))\}=0.
$$

Then [the best achievable mean effect](../RatiSLT/AdaptiveOptimum.lean)
and the [mean relative change](SLT_AVERAGES.md) satisfy

$$
\sup_{0\le r(\cdot)\le B_t}j_t\to\frac{c}{2\ell(a)+c},\qquad
i_t\to m(c)=\mathbb E\frac{c}{2V+c}.
$$

The second limit holds for every sequence of allowed rules. An
[asymptotically optimal rule](../RatiSLT/ScoreOptimum.lean) for the
first uses $r=0$ when $1+Z_t^2\le\ell(a)$ and $r=B_t$ otherwise.
The cutoff is fixed by the scaled cap, independently of $c$.

The [curve](../RatiSLT/AdaptiveCurve.lean) decreases continuously and
strictly from $\ell(0)=2$ toward 1. If $\sqrt t B_t\to\infty$, the
optimal limit is $c/(2+c)$. This endpoint is attainable with the
vanishing cap $B_t=t^{-1/4}$ by the finite-record rule below.

## The exact budget criterion

For each $c>0$, there is a unique $a_*(c)>0$ with

$$
\frac{c}{2\ell(a_*(c))+c}=m(c).
$$

For some fixed $\delta>0$, an allowed sequence of rules can achieve
$j_t\ge i_t+\delta$ eventually **if and only if** $\sqrt t B_t$ is
eventually bounded below by some constant strictly above $a_*(c)$.
This [criterion](../RatiSLT/AdaptiveReversal.lean) also applies to
oscillating budgets. A fixed score cutoff and two choices of weight
suffice whenever a persistent reversal is possible.

## One rule when the latent odds are unknown

The least scaled budget for all positive critical scales is about
**23.32481**. At that budget use the following rule, regardless of $c$.

* If $|Z_t|\le 0.72466$ approximately, use $r=0$.
* Otherwise use $r=a_*(0)/\sqrt t$.

The exact threshold is $\sqrt{h(0)-1}$, where

$$
h(c)=\left(\mathbb E\frac{1}{V+c/2}\right)^{-1}-c/2,
\qquad a_*(c)=\ell^{-1}(h(c)).
$$

This definition extends the crossover to zero by continuity. At zero,
$h(0)$ is the harmonic mean of $V$, approximately 1.52514. At positive
$c$ we have $m(c)=c/(2h(c)+c)$. The
[shifted harmonic mean](../Rati/Learning/ShiftedHarmonic.lean)
increases strictly to $\mathbb E V=2$. Hence the
[crossover](../RatiSLT/UniversalCutoff.lean) decreases strictly to zero.

For any deterministic cap sequence $B_t$, the
[necessary and sufficient condition](../RatiSLT/UniversalPolicy.lean)
for **one rule** to achieve a persistent reversal at every $c>0$ is

$$
\liminf_{t\to\infty}\sqrt t B_t\ \ge\ a_*(0).
$$

Truncate the positive branch of the rule to the available cap. The
odds then vanish uniformly over records. For every deterministic
$\rho_t\ge0$ with $t\rho_t\to c>0$, the [resulting limits](../RatiSLTExamples/UniversalReversal.lean)
are $j_t\to c/(2h(0)+c)>m(c)$ and $i_t\to m(c)$.
The gap depends on $c$ and shrinks at both ends. At $c=0$ the two
limiting fractions coincide, so equality in the budget condition is
compatible with strict reversal at every positive critical scale.

The [general selection theorem](../Rati/Learning/SelectionCrossover.lean)
allows any measurable positive evidence and integrable nonconstant loss
bounded away from zero. At the least universal cap, a selector in the
limiting experiment succeeds for every positive shift precisely when
it keeps full weight below the harmonic mean and the minimum weight
above it, almost surely. Ties are free.

## Is the empirical rule forced?

Yes, up to an error that vanishes **after scaling the odds**. Assume
$\sqrt t B_t\to a<\infty$. Compare any allowed rule $r_t$ with the
score rule $\hat r_t$ that takes $B_t$ when $1+Z_t^2>\ell(a)$ and zero
otherwise. The [agreement theorem](../RatiSLT/ScoreAgreement.lean)
gives, for any one sequence with $t\rho_t\to c>0$,

$$
j_t\to\frac{c}{2\ell(a)+c}
\quad\Longleftrightarrow\quad
\mathbb E\!\left[\sqrt t\,|r_t-\hat r_t|\right]\to0.
$$

Thus optimality at **one** positive critical scale implies optimality at
all of them for the same rule. At $a=a_*(0)$ these are equivalent to
[persistent reversal at every positive critical scale](../RatiSLTExamples/UniversalReversal.lean).
The conclusion permits deviations on rare records. The unscaled distance
would tend to zero for every pair of rules under these caps.

There is also a [test for any proposed rule](../RatiSLT/ReversalTest.lean)
that allows oscillating budgets and selected risks. Let $S$ be the direct
model probability in the baseline and $D$ the direct risk. A persistent
reversal at a given $c>0$ is equivalent to

$$
\limsup_t \frac{\mathbb E[(tD)S]}{\mathbb E S} < h(c).
$$

For reversal at **all** positive critical scales the condition becomes
$\limsup_t \mathbb E[(tD)S]/\mathbb E S\le h(0)$.

### Why near-optimal rules agree

For a loss $V$, let $U$ be an allowed selection probability, $U_*$ the
optimal one, and $v_*$ the minimum selected mean. The
[finite-sample regret identity](../Rati/Learning/SelectionRegret.lean) is

$$
\left(\frac{\mathbb E[VU]}{\mathbb E U}-v_*\right)\mathbb E U
=\mathbb E[|V-v_*|\,|U-U_*|].
$$

Disagreement is cheap near a tie. The [weak limit argument](../Rati/Learning/WeakMargin.lean)
uses the absence of an atom at the limiting cutoff. In the general
[agreement result](../Rati/Learning/SelectionAgreement.lean), evidence
and loss converge jointly in distribution, the limiting evidence is
positive, and scaled odds are bounded. The converse
[transfers the selected risk](../Rati/Learning/SelectionTransfer.lean)
using a uniform second moment for the loss. Neither direction requires
finite mean evidence.

## Why selection changes the answer

The baseline direct posterior mass $S$ lies between its value at the
cap and one. Write $D$ for risk under the direct model alone.
Then $Y=SD$ and the quantity controlling $j_t$ is the selected mean
$\mathbb E[(tD)S]/\mathbb E S$. Reducing $S$ selectively on high-risk
records lowers this ratio. Those records then carry less weight in
$j_t$. Their frequency in $i_t$ is unchanged.

At a finite horizon, [the exact minimizing rule](../RatiSLT/AdaptiveWeights.lean)
uses the two extremes of the budget. Its cutoff for $tD$ is the minimum
selected mean itself. The rule [maximizes $j_t$ up to an additive error](../RatiSLT/AdaptiveRisk.lean)
of at most $\rho(1+\log t+2e^{1/2})$ when $t\ge3$ and $0\le\rho\le1$.

The supporting selection theory allows signed integrable losses.

* [Optimality](../Rati/Learning/SelectionBounds.lean) characterizes every
  minimizer, including the freedom to choose any allowed weight on ties.
* [Stability](../Rati/Learning/SelectionStability.lean) transfers the
  optimal threshold through a distributional limit with a second-moment
  bound, even if the limit has atoms.
* [A varying cap](../Rati/Learning/SelectionBudget.lean) moves the optimum
  toward the essential infimum of the loss.
* [Approximate scores](../Rati/Learning/SelectionError.lean) give an error
  bound without assuming observations stay away from the threshold.

Run `lake build RatiSLTExamples.UniversalReversal` to check both examples.
