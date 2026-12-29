# How much can an ambiguous choice cost?

A survey will be used to choose one of two actions. Suppose two
populations would make opposite choices and lose exactly the same
amount if they chose wrongly. How high can those stakes be while the
two populations still produce similar records?

Call the answer $B$. With $R$ denoting the largest Bayes regret over
priors, the [finite-sample theorem](../RatiSLT/BalancedRisk.lean) is

$$
\boxed{B/8\ \le\ R\ \le\ B.}
$$

**Both constants are sharp.** One bit attains the lower bound.
One increasingly expensive action makes the ratio $R/B$ approach one
before we see any observations. All constants hold at each sample
size even if the payoffs change with the design.

## What to optimize

A truth $x$ determines a gap $g(x)=u(x,1)-u(x,0)$. Regret is zero
for an optimal choice and $|g(x)|$ for a mistake. Conditional on $x$,
all records are independent. Panel $i$ has $N_i$ people, each with
finite record law $p_{i,x}$. A record can be a person's entire
history. Dependence inside a record is allowed.

Work on a nonempty compact space of truths closed under continuous
mixing. Both the gap and each record probability must be continuous
and affine under mixing. A term added to both payoffs cancels.
For a population of latent traits the mixture is a mixture of
populations, with each new person drawn independently.

Compute the triangular discrimination of **expected counts**, with
$0/0$ contributing zero.

$$
D(x,y)=\sum_i N_i\sum_a
\frac{(p_{i,x}(a)-p_{i,y}(a))^2}{p_{i,x}(a)+p_{i,y}(a)}.
$$

Then [maximize one common stake](../Rati/Learning/BalancedMargin.lean)

$$
B=\max\bigl(\{0\}\cup
\{r\ge 0:\ \exists x,y,\ g(x)=r,\ g(y)=-r,\ D(x,y)\le 2\}\bigr).
$$

A universally optimal action gives $B=0$. In a finite population
model the variables can be two probability vectors, with linear
constraints and a convex quadratic-over-linear cost. This avoids
enumerating all combinations of observed records. The formal result
proves existence of a rule. It does not implement a numerical solver.

[The same discrimination budget also tests whether one survey can simulate another](PARITY_STREAM.md#a-test-that-works-on-other-instruments). The number of people and the instruments may change. A joint simulation within one percent in total variation must retain at least 64% of the target budget on each pair with target budget at least $1/2$.

The [earlier comparison](SLT_BINARY_RATES.md) takes the smaller of
two opposite stakes under $D\le1$. Call that quantity $H$. Then
$H\le B\le\sqrt{2}H$. For the first inequality move into the segment
until the stakes match. For the second move both endpoints of a
balanced pair towards their midpoint, scaling the stakes by
$1/\sqrt{2}$ and the distance by $1/2$. In particular the upper
bound $2H$ improves to $\sqrt{2}H$.

## Why this particular cutoff works

**A prior that forces mistakes.** Take an attaining pair with $B>0$.
The pair itself can be perfectly distinguishable. Move each endpoint
one quarter of the way towards the other. The gaps become $\pm B/2$.
The denominators in $D$ stay fixed while the numerators fall by a
factor of four. Now $D\le1/2$. The full product laws have total
variation distance at most $1/2$, so equal prior odds force error at
least $1/4$. Multiplying by the new stake gives $B/8$. This
[one pair](../Rati/Learning/BalancedPair.lean) works against every
decision rule.

**A rule that works for every truth.** Fix $r>B$. If one side has
no stakes at least $r$, choose the other action. Otherwise take any
$x,y$ with $g(x)\ge r$ and $g(y)\le-r$. The two interior levels at
$\pm r$ have distance greater than two. By
[contraction along the segment](../Rati/Learning/OpposedGaps.lean),
$$
 2\,(g(x)-g(y))\le 2r D(x,y).
$$
The factor of two cancels. This is where the choice of cutoff matters.

[Convex minimax](../Rati/Math/TriangularDual.lean) now supplies one
[score table](../Rati/Learning/OpposedScore.lean) with entries in
$[-1,1]$ and an intercept $c$. Let $Z$ be the sum of individual
scores, $V$ the sum of their second moments. Independence gives
$\operatorname{Var}(Z)\le V$. At stake $a=|g|\ge r$ the mean of
$c+2rZ$ has the correct sign and magnitude at least $a+rV$.
Threshold the observed sum at zero. Its expected regret obeys
$$
 a\,\Pr(\text{mistake})\le \frac{4ar^2V}{(a+rV)^2}\le r.
$$
At a smaller stake the same bound holds automatically. There are
only finitely many decision tables on the observations, so some
[threshold rule](../Rati/Learning/BinaryRule.lean) works at the
endpoint $B$, including $B=0$.

Together these arguments place both the worst Bayes regret and the
best deterministic worst-case regret in the same interval. A single
equal-weight prior on two truths attains at least one eighth of the
worst Bayes regret. The proof leaves open the best factor for that
comparison between priors.

## Two checks on sharpness

### One bit gives the lower constant

Let $m$ be the mean of a distribution on $[-1,1]$. Offer payoffs
$m$ and zero. A single bit is true with probability $(1+m)/2$.
The endpoints $m=\pm1$ show $B=1$. They give opposite bits with
certainty. The hard pair has means $\pm1/2$ instead.

Copying the bit has regret $|m|(1-|m|)/2$, at most $1/8$. The lower
bound gives equality for worst Bayes regret. The
[Lean example](../RatiSLTExamples/MarginSharp.lean) verifies the
whole experiment, including the law and the risk of copying.

### Extreme prices give the upper constant

Use [sign prediction](SLT_PREDICTION.md) at positive price $c$.
Without data the payoff gap ranges from $-4c$ to $4$.
The [exact baseline](SLT_RELATIVE.md) and the
[balanced margin](../RatiSLTExamples/PredictionMargin.lean) give

$$
 R_0=\frac{4c}{1+c},\qquad B_0=4\min(1,c),\qquad
 \frac{R_0}{B_0}=\frac{\max(1,c)}{1+c}.
$$

At $c=99$ the ordinary gap modulus is $400$, the balanced margin
is $4$, and the worst Bayes regret is $3.96$. Increasing the price
can make the ordinary modulus overstate regret by any prescribed
factor. The ratio to the balanced margin tends to one.

## Using the result

For a concrete comparison, two [equally economical parity records](PARITY_FROZEN.md#a-decision-that-separates-the-two-records)
give very different decisions about a change in noise. The two-point
argument applies directly to their finite laws. An unbiased gate score
gives a sharper upper bound for this task, enough to establish a strict
separation even with a factor of 43 in sample size.

For retained data, [`Schedule.balanced_bounds`](../RatiSLT/PooledBalance.lean)
gives the pointwise inequalities. `Schedule.balanced_rate` allows
a new gap at every horizon. The [prediction example](../RatiSLTExamples/PredictionMargin.lean)
uses $g=2(1+c)M_1-(c-1)(1+M_2)$ and allows arbitrary price sequences.
When the no-data risk can vanish, [normalize by that risk](SLT_RELATIVE.md)
to measure the fraction removed by observing people.

For context, [Goldenshluger, Juditski and Nemirovski](https://arxiv.org/abs/1311.6765)
study convex testing, [Juditsky and Nemirovski](https://arxiv.org/abs/0908.3108)
study estimation of linear functionals and [Yata](https://arxiv.org/abs/2111.04926)
studies minimax regret for decisions between two policies.
The calculation here uses finite independent records, a
stake-dependent error cost and a single bounded score per record.

```sh
lake build RatiSLT.PooledBalance RatiSLTExamples.MarginSharp RatiSLTExamples.PredictionMargin
```
