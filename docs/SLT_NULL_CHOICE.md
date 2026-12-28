# When can an unlikely model change the action?

A learner can receive extremely little evidence for a model on **every
possible record**, yet including that model reverses the decision on
almost every record at a suitable price. Even averaging the cost over
records can miss this sensitivity.

Consider the [discount experiment](SLT_VANISHING.md) with known
multipliers $|d_i|\le1$ and $t=2+\sum_i d_i^2\to\infty$. The learner
gives the following three models prior odds $r:1:\rho$, with fixed
$r>0$ and $\rho\ge0$ allowed to change with the horizon.

| Model | Signal | Cost of deployment |
| --- | --- | --- |
| Null | $0$ | $0$ |
| Direct | $x$ | $x^2$ |
| Latent | $xy$ | $x^2$ |

The continuous coordinates are independent uniforms on $[-1,1]$.
The null generates the data. Each action is fair. This adds an
[exact zero-reward hypothesis](SLT_SPIKE.md) to the
[direct and latent comparison](SLT_MODEL_CHOICE.md). The three models
use the same record.

## The two tests

Let $Y$ be the posterior cost using only the null and direct models
and $A$ the posterior cost using all three. The denominator in each
comparison below is the cost of the full model average. Write

$$
I=1-\frac{Y}{A},\qquad
J=1-\frac{\mathbb E Y}{\mathbb E A}.
$$

The expectations use the fixed null sampling law. In general
$J\ne\mathbb E I$. Each entry in the [table of thresholds](../RatiSLTExamples/NullTransition.lean)
is an equivalence.

| Quantity | Tends to zero exactly when | Tends to one exactly when |
| --- | --- | --- |
| $I$, in probability | $\rho t\to0$ | $\rho t\to\infty$ |
| $J$ | $\rho t/\log t\to0$ | $\rho t/\log t\to\infty$ |

For $I$ the test extends to nonnegative odds selected from the same
record. In that case the conditions on $\rho t$ are in probability.
For $J$ the prior odds are deterministic at each horizon. No
independence is needed between records at different horizons.

For [the full record-level cost](SLT_RECORDS.md), a single observed
score gives a relative approximation uniformly over both prior odds.

[Calibrating disagreement](SLT_DISAGREEMENT.md) gives the full
sampling law at the record threshold and the safety price most likely
to make the two decisions differ.

## The mean at the boundary

For every $c\ge0$ the [exact transition](../RatiSLTExamples/MeanProfile.lean) is

$$
J\longrightarrow\frac{3c}{2+3c}
\quad\Longleftrightarrow\quad \frac{\rho t}{\log t}\longrightarrow c.
$$

For example at $\rho=\log(t)/t$ the increase accounts for 60% of
the full mean cost. The relative change on individual records
still tends to one in probability. Both costs tend to zero.

The [averaged posterior cutoff](SLT_CUTOFF.md) gives
$\mathbb E Y/\mathbb E S\sim\log(t)/(3t)$, where $S$ is direct
posterior probability in the two-model comparison. Substituting in
the bounds below gives a vanishing absolute error in approximating
$J$ by $3\rho t/(2\log t+3\rho t)$ for arbitrary deterministic odds.

## One weight and one price

Set

$$
\rho=\frac{\sqrt{\log t}}{t},\qquad
s=t^{-3/2}(\log t)^{1/4}.
$$

Now $I\to1$ in probability, while $J\to0$. Moreover
[the posterior odds](../RatiSLTExamples/NullReversal.lean) of latent
against direct tend to zero uniformly in the action record.
Consequently the posterior probability of latent also tends to zero
uniformly. Nevertheless the [strict decision comparison](../RatiSLTExamples/NullPrice.lean)
is

$$
\Pr\{Y<s<A\}\longrightarrow1 .
$$

Omitting the latent model therefore favors deployment. Including it
favors paying for safety. The price goes to zero. Under the actual null,
deployment has cost zero, so the reversal by itself establishes no
benefit of model averaging at this truth.

For retained probes with $d_i=i^{-1/2}$ one can read the scales using
$t=2+\sum_{i=1}^n1/i$. The record and mean thresholds then have orders
$1/\log n$ and $\log\log n/\log n$.

## Why averaging moves the threshold

Write $S$ for direct posterior probability using only the null and
direct models, $K$ for latent evidence divided by direct evidence, and
$D$ for the conditional cost inside the direct model. All depend on
the record. The [exact identity](../RatiSLT/ProductAtom.lean) is

$$
Y=SD,\qquad (1+\rho SK)A=Y+\tfrac{\rho}{2}(S-Y).
$$

It follows by integrating the square cost in the
[product model](../RatiSLT/ProductOdds.lean). At $\sum_i d_i^2\ge1$,
the [uniform factor bound](../RatiSLT/ProductProbe.lean) gives
$K\le U=\tfrac12\log t+e^{1/2}$. Thus

$$
Y+\tfrac{\rho}{2}(S-Y)\le(1+\rho U)A,\qquad
A\le Y+\tfrac{\rho}{2}S.
$$

These [linear bounds](../RatiSLT/ModelEffect.lean) also hold for
the three means, without factoring an expectation of a product.
For $z=Y/S$ and $(1+2U)z\le1$ they imply

$$
\left(1-(1+2U)z\right)\frac{\rho}{2z+\rho}
\le I\le\frac{\rho}{2z+\rho}.
$$

The same inequality holds for $J$ with $z=\mathbb E Y/\mathbb E S$.
The [two scales](../RatiSLTExamples/NullScales.lean) differ because

$$
\frac YS=D=\Theta_P(1/t),\qquad
\frac{\mathbb E Y}{\mathbb E S}
=\frac{\Theta((\log t/t)^{3/2})}{\Theta((\log t/t)^{1/2})}
=\Theta(\log t/t).
$$

In both cases $Uz$ vanishes in the relevant mode of convergence.
The [transition argument](../RatiSLT/ModelEffectPhase.lean) only needs
these orders. The [high-probability filter](../Rati/Learning/HighProbability.lean)
and [random scale lemmas](../RatiSLT/ProbabilityComparison.lean) justify
using the comparison even when the odds depend on the record.

Run `lake build RatiSLTExamples.NullPrice` to check this example and its dependencies.
