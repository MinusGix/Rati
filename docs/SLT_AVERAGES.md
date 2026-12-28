# How much does adding a latent explanation change risk?

Two analysts agree on the prior and posterior. One reports the relative
change on each record and then averages. The other averages risks and
then reports the relative change. At a particular scale of prior odds,
the first reports a change strictly between one third and one half.
The second reports a change tending to zero.

Use the [discount experiment](SLT_VANISHING.md) at zero reward. The
actions are independent fair signs $\sigma_i$ within each row. With
deterministic signed multipliers $|d_i|\le 1$, let

$$
t=2+\sum_i d_i^2,\qquad Z_t=\sum_i d_i\sigma_i/\sqrt t.
$$

Risk is the **posterior expectation of squared reward** $x^2$. It
prices the cost of deployment in the [safety decision](SLT_DISAGREEMENT.md).
Let $Y$ denote this risk with prior odds $r:1$ on the null and direct
models. Let $A$ denote the risk after including a latent model with
odds $r:1:\rho$. Its signal is $xy$ in place of $x$. Put

$$
I=1-Y/A,\qquad J=1-\mathbb E Y/\mathbb E A.
$$

Each record gets equal weight in $\mathbb E I$. In $J=\mathbb E[AI]/\mathbb E A$,
the model-averaged risk itself determines the weight. Rare high-risk
records can move the second quantity substantially.

## A calibration for each average

Assume $t\to\infty$, fixed $r>0$ and deterministic $\rho=\rho_t\ge 0$.
For $Z\sim N(0,1)$ and every $c\ge 0$ the two calibrations are

| Limit | Necessary and sufficient input |
| --- | --- |
| $\mathbb E I\to m(c)=\mathbb E[c/(2(1+Z^2)+c)]$ | $t\rho\to c$ |
| $J\to 3c/(2+3c)$ | $t\rho/\log t\to c$ |

Both curves reach one in the limit exactly when their input tends to
infinity. See [effect_calibration](../RatiSLTExamples/EffectCalibration.lean)
and the [averaged posterior cutoff](SLT_CUTOFF.md).

The [first curve](../RatiSLT/EffectCurve.lean) is continuous and strictly
increasing from zero onto $[0,1)$. For $c>0$,

$$
\frac{c}{4+c} < m(c) < \frac{c}{2+c}.
$$

The lower bound comes from taking the tangent in $Z^2$ at its mean,
the upper bound from setting $Z^2=0$. Both inequalities are strict
because the Gaussian assigns zero mass to the equality cases.
Taking $\rho=2/t$ gives the opening example. At these odds the latent
model's posterior probability tends to zero uniformly over **all**
records. It can still account for a substantial share of the risk.

More generally, $\mathbb E I-m(t\rho)\to 0$ for any sequence of
deterministic nonnegative latent odds. The null weight may even depend
measurably on the record and need not have a limit. This includes
$r=0$. The [proof](../RatiSLT/EffectAverage.lean) combines a common
error bound with [uniform inversion of a monotone curve](../Rati/Learning/CalibrationCurve.lean).

[Recovering both weights](SLT_PRIOR_RECOVERY.md) gives the second
curve when the null odds themselves can vary with the horizon.

## Why averaging the relative change works

Let $D$ and $L$ be the risks under the direct model alone and the latent
model alone. The [product identity](../RatiSLT/ProductGap.lean) gives
a bound for any positive continuous likelihood. For this experiment
there is a [lower bound on $L$](../RatiSLT/ProductFloor.lean) on every
record, even one selected for an extreme score. Together they give

$$
\left|I-\frac{\rho}{2D+\rho}\right|
\le (1+1/L)D\le (2+\log t+4e^{1/2})D.
$$

A record on which adding the latent model lowers the risk has $I<0$.
The absolute value bound handles these records too. Combining this
with the direct-model estimate below gives the
[finite-sample result](../RatiSLT/RecordEffect.lean)

$$
\mathbb E\left| I-\frac{t\rho}{2(1+Z_t^2)+t\rho}\right|
\le C\frac{1+\log t}{t}.
$$

Here both weights can be arbitrary measurable nonnegative functions
of the record. The constant is independent of the design, horizon and
weight functions. The normal approximation to $Z_t$ is a separate step.

## The two individual risks

The mean costs have uniform remainder bounds,

$$
\mathbb E D=\frac{2}{t}+O(t^{-2}),\qquad
\mathbb E L=\frac1{\log t}+O((\log t)^{-2}).
$$

The [direct bound](../RatiSLT/DirectLimit.lean) uses integration by
parts against the posterior density on $[-1,1]$. Odd powers give a
[recursion for all even moments](../RatiSLT/PosteriorMoments.lean).
The test function $(x+Z_t/\sqrt t)(1-x^2)$ vanishes at both endpoints.
Its [score remainder](../RatiSLT/ScoreRemainder.lean) controls the
[error in $tD$](../RatiSLT/PosteriorError.lean) by $C(1+Z_t^2)^2/t$.
The identity $\mathbb E Z_t^2=(t-2)/t$ then gives the leading constant 2.

For each fixed positive integer $p$, the
[direct](../RatiSLT/ScoreMoments.lean) and
[latent](../RatiSLT/LatentLimit.lean) estimates give

$$
\|tD-(1+Z_t^2)\|_p\le C_p/t,\qquad
\|(\log t)L-1\|_p\le C_p/\log t.
$$

Here the norms are over records and the constants can depend on $p$.
The leading fluctuation survives in the direct model. In the latent
model the leading term is deterministic.
The [next term](SLT_LATENT_PRICE.md) is random and has mean coefficient
$-\gamma$, with $\gamma$ the Euler–Mascheroni constant.

Run `lake build RatiSLTExamples.EffectCalibration` to check the example.
