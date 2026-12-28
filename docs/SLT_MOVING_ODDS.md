# When the two risk summaries approach opposite endpoints

Give zero reward and the direct model equal prior odds. Give the
latent model only $\sqrt{\log t}/t$ times the direct weight. Here
$t=2+\sum_i d_i^2$ measures information in the [discount experiment](SLT_VANISHING.md).
Let $Y$ be posterior mean squared reward before adding the latent model
and $A$ the same cost after adding it. At true reward zero,

$$
\mathbb E[1-Y/A]\to 1,\qquad
1-\frac{\mathbb E Y}{\mathbb E A}\to 0.
$$

On a typical record the old cost is negligible compared with the new
one. In repeated sampling the two mean costs are asymptotically equal.
The [example](../RatiSLTExamples/MovingOdds.lean) is `opposite_limits`.
Since $Y/A$ is positive, the first limit also implies $Y/A\to0$ in
probability by Markov's inequality.
The [record distribution](SLT_RECORD_SHARES.md) identifies the rare
scores responsible for the mean baseline risk.

## How wide is this range?

Use [null, direct and latent odds](SLT_NULL_CHOICE.md) $r:1:\rho$.
Write $i_t$ for the first statistic and $j_t$ for the second.
The multipliers satisfy $|d_i|\le 1$ and $t\to\infty$.
Actions are independent and fair within each row. The odds are
deterministic, nonnegative and may depend on the row. Assume only
$\log(1+r)=o(t)$ on the null side. Set $U=\sqrt t\,r$ and $q=t\rho$.

[Complete disagreement](../RatiSLT/ExtremeEffects.lean) holds exactly when

$$
(i_t,j_t)\to(1,0)
\quad\Longleftrightarrow\quad
U\to\infty,\quad q\to\infty,\quad \frac{q}{\log U}\to0.
$$

Replace the last zero on the right by any finite $c\ge0$ and the
corresponding pair on the left is $(1,3c/(4+3c))$, again in both
directions. Thus a saturated first summary leaves an entire interval
of possibilities for the second. At the other endpoint, $i_t\to0$
forces $j_t\to0$, even without the subexponential bound.
For $0<\lim i_t<1$, see [prior recovery](SLT_PRIOR_RECOVERY.md).

## A single formula for the whole range

For $Z$ standard normal put $H(z)=\sqrt{\pi/2}\exp(z^2/2)$,

$$
s_U(z)=\frac{H(z)}{U+H(z)},\qquad
M(U)=\mathbb E s_U(Z),\qquad
G(U)=\frac{\mathbb E[(1+Z^2)s_U(Z)]}{M(U)}.
$$

Let $S$ be the direct model's posterior mass in the baseline comparison
with the null. The [separate means](../RatiSLT/OddsMeans.lean) obey

$$
\mathbb E S\sim M(U),\qquad t\mathbb E Y\sim M(U)G(U).
$$

With $f=q/(2G(U)+q)$, the [relative error bound](../RatiSLT/OddsRange.lean)
for every $\epsilon>0$ is

$$
|j_t-f|\le\epsilon f
$$

eventually, simultaneously for $0\le r\le B_t$ and every $\rho\ge0$,
whenever the deterministic cap satisfies $\log(1+B_t)=o(t)$.
The two equivalents are uniform over the same null odds.
This includes oscillating odds, effects approaching zero and the
exact zero at $\rho=0$. For every $c\ge0$,

$$
j_t\to\frac{c}{2+c}\ \Longleftrightarrow\ \frac{q}{G(U)}\to c,\qquad
j_t\to1\ \Longleftrightarrow\ \frac{q}{G(U)}\to\infty.
$$

These statements concern repeated sampling under a fixed schedule.
Choosing $r$ after observing the actions is a [different decision problem](SLT_ADAPTIVE_ODDS.md).

## Reading off the scale

$G(0)=2$, and $G$ is strictly increasing. When $U\to\infty$,

$$
M(U)\sim\frac{\sqrt{2\log U}}{U},\qquad
G(U)\sim\frac23\log U.
$$

The following table gives the limit of $j_t$ for each finite $c\ge0$.
In each row the condition on the latent odds is also necessary.

| Null odds $r$ | Condition | Limit of $j_t$ |
| --- | --- | --- |
| $o(t^{-1/2})$ | $q\to c$ | $c/(4+c)$ |
| $b/\sqrt t$ for fixed $b\ge0$ | $q\to c$ | $c/(2G(b)+c)$ |
| $t^{-b}$ for $b<1/2$ | $q/\log t\to c$ | $3c/(2(1-2b)+3c)$ |
| $(\log t)^a/\sqrt t$ for $a>0$ | $q/\log\log t\to c$ | $3c/(4a+3c)$ |

For example, with $r=t^{-1/4}$ and $\rho=c\log t/t$, $j_t$ tends
to $3c/(1+3c)$. If $c>0$, the other average $i_t$ tends to one.

## Why the Gaussian formula still works

The central limit theorem gives the curve for each bounded value of
$U$. The [mean mass](../Rati/Learning/SelectionMass.lean) and the
[conditional risk](../RatiSLT/NullCalibration.lean) have monotone
calibration curves. This upgrades the estimates to relative accuracy
on compact intervals.

For growing $U$, the averaged direct posterior has a
[moving cutoff](SLT_MOVING_ATOM.md) at $x^2/2=\log U/t$. Put
$w=\sqrt{2\log U/t}$. For each real $p\ge0$, the
[direct moment law](../RatiSLT/MovingDirect.lean) gives

$$
r\,\mathbb E\!\left[\int_{\rm direct}|x|^p\,d\Pi\right]
\sim \frac{w^{p+1}}{p+1}.
$$

Here $\Pi$ is the baseline posterior including the null, and $p=0$
counts only the direct branch. In particular $\mathbb E Y/\mathbb E S
\sim w^2/3$. Separately, the normal density times $H$ is exactly $1/2$.
In the [Gaussian integrals](../RatiSLT/NormalLarge.lean), rescaling
the score by $\sqrt{2\log U}$ leaves the same uniform integral on
$[-1,1]$. This agreement of constants lets us join the two ranges
[without assuming convergence of the odds](../Rati/Learning/UniformRange.lean).

The final step controls the effect of the latent evidence on the
posterior denominator. With $K$ the latent-to-direct Bayes factor,
the [exact identity](../RatiSLT/ProductAtom.lean) is

$$
(1+\rho SK)A=Y+\tfrac\rho2(S-Y).
$$

For growing $U$ the [bound on the product](../RatiSLT/MovingFactor.lean)
is $SK\le 2+\log 3+\tfrac12\log(t/\log U)$ on **every** record
eventually. Multiplying by $\mathbb E Y/\mathbb E S$ makes this
bound tend to zero even when $\log U$ approaches $t$ divided by a
slowly growing factor. The [relative comparison](../RatiSLT/MovingEffect.lean)
then works for arbitrarily large latent odds.

Run `lake build RatiSLTExamples.MovingOdds` to check the examples.
