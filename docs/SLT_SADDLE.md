# A score cutoff for unknown latent odds

How much can a rule save when the analyst knows the power $p$ of
the loss but does not know the prior odds of a latent response?
Which odds make the two decision criteria hardest to distinguish?

Take the [three-model experiment](SLT_ENTROPY.md#setup) at zero
reward with prior weights $1:1:\rho$. For a rule $h$, the saving is

$$
 \Delta(h)=C_{B_0}(h)-C_{A_p}(h).
$$

This compares the fraction of posterior non-null mass retained
with the fraction of total reward loss retained. A rule selecting
at random independent of the data has zero saving. Write $D$ for
the largest possible saving, the total variation distance between
the two report-weighted sampling laws.

## A common reference

Here $t=2+\sum_i d_i^2\to\infty$, $|d_i|\le1$, and observations
within each row are independent fair choices. Define the unit

$$
 u_p=\sqrt{\frac{p}{p+1}}\left(\frac{\log t}{t}\right)^{p/4}.
$$

Take any nonnegative deterministic sequence of latent odds with
$\log(1+\rho)=o(\log t)$. This includes constants and arbitrarily
fast decay. Use the rule $H$ that retains the record exactly when

$$
 \left|\sum_i d_i(2a_i-1)\right|\le b_*\sqrt{t\log t}.
$$

All constants below depend only on $p$. The
[formal example](../RatiSLTExamples/LeastFavorable.lean) gives

$$
 C_{B_0}(H)\to b_*,\qquad
 \frac{D}{u_p}\ \ge\ \frac{\Delta(H)}{u_p}\ \ge\ g_*-o(1).
$$

Both inequalities are sharp together. The ratio $D/u_p$ tends to
$g_*$ if and only if $\rho/u_p\to k_*$. The very same condition is
necessary and sufficient for $\Delta(H)/u_p\to g_*$. In particular,
$\rho=k_*u_p$ is a concrete least favorable sequence. Even a rule
told the odds and allowed to use the entire record cannot improve
on $H$ to leading order at those odds.

## The constants

Write $P(b)=b-b^{p+1}$ and $E(b)=-b\log b$, with $E(0)=0$.
The [balance argument](../Rati/Learning/GainBalance.lean) gives a
unique $b_*\in(0,1)$ maximizing $2\sqrt{P(b)E(b)}$. Set

$$
 g_*=2\sqrt{P(b_*)E(b_*)},\qquad k_*=\sqrt{P(b_*)/E(b_*)}.
$$

For illustration, the following are rounded numerical evaluations.

| Loss power $p$ | Share $b_*$ | Relative odds $k_*$ | Guaranteed gain $g_*$ |
| ---: | ---: | ---: | ---: |
| 0.5 | 0.408076 | 0.634807 | 0.464373 |
| 1 | 0.439425 | 0.825667 | 0.596683 |
| 2 | 0.485397 | 1.028376 | 0.721589 |
| 4 | 0.540681 | 1.219523 | 0.810931 |

For squared loss the least favorable odds are about
$0.840\sqrt{\log t/t}$ and the smallest distance is about
$0.589\sqrt{\log t/t}$. The [scalar equation](../Rati/Learning/SaddlePrice.lean)
in `robustShare_iff` is $P'E+PE'=0$. To reproduce the table, set
$q=-\log b$ and bisect $1/q+p/(\exp(pq)-1)-2$ on $[1/2,1]$.
This function decreases strictly from a positive value to a
negative one. Substitute $b=\exp(-q)$ into the formulas above.

## Why the same cutoff works

At $\rho/u_p\to k>0$, the [two-term curve](SLT_ENTROPY.md#two-thresholds)
in units of $u_p$ becomes

$$
 J(k,b)=P(b)/k+kE(b).
$$

The [saddle inequalities](../Rati/Learning/SaddlePrice.lean) hold
for all $k>0$ and $b\in[0,1]$,

$$
 J(k_*,b)\le g_*\le J(k,b_*).
$$

Each side has a unique equality case. To see the balance, put
$m=k^2/(1+k^2)$, $F_m=(1-m)P+mE$. Then

$$
 F_m(b)^2-4m(1-m)P(b)E(b)=((1-m)P(b)-mE(b))^2.
$$

At the maximizing budget for each $m$, the signed imbalance goes
from positive to negative. At a zero of this imbalance the two
terms have equal weight in the gain. The [uniqueness proof](../Rati/Learning/GainSaddle.lean)
also shows the maximizing budget is unique.

The [comparison of scales](../RatiSLT/RootOdds.lean) uses
$\sqrt{m(1-m)}$ on the full compact interval $[0,1]$. This handles
oscillating odds and sequences approaching either extreme. The
[reference cutoff](../RatiSLT/ReferenceCut.lean) can replace the
actual adjusted score scale whenever the two log sizes are
asymptotically equivalent. The stated growth assumption ensures this
for the unadjusted null weight one.
A [vanishing mixture](SLT_UNKNOWN_ODDS.md) with a gradual retention
rule removes this growth restriction throughout the adjusted dominant regime.

At the least favorable odds, an arbitrary sequence of randomized
rules $h$ satisfies $\Delta(h)/u_p\to g_*$ exactly when
$C_{B_0}(|h-H|)\to0$. This [equality case](../RatiSLT/RewardSaddle.lean)
uses the non-null-weighted law, which can concentrate on rare records.

Run `lake build RatiSLTExamples.LeastFavorable` to check the example.
