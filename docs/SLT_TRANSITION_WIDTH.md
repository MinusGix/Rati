# How far past the critical price?

A fixed prior assigns positive probability $0<p<1$ to a pure
population. Otherwise, the fraction of people with a low signal
is uniform. Predicting high and predicting low have expected
costs $4Cv$ and $4(1-v)$ respectively, conditional on this
fraction $v$. The posterior decision minimizes expected cost
given the actual noisy signs. Regret is relative to the best
action given $v$.

Let $B=\sum_{i<n}N_i m_i d_i^2\to\infty$ and assume
$\sup_i m_i d_i^2<\infty$. Compute the
[contamination information](SLT_RECORD_INFORMATION.md)

$$
 J=\sum_{i<n}N_i\big[(1+4\sinh^2 d_i)^{m_i}-1\big].
$$

Three price scales describe the transition.

| Quantity | Formula | Role |
| --- | --- | --- |
| Reference price $H$ | $\sqrt{B/\log B}$ | All prices $C\asymp H$ are covered below. |
| Threshold $C_*$ | $\sqrt{J/\log B}$ | The design determines the coefficient. |
| Width $W$ | $\sqrt B/\log B$ | The excess price in these units determines the rate. |

## Regret in the window

The [price displacement theorem](../RatiSLTExamples/WindowWidth.lean)
gives the posterior-optimal integrated regret for any sequence
$C\asymp H$, including sequences that cross the threshold repeatedly.

$$
 \boxed{\displaystyle
 R\asymp\frac{1}{\sqrt{B\log B}}
 \left[1+\left(\frac{C-C_*}{W}\right)_+^2\right].}
$$

It follows that

* At and below $C_*$, and up to any bounded number of widths
  above it, the rate is $1/\sqrt{B\log B}$.
* At $C=C_*+uW$ with $1\ll u\ll\sqrt{\log B}$, the penalty is of
  order $u^2$. For example, $u=(\log B)^{1/4}$ costs a factor
  $\sqrt{\log B}$.
* At $C=bC_*$ for any fixed $b>1$, the rate is
  $\sqrt{\log B/B}$, a full logarithm higher.
  [Both fixed-multiple cases](../RatiSLTExamples/CenterPrice.lean)
  include the precise behavior at $b=1$.

The positive mass at zero is essential. For the uniform prior
alone, [`InWindow.slab`](../RatiSLTExamples/WindowRegret.lean)
gives order $1/\sqrt{B\log B}$ throughout the window. Thus
the bracket in the display is also the order of the ratio to
the atom-free Bayes regret.

The [exact constant](SLT_TRANSITION_CONSTANT.md) refines this
rate. For a fixed interior prior, if $(C-C_*)/W\to q$ and
$J/B\to r>0$, then $R\sqrt{J\log B}/(2(1-p))\to1+q_+^2/r$.
Measuring displacement in units of $\sqrt J/\log B$ also
handles designs with no limiting information ratio.
For displacements that grow in units of width above the threshold,
the [effective switch calculation](SLT_EFFECTIVE_SWITCH.md)
also gives the leading constant.

## Which coefficient applies?

For $C=bH$ and $J/B\to r>0$, the
[exposure comparison](../RatiSLTExamples/ExposureSwitch.lean)
gives the low rate when $b^2<r$ and the high rate when $b^2>r$.
At equality, convergence alone does not control the discrepancy in
width units. The full formula uses the finite value of $J$.

When the information in each new record tends to zero,
$J/B\to4$. In addition $J\ge4B$ at every horizon, which settles
equality. In this case $b\le2$ gives the low rate and $b>2$ gives
the high rate. With per-record exposure tending to a positive
$t$ and vanishing mismatch per sign, the critical coefficient
instead tends to $\sqrt{(e^{4t}-1)/t}$.
[Grouping or splitting the same signs](SLT_GROUPING_GAIN.md)
can therefore move a decision across the entire transition.

## Proof outline

In the [Fisher formula](SLT_RECORD_INFORMATION.md), write
$s=(1-p)(1+C)/B$ and $U=\log(1+p/s)$.
Throughout this window, $B/(1+C)^2\ge1$ and $U\le B$ eventually.
The first term in the bracket is therefore one and the cap in
the second term is inactive.

The [prior bound](../RatiSLT/CrossoverLog.lean) gives
$\sqrt{2U}=\sqrt{\log B}+O(1)$. The [shift estimate](../RatiSLT/CrossoverShift.lean)
gives $\sqrt J/(1+C)=\sqrt J/C+O(1)$. A bounded error in the
difference preserves the order of one plus its squared positive
part. This gives the [signed margin formula](../RatiSLTExamples/WindowRegret.lean)

$$
 R\asymp s\left[1+\left(\sqrt{\log B}-\frac{\sqrt J}{C}\right)_+^2\right].
$$

Finally, $s\asymp1/\sqrt{B\log B}$ and

$$
 \frac{C-C_*}{W}
 =\frac C H\left(\sqrt{\log B}-\frac{\sqrt J}{C}\right).
$$

The factor $C/H$ stays bounded above and away from zero.
This last identity explains why resolving the transition
requires greater precision than estimating the order of $J$.
