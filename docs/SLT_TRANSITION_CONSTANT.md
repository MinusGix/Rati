# The exact cost of a few transition widths

Keep the [retained sign model](SLT_VANISHING.md) with price
$C$, exposure $B\to\infty$ and bounded $m_i d_i^2$ per person.
Write $J$ for [Fisher information](SLT_RECORD_INFORMATION.md)
at the pure high-signal population. An atom of mass $p$ at
that population accompanies a uniform distribution of the
contamination fraction $v$. In this note the same prior is
used for training and for averaging regret.

## Two ways to move the decision

Let $t=\sqrt{\log B}$ and define

$$
 C_*=\frac{\sqrt J}{t},\qquad
 W_J=\frac{\sqrt J}{\log B}.
$$

Suppose $0<p<1$ eventually, with

$$
 \frac{C-C_*}{W_J}\to u,\qquad
 \frac{\log(p/(1-p))}{t}\to z.
$$

Both limits may be negative. The first measures extra price
in information widths. The second measures prior preference for
the pure population. For a fixed interior prior, $z=0$.

The [limiting constant](../RatiSLTExamples/TransitionConstant.lean)
for posterior regret $R$ and the displacement of the
[high-action frequency](SLT_FISHER_PROFILE.md) $F$ are

$$
 \boxed{\displaystyle
 \frac{\sqrt{J\log B}}{2(1-p)}R\longrightarrow 1+(u+z)_+^2,
 \qquad
 \sqrt J\left(F-\frac1{1+C}\right)\longrightarrow (u+z)_+.}
$$

Here $x_+=\max(x,0)$. No limit of $J/B$ is needed.
With the [exposure width](SLT_TRANSITION_WIDTH.md)
$W=\sqrt B/\log B$, if $(C-C_*)/W\to q$ and $J/B\to r>0$,
use $u=q/\sqrt r$. At fixed $p$ this gives $1+q_+^2/r$.

## A vanishing atom with a lasting cost

Take prior odds $e^{-t}$. The mass tends to zero. Compare its
Bayes regret to the Bayes regret for the uniform prior alone at
the same price. The [ratio](../RatiSLTExamples/VanishingAtom.lean)
tends to $1+(u-1)_+^2$.

| Price | Limiting regret ratio |
| --- | ---: |
| $C_*$ | 1 |
| $C_*+W_J$ | 1 |
| $C_*+2W_J$ | 2 |
| $C_*+3W_J$ | 5 |

In fact every finite factor $r\ge1$ is realized by the single
prior schedule above and $u=1+\sqrt{r-1}$. The
[explicit schedules](../RatiSLTExamples/OffsetExperiment.lean)
keep the price nonnegative even at short horizons.

The population law changes between the two Bayes risks. The
[false-alarm frontier](SLT_ALARM_FRONTIER.md) compares learners
trained with different priors on a common population law.

## A relative formula throughout the window

Allow any $C\asymp\sqrt{B/\log B}$, even with repeated crossings.
Under the same log odds assumption the
[uniform profile](../RatiSLTExamples/WindowProfile.lean) is

$$
 R\sim\frac{2(1-p)(1+C)}J
 \left[1+\left(\sqrt{\log B}-\frac{\sqrt J}C+z\right)_+^2\right].
$$

For the uniform prior $p=0$, $R\sim2(1+C)/J$ throughout this
window. There is no odds assumption in this last statement.

To obtain the profile, write $D=J/((1+C)\sqrt B)$. The
[design bounds](../RatiSLTExamples/PriceCoordinates.lean) give
$D\asymp t$ and $\sqrt J/C-\sqrt J/(1+C)\to0$. Thus

$$
 \log\frac{pJ}{(1-p)(1+C)}
 =t^2/2+\log D+\log(p/(1-p))=t^2/2+zt+o(t).
$$

Taking the [root of twice the log stake](../RatiSLT/LogRootLimit.lean)
gives $t+z+o(1)$. Applying the [Fisher profile](SLT_FISHER_PROFILE.md)
and the [margin comparison](../RatiSLT/ProfileTolerance.lean)
yields the relative formula. At a finite displacement,
$C/C_*\to1$ and
$t-\sqrt J/C=((C-C_*)/W_J)/(C/C_*)\to u$.
