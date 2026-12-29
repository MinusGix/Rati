# What a whole record tells us about rare people

Consider the [contamination model](SLT_SWITCH_INFORMATION.md).
Each new person has signal $+1$ or $-1$. The unknown fraction
with signal $-1$ is $v$. Conditional on signal $x$ a sign $a=\pm1$
has probability $e^{adx}/(2\cosh d)$. Signs from one person are
independent given that person's signal. The same person supplies
all $m$ signs in a record.

The Fisher information at $v=0$ about the contamination fraction is

$$
\boxed{\displaystyle j(m,d)=(1+4\sinh^2 d)^m-1.}
$$

The [record calculation](../RatiSLT/RecordFisher.lean) holds at
any mismatch and length, including zero. The parameter here is
the population fraction. The mismatch is known.
The [coupled likelihood estimate](SLT_COUPLED_LIKELIHOOD.md)
also controls fluctuations of the log likelihood when the
sampling fraction and the tested fraction differ.

## Read a regret rate off the schedule

Let $N_i$ be the number of independent people at round $i$.
Put $I_i=m_i d_i^2$ and assume $\sup_i I_i<\infty$. Define

$$
 B=\sum_{i<n}N_i I_i,\qquad
 J=\sum_{i<n}N_i\,j(m_i,d_i).
$$

As before let $p$ be the prior mass at $v=0$, with the rest
uniform in $v$. For price $C\ge2$ set

$$
 w=1/(1+C),\quad s=(1-p)(1+C)/B,\quad U=\log(1+p/s).
$$

For $B>0$ and $0\le p\le q<1$, the posterior-optimal integrated
regret for the two predictions has order

$$
 R\asymp s\left[\min\{Bw^2,1\}+
 \min\{B,(\sqrt U-w\sqrt{J/2})_+^2\}\right].
$$

The constants can depend on $q$ and the bound on $I_i$. Prices
and prior masses can move together. The result also holds under
the more general condition $U=O(\sqrt B)$. See
[`fisher_prices`](../RatiSLTExamples/FisherPrices.lean) and
[`fisher_switch`](../RatiSLTExamples/FisherSwitch.lean).
This removes even the sum over individual record outcomes from the
[KL formula](SLT_SWITCH_INFORMATION.md). The original formula
remains available for arbitrarily large log penalties.

## When can we use four times exposure?

Write $Q=\sum_{i<n} N_i I_i^2$. The finite bounds for $I_i\le L$ are

$$
 Q\le J-4B\le16 e^{4L} Q.
$$

Thus $J\sim4B$ **if and only if** $Q=o(B)$. With $B\to\infty$
it suffices that $m_i d_i^2\to0$, even with unbounded headcounts.
The [proof](../RatiSLT/FisherCorrection.lean) sums a
[second-order bound](../RatiSLT/RecordCorrection.lean) separately
over each person. It allows occasional long records.
An asymptotic equivalent for $J$ by itself can be too crude inside
a difference of square roots.
The [price transition](SLT_TRANSITION_WIDTH.md) makes the
required accuracy explicit.

A small mismatch per sign alone does not imply $J\sim 4B$.
If $d_i\to0$ while $m_i d_i^2\to r>0$ and first-order information
accumulates without bound, then

$$
 \frac{J}{B}\longrightarrow\frac{e^{4r}-1}{r}.
$$

The [strong-record theorem](../RatiSLT/StrongRecord.lean) sandwiches
$1+j(m,d)$ between $\exp(4md^2/(1+4d^2))$ and $\exp(4md^2)$.
For $r=1$ the limiting ratio is about 53.6. Many individually weak
signs can form a record whose origin is easy to distinguish.

## Why the approximation works

Let $H$ and $L$ be the record laws given the high and low signals.
The law at fraction $v$ is $H+v(L-H)$. The score at zero is
$L/H-1$. Its second moment under $H$ is $j(m,d)$.
For any natural $k$, the [likelihood moment](../RatiSLT/ReflectedMoment.lean)
is

$$
 \mathbb E_H[(L/H)^k]
 =\left(\frac{\cosh((1-2k)d)}{\cosh d}\right)^m.
$$

Each factor follows by an exponential tilt of one sign. Taking
$k=2$ gives the information. Taking $k=3$ controls the remainder
in the [finite mixture expansion](../RatiSLT/RelativeCubic.lean).
The [independent panel bound](../RatiSLT/PanelCubic.lean) adds
these errors over people. For $0\le v\le1/2$ this yields

$$
 \left|D_{\rm KL}(P_v\Vert P_0)-\tfrac12 Jv^2\right|\le A Bv^3.
$$

[`contamination_cubic`](../RatiSLTExamples/ContaminationExpansion.lean)
makes the constant uniform across sample sizes. Since both terms
are at least a constant times $Bv^2$, the error in their square
roots is at most order $\sqrt B\,v^2$. At $v=w$ a positive
correction on either side requires $Bw^2=O(U)$. For
$U=O(\sqrt B)$ the squared error there is $O(\min\{Bw^2,1\})$.
The [stability argument](../RatiSLT/CubicGap.lean) absorbs it
in the first term of the regret rate.
