# A finite interval for the Bayes risk

A family $P_v$ on a finite observation space is indexed by a
fraction $v\in[0,1]$. The data determine whether to choose high
or low. An oracle chooses high below $w$ and low above it. A
mistake costs $|v-w|$ in the units used here.

Let $q_f(v)$ be the probability that rule $f$ chooses low. Use
a uniform background and a point mass at zero. With Fisher
information $J=G^2$ and endpoint stake $e^U-1\ge0$ the
[normalized risk](../RatiSLT/RadiusWindow.lean) is

$$
 L(f)=(e^U-1)q_f(0)+G^2\int_0^1
 \big[(v-w)_+-(v-w)q_f(v)\big]\,dv .
$$

For the [sign prediction problem](SLT_TRANSITION_WIDTH.md),
$w=1/(1+C)$, $e^U-1=pJ/((1-p)(1+C))$ and the actual Bayes
regret is $4(1-p)(1+C)\min_f L(f)/J$. This normalization uses
$J$ in both terms, including the logarithm.

## The estimate

Suppose the probabilities are continuous in $v$ and satisfy
the [coupled likelihood bounds](SLT_COUPLED_LIKELIHOOD.md)
with budget $K G^2$, $K\ge0$. Write

$$
 m=\max(Gw,\sqrt{2U}), \qquad b=m-Gw.
$$

Choose half-width $M$ and tolerance $d$ with
$1\le M\le m$, $0<d$ and $b+d\le M$.
The [finite bound](../RatiSLT/FiniteProfile.lean) assumes

$$
 G\ge1,\qquad m+d+M\le G/2,\qquad 6K(m+d)^2\le G,
 \qquad 2\le e^{m^2/2},\qquad 4M^2\le e^{(m-M)d-1}.
$$

Define $E(x)=\sqrt{2K(x+M)^3/G}+2K(x+M)^3/G$.
For any optimal rule,

$$
 \frac{1+b^2}{2}-D_- \ \le\ L(f)\ \le\
 \frac{1+(b+d)^2}{2}+D_+ ,
$$

where

$$
 \begin{aligned}
 D_-&=\frac{2(K+3)}{M^2}+4Md
      +2M(1/d+b)E(m),\\
 D_+&=\frac{32(K+3K^2)}{M^2}+4Md
      +\frac{4M^2 E(m+d)}{d}+e^{U-(m+d)^2/2}.
 \end{aligned}
$$

The [lower bound](../RatiSLT/LocalRiskLower.lean) applies to
**every** rule. The [upper bound](../RatiSLT/LocalRiskUpper.lean)
is attained as an inequality by a concrete test. Choose low if

$$
 \log\frac{P_{(m+d)/G}(Y)}{P_0(Y)}>(m+d)^2/2.
$$

The [sharp asymptotic profile](SLT_FISHER_PROFILE.md) also
covers gaps that grow beyond every fixed half-width.


## Why the unit term appears

In local coordinates $t=Gv-m$, compare a rule with one that
chooses low when $X+t>0$, where $X$ is the null score divided
by $G$. For fixed $X$, the two switches are $-X$ and $-b$.
Their [integrated loss](../RatiSLT/ScoreStep.lean) on
$[-M,M]$ is half the squared distance between the switches
after clipping to the interval. Without clipping, expectation
gives $(1+b^2)/2$ because $X$ has mean zero and variance one.
The [fourth moment](../RatiSLT/ScoreWindow.lean) bounds the
truncation error. The [integrated tolerance](../RatiSLT/ScoreShift.lean)
of a discrete threshold is at most $2d$, even with ties.

* For the upper bound center the calculation at $m+d$.
  [Coupling](../RatiSLT/LocalTest.lean) controls the test on
  the local interval. The [tails](../RatiSLT/LocalTestTail.lean)
  cost at most a constant times $M^{-2}$.
* For the lower bound compare the two populations at $m\pm t$
  in Fisher units. Their [likelihood comparison](../RatiSLT/PairedTest.lean)
  gives the largest possible difference of decision probabilities.
  The [sum](../RatiSLT/ReflectedRisk.lean) of those probabilities
  is limited by a [transfer from zero](../RatiSLT/ScoreTransfer.lean)
  at log likelihood ceiling $m^2/2-(m-M)d+1$. The endpoint
  stake pays for this transfer when $b>0$. When $b=0$ the
  sum drops out of the comparison.

The proof uses a common score for nearby sampling laws. It does
not require convergence of the score to a normal distribution.
