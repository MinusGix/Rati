# Where the posterior switches actions

A prior atom can move the learner's decision away from the oracle's.
The displacement predicts both which action the learner will take
and the leading term of the regret when that displacement is large.
The [exact Fisher profile](SLT_FISHER_PROFILE.md) also determines
the leading term at a bounded displacement and gives the action
frequency to within a vanishing error in Fisher units.

Use the [retained sign experiment](SLT_GROUPING_GAIN.md). A new person
has signal $-1$ with probability $v$ and $+1$ otherwise. The prior
puts mass $p$ at $v=0$ and spreads $1-p$ uniformly on $[0,1]$.
Predicting high costs $4Cv$ in expectation, predicting low costs
$4(1-v)$. The oracle knowing $v$ predicts high below $w=1/(1+C)$.
Write $R$ for the expected regret of the posterior decision, averaged
over the **whole prior** and the data.

## A limiting curve

Suppose $0<p<1$ is fixed. Assume bounded exposure per person
$\sup_i m_i d_i^2<\infty$ and total exposure $B\to\infty$. Set

$$
 B=\sum_{i<n}N_i m_i d_i^2,\qquad
 J=\sum_{i<n}N_i\big[(1+4\sinh^2 d_i)^{m_i}-1\big],\qquad
 C_*=\sqrt{J/\log B}.
$$

The [transition theorem](../RatiSLTExamples/TransitionCurve.lean)
gives a common curve for every such design. For any $0<b<\infty$,

$$
 \boxed{\displaystyle
 \frac C{C_*}\to b\quad\Longrightarrow\quad
 C_*R\to F_p(b)=2(1-p)b\left(1-\frac1b\right)_+^2.}
$$

There is no requirement that $J/B$ converge. For $b\le1$ the limit
is zero on this scale. The [finer rate](SLT_TRANSITION_WIDTH.md)
still resolves regret there. The exact coefficient within a bounded
number of transition widths remains open.

If $J/B\to r>0$ and $C/H\to a>0$ for $H=\sqrt{B/\log B}$, then
[$HR\to F_p(a/\sqrt r)/\sqrt r$](../RatiSLTExamples/ExposureCurve.lean).
For the [matched designs](../RatiSLTExamples/UnitCurve.lean) with
$B=n$ and $C=3H$, this gives zero for grouped records and
$(1-p)/6$ for separate records. Both losses tend to zero.

## The actual action

Write $P_v$ for the law of the retained records and
$f$ for the [posterior action](../RatiSLTExamples/PosteriorSwitch.lean).
Allow $0\le p<1$ and $C\ge2$ to vary. For $B>0$ define

$$
 s=\frac{(1-p)(1+C)}{B},\qquad U=\log(1+p/s),\qquad
 D(v)=D_{\rm KL}(P_v\Vert P_0).
$$

Suppose $D(\tau)=U$ for $\tau\in[0,1/2]$. This holds eventually
if $B\to\infty$ and $U=O(\sqrt B)$, including whenever $p$ stays
bounded away from one. The effective switch is $z=\max(w,\tau)$.
With a common constant $K$ depending only on the design bound,
[`posterior_switch_bounds`](../RatiSLTExamples/EffectiveSwitch.lean)
proves both estimates

$$
 \begin{aligned}
 \sqrt B\left[\int_0^z P_v(f=\mathrm{low})\,dv+
               \int_z^1 P_v(f=\mathrm{high})\,dv\right]&\le K,\\
 \left|\sqrt{R/(2s)}-\sqrt B(z-w)\right|&\le K.
 \end{aligned}
$$

The first line measures agreement under the **uniform component**.
The second includes losses at the endpoint atom. A large displacement
means that a substantial interval of populations is treated as if
the high prediction were still best. Integrating their oracle cost
gap gives the leading loss $2(1-p)(1+C)(z-w)^2$ whenever
$\sqrt B(z-w)\to\infty$.

## From observations to the coefficient

The [frequency identity](../RatiSLT/FrequencyRisk.lean) is useful
beyond this experiment. Write $q=\int_0^1 P_v(f=\mathrm{high})\,dv$
and let $L_f(w)$ be the integral of $|v-w|$ times the probability
of an oracle mistake. Then

$$
 L_f(w)=L_f(q)+(q-w)^2/2.
$$

A [calibrated test](../RatiSLT/CalibratedLoss.lean) at $z$ bounds
the excess frequency $q-z$. On the other side, when $z>w$ and
$Bz^2\ge1$, [transfer from the atom](../RatiSLT/InteriorTransfer.lean)
bounds the probability of predicting low below $z$ by a constant
times $1/[B(z-v)^2]$. Integrating the minimum of that bound and
one costs $O(1/\sqrt B)$. The remaining cases use the
[ordinary weighted error](../RatiSLT/LeftError.lean) or the length
of the interval. Together these imply the
[disagreement and root bounds](../RatiSLT/OptimalDisagreement.lean).

For $B\to\infty$ and $U=O(\sqrt B)$ the
[inverse cubic estimate](../RatiSLT/FisherRadius.lean) gives
$\sqrt J\,\tau=\sqrt{2U}+O(1)$. Define

$$
 M=\sqrt{2U}-\frac{\sqrt J}{1+C},\qquad
 s_F=\frac{2(1-p)(1+C)}{J}.
$$

The [root approximation](../RatiSLTExamples/FisherRootRisk.lean)
and [equivalents](../RatiSLTExamples/SwitchEquivalent.lean) give

$$
 \sqrt{R/s_F}=M_++O(1),\qquad
 M\to+\infty\quad\Longrightarrow\quad R\sim s_F M^2.
$$

For fixed $0<p<1$ and $C\asymp C_*$ one may replace $M$ here by
$\sqrt{\log B}-\sqrt J/C$. This yields the curve above. The
[all-price estimate](SLT_SWITCH_INFORMATION.md) still works for
larger prior budgets and for losses too small for a bounded
root error to determine the rate.

[Worst conditional regret](SLT_SEGMENT_MAXIMUM.md) uses monotonicity
of the action probabilities to turn agreement on average into a
guarantee at each true fraction.
