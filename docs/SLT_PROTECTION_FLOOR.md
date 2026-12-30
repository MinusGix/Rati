# The uniform prior already protects the endpoint

In the [false-alarm problem](SLT_ALARM_FRONTIER.md), achieving
the optimal leading cost under the uniform prior allows a
false-alarm correction of at most $-u$. The ordinary posterior
with **zero mass** at the pure population already attains it.
Adding a sufficiently small atom cannot improve that correction.

Use the retained signs experiment with bounded information per
person, $B\to\infty$, Fisher information $J$, $t=\sqrt{\log B}$
and $(C-\sqrt J/t)/(\sqrt J/t^2)\to u$. Write $P_s$ for the
record law at contamination fraction $s$. A false alarm is
predicting low under $P_0$.

## Calculating the effective displacement

For the actual training mass $p$ and evaluation mass $q$, each
eventually less than one, suppose the following limits exist
and are finite,

$$
 v=\lim\frac{\log\max(p/(1-p),e^{-ut})}{t},\qquad
 z=\lim\frac{\log\max(q/(1-q),e^{-ut})}{t}.
$$

The maximum only enters the formula for the rate. Train the
posterior $f_p$ with $p$ itself. Either mass can vanish, even
on a subsequence. For an ordinary log odds offset $b$ the
effective offset is $\max(b,-u)$.

With $H(x)=1+(x_+)^2$ and the [same normalization](SLT_ALARM_FRONTIER.md)
$L_f(p)=J R_f(p)/(2(1-p)(1+C))$, the [leading costs](../RatiSLTExamples/ProtectionFloor.lean)
are

$$
 L_{f_p}(p)\to H(u+v),\qquad L_{f_p}(0)\to H(u+v).
$$

The [posterior mismatch law](../RatiSLTExamples/PosteriorMismatch.lean)
gives the probability $a_{f_p}$ of a false alarm and the regret
ratio $M_{f_p}(q)=R_{f_p}(q)/R_{f_q}(q)$ under a common evaluation
prior,

$$
 \boxed{\log a_{f_p}=-\tfrac12\log B-vt+o(t),\qquad
 \log M_{f_p}(q)=(z-v)_+t+o(t).}
$$

For $z<v$ the ratio tends to $H(u+v)/H(u+z)$. For $z>v$
it diverges. At equality the log formula allows smaller factors.
In particular the [uniform posterior](../RatiSLTExamples/UniformAlarm.lean)
has log false-alarm probability $-\tfrac12\log B+ut+o(t)$.

[Two vanishing atoms](SLT_PRIOR_KL.md) give a diverging regret
ratio even as the priors and posteriors merge in both KL directions.

## A finite inequality behind the floor

The bound applies more generally to finite independent records
with positive endpoint laws. For record $i$ write $r_i$ for
its realized likelihood ratio of low to high minus one.
Let $w=1/(1+C)$ be the oracle threshold, and set

$$
 J=\sum_i\mathbb E_0 r_i^2,\qquad H_4=\sum_i\mathbb E_0 r_i^4,
 \qquad A=Jw^2.
$$

For $0<w\le 1/2$, $A\ge 1$, the
[finite estimate](../RatiSLT/FiniteAlarm.lean) for a uniform
prior plus any nonnegative endpoint stake is

$$
 a_{f_p}\le e^{14-A/2}+H_4 w^4(1+A^4).
$$

The constant 14 is a slack bound. The argument works for all
tie choices. [Retained signs](../RatiSLTExamples/PanelAlarm.lean)
have $H_4\le KJ$ uniformly and also admit the degenerate mass
$p=1$, for which there are no false alarms.

## Why a false alarm requires evidence

Let $Z=\sum r_i$, $Q=\sum r_i^2$, $R\ge\max_i|r_i|$ and
$L(s)=P_s(y)/P_0(y)=\prod_i(1+s r_i)$. A low action requires

$$
 \int_0^1(w-s)L(s)\,ds\le0,
$$

since any atom at zero favors high. The [score bound](../RatiSLT/ScoreBarrier.lean)
is $(\log L)'(s)\le Z-sQ/(1+sR)$. Differentiate
$s(1+sR)L(s)$. Its integral of the derivative is strictly
positive, while the derivative is bounded above by

$$
 [1+(Z+2R)s-(Q-RZ)s^2]L(s).
$$

If $Z+2R+1/w\le (Q-RZ)w$, the quadratic is bounded by
$(1/w+(Q-RZ)w)(w-s)$ with positive coefficient. Integration
would give a contradiction. Thus the
[observed score](../RatiSLT/AlarmScore.lean) satisfies

$$
 (1+wR)wZ+2wR+1>w^2Q.
$$

When $wR\le1/A$ and $w^2|Q-J|\le1$, a cubic log bound
[implies](../RatiSLT/AlarmEvidence.lean)
$\log L(w)\ge A/2-14$. Since $\mathbb E_0 L(w)=1$, this
costs at most $e^{14-A/2}$ in null probability. The
[panel moments](../RatiSLT/ObservedMoments.lean) give
$\operatorname{Var}_0 Q\le H_4$. They control the exceptions
by Chebyshev's inequality and a sum of fourth powers.

Finally $\sqrt A=t-u+o(1)$. The [moment error](../RatiSLTExamples/AlarmRemainder.lean)
is $O((\log B)^6/B)$, smaller than every finite correction.
This gives confidence $-u$ for all training priors. Above the
floor the usual [prior argument](SLT_ALARM_FRONTIER.md) gives
the sharper correction. On the floor, increasing the training
mass up to the reference can only raise optimal risk in Fisher
units. This supplies a matching upper bound on the continuous
cost and lets the frontier determine the exact log probability.
