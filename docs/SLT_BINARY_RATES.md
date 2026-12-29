# How hard is the choice itself?

Two populations may predict different payoffs while favoring
the same action. Estimating the payoff difference to high
precision can then be much harder than choosing well. A direct
comparison between **opposite** decisions gives a bound that
also works when the payoffs change with the sample size.

## A single optimization

Let $g(x)$ be the expected payoff of action 1 minus that of
action 0 at truth $x$. Observe independent finite panels of
people. Use the law of a person's whole record. Compute

$$
H=\max_{D(x,y)\le 1}\max\{0,\min(g(x),-g(y))\},
\qquad
D(x,y)=\sum_{i,a} N_i
\frac{(p_{i,x}(a)-p_{i,y}(a))^2}{p_{i,x}(a)+p_{i,y}(a)} .
$$

Here $N_i$ people have record distribution $p_{i,x}$. A zero
denominator contributes zero. In words, find two truths the
data have trouble separating. Require them to prefer different
actions. Measure what is at stake by the **smaller** loss
from choosing wrongly. Use zero if there is no such pair.

With a compact model and continuous affine record probabilities
and gap, [the binary theorem](../RatiSLT/BinaryThreshold.lean) gives

$$
H/8\ \le\ \sup_\pi\text{Bayes regret under }\pi
\ \le\ \inf_{d}\sup_x\mathbb E_x[\mathrm{regret}(d)]
\ \le\ 2H .
$$

The bounds apply to deterministic decisions. The lower bound
also applies to randomized decisions because randomization
cannot improve Bayes regret. The common level of the two
payoffs need not be estimable. Only their difference enters.
This complements [the fixed-menu bound](SLT_MENU_RATES.md),
whose constants depend on the payoffs. Here all constants are
absolute. The proofs establish existence and give no numerical
algorithm for solving the optimization.

* The [hard prior](../RatiSLT/BinaryRisk.lean) puts equal mass on
  a maximizing pair. Every rule pays at least $H/8$ under that
  prior, since the complete data laws overlap by at least $1/4$.
* The [upper bound](../Rati/Learning/BinaryRule.lean) uses a
  deterministic threshold on the sum of one bounded score per
  person. A score can depend on panel and record. The table
  and threshold may depend on the payoff gap and the design.
  They are independent of the true population and of the prior.

For [sharp universal constants](SLT_BALANCED_MARGIN.md), raise the
distance cutoff to two and require equal stakes on opposite sides.
Writing $B$ for the resulting maximum, $H\le B\le\sqrt{2}H$.
The risk lies in $[B/8,B]$. One observed bit attains the lower
constant. A sequence of prices approaches the upper constant.

## Why one additive score works for the whole decision

Fix $h>H$. If one side has no truths with stake at least $h$,
always choose the other side. Otherwise consider the sets of
truths with $g(x)\ge h$ and $g(y)\le-h$. Move along the
segment between them until the two gaps are exactly $h,-h$.
The new pair has $D>1$ by the definition of $H$. The segment
between those two intermediate points occupies a fraction
$2h/(g(x)-g(y))$ of the original. Triangular discrimination
contracts by at least this fraction, giving
[the separation inequality](../Rati/Learning/OpposedGaps.lean)

$$
g(x)-g(y)\le 2h D(x,y).
$$

Write $t=2h$. For a table $s$ of scores bounded by one,
let $Z$ be their sum over people, and let $V$ be the sum of
their second moments, which bounds the variance of $Z$.
[Minimax duality](../Rati/Math/TriangularDual.lean) on the two
compact convex sets of feasible counts and gaps gives
[a single table and constant](../Rati/Learning/OpposedScore.lean)
$c$ satisfying

$$
\begin{aligned}
 g(x)+tV_x &\le c+2t\,\mathbb E_x Z && (g(x)\ge h),\\
 c+2t\,\mathbb E_y Z &\le g(y)-tV_y && (g(y)\le-h).
\end{aligned}
$$

Choose by the sign of $c+2tZ$. A wrong choice at stake
$a=|g|\ge t$ requires a deviation of at least $a+tV$ on that
scale. The [second moment argument](../Rati/Learning/ThresholdLoss.lean)
bounds the expected loss by $4at^2 V/(a+tV)^2\le t$. At
smaller stakes this is automatic. Taking $h$ down to $H$
keeps the exact bound because only finitely many deterministic
decisions on the finite data space are possible. In particular
the result covers $H=0$.

## As the decisions change

For [retained records](../RatiSLT/PooledThreshold.lean), let
$b_n>0$ eventually be any scale. Then regret is $o(b_n)$
**if and only if** for every $\varepsilon>0$ and every $K>0$,
eventually every pair with $g_n(x)\ge\varepsilon b_n$ and
$g_n(y)\le-\varepsilon b_n$ has $D_n(x,y)>K$. It even suffices
to test $K=1$ for every margin. The truths on both sides may
change with $n$. This matters for [prices tending to zero
or growing without bound](SLT_RELATIVE.md).
