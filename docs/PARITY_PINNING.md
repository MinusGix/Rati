# Pinning the noisy-parity minimum

At the best priority rule, the message $S$ and the two reports $X,Y$ have **equal pairwise mutual information**.

$$\boxed{I(S;X)=I(S;Y)=I(X;Y).}$$

This criterion is necessary and sufficient for priority optimality from the [first useful noise level](PARITY_THRESHOLD.md) $p_\star\approx0.158955682874116$ up to $1/2$ (excluded). It determines the two mark probabilities uniquely for a fixed priority order. At the crossing the same score is available from AND.

**Lean proves the unrestricted minimum for every $0<p<1/2$.** [ParitySolution](../Rati/Condensation/ParitySolution.lean) covers all finite independent mask laws, all decodable private and shared records and all finite extensions. The [proof guide](PARITY_SOLUTION.md) explains how checking two flag probabilities gives the [entire classification](PARITY_EQUALITY.md), including both types of optimizer at the crossing. A [single trial](#two-bounds-from-one-trial) now gives both a lower and an upper bound on the minimum without solving for the exact marks.

The [hardest noise level](PARITY_PEAK.md) is the crossing itself, where $V(p_\star)\approx0.218967049483$ nats. [Iterating a fixed matrix correction](PARITY_PEAK.md#one-evaluation-per-decimal-place) finds that crossing and both marks together. Starting at $(0.16,1/8,1/7)$, each exact step reduces the maximum error at least tenfold. Both marks decrease continuously to zero on the priority branch. Each mark can therefore be inverted to find exactly when a fixed mask can supply it.

Near independence, [a second analytic formula](PARITY_HIGH_NOISE.md) pins down the unrestricted **saving**. If $I=\log 2-h(p)$ and $L=\log(1/I)$, both priority and the unrestricted optimum save $2I^2/(L+\log L+1+o(1))$ over the constant message. Even two identically distributed binary masks achieve the same expansion.

For a fixed rational noise, [two sign tests](PARITY_SEARCH.md#two-equations-for-all-noises) locate both marks directly. The search returns integer cutoffs for a prescribed mask size and an interval covering the cost of the resulting records as well as the unrestricted optimum.

## One inverse, used twice

As in [Independent private masks](PARITY_MASKS.md), $X$ sees a fair bit and $Y$ sees its copy flipped with probability $p$. Each also sees its own independent private mask. Announce the first reader with a marked mask and a positive bit, or **neither** if neither qualifies. Keep the private reports intact.

Write $h$ for binary entropy in nats, $H_3$ for three-outcome entropy and $d=1-p$. Give each singleton a budget $0\le t\le h(p)/2$. Starting at $a=0$, apply the same function twice.

$$
\begin{aligned}
g_{p,t}(a)&=\max\{x\in[0,1]\mid h(px)+(1-a)h(dx)\le 2t\},\\
q&=g_{p,t}(0),\qquad r=g_{p,t}(q),\\
\pi_p(t)&=\left(\frac q2,\ \frac{(1-dq)r}{2},\ 1-\frac q2-\frac{(1-dq)r}{2}\right).
\end{aligned}
$$

Here $q$ and $r$ are the two mark probabilities. The three masses of $\pi_p(t)$ correspond to left, right and neither. The common information each reader has about the message is $F_p(t)=H_3(\pi_p(t))-t$. A single formula covers both sides of the threshold.

$$\boxed{V(p)=\max\{0\le t\le h(p)/2\mid F_p(t)\le \log 2-h(p)\}.}$$

* When the whole interval is affordable, use AND. The value is $h(p)/2$.
* Otherwise use the priority rule at the unique solution of $F_p(t)=\log 2-h(p)$.
* The changeover is the **unique** solution on $0<p<1/2$ of
  $$H_3\big(\pi_p(h(p)/2)\big)+h(p)/2=\log 2.$$
  In bits the right side is one. The definition requires no numerical bracket.

[ParityPinning](../Rati/Condensation/ParityPinning.lean) proves the global sign test and uniqueness in `pinning_sign` and `unique_crossing`. The proof uses the certified crossing from [ParityIntersection](../Rati/Condensation/ParityIntersection.lean). Theorems `le_pinScore_iff` and `pinScore_minimum` justify bisection and the formula for the best choice between parity-only messages and all priority rules.

## A fixed point at every noise level

Let $I=\log 2-h(p)$ and $b=\min\{h(p)/2,I\}$. After filling both marks at $0\le t\le b$, return the joint cost capped at $b$.

$$T(t)=\min\{b,I+t-F_p(t)\},\qquad \boxed{V=T(V).}$$

The feedback is nonincreasing and $1/3$-Lipschitz. From $t_0=b$, the simple update $t_{k+1}=(t_k+6T(t_k))/7$ cuts the error by at least sevenfold. Keeping an interval gives [three bits per query](PARITY_BUDGET.md) and an achievable upper bound at every round. One query and a final fill already capture at least three quarters of the best possible saving. This includes noise levels where the best saving is zero.

## Two bounds from one trial

Pick **any** two mark probabilities $x,y\in[0,1]$, including the endpoints. Compute the costs $A,B,J$ of that priority rule using the formulas below. With $a=h(p)/2$, set

$$
L(x,y)=\min\{a,A,B,J\},\qquad
U(x,y)=\min\{a,\max\{A,B,J\}\}.
$$

Then $L(x,y)\le V(p)\le U(x,y)$. Better still,

$$
\boxed{\max_{x,y} L(x,y) = V(p) = \min_{x,y} U(x,y).}
$$

If $A,B,J\in[0,b]$, there is a [fourfold sharper enclosure](PARITY_BUDGET.md#rounded-marks) from the same three costs. With $D=\min\{A,B,J\}$ and $C=\max\{A,B,J\}$,

$$\frac{3J+D}{4}\le V(p)\le\frac{3J+C}{4}.$$

**The same pair attains both extrema of the original bracket.** Spend the budget $V(p)$ on both singletons as above. If the gate wins then $A=B=a\le J$, so the cap makes both endpoints exact. At a pin, $A=B=J=V(p)$. From the crossing onward the *lower* endpoint alone has a unique maximizing pair. This includes the crossing itself, where the upper endpoint is constant.

Why is the lower bound valid? Below the crossing the cap suffices. At a pin, suppose both singleton costs exceed $V$. The first mark must be at least the pinned first mark. Raising the first mark lowers the other singleton cost, so the second mark must also be at least its pinned value. But the joint cost decreases as the marks grow, forcing $J\le V$. Thus all three costs cannot exceed $V$ together. [ParityEnvelope](../Rati/Condensation/ParityEnvelope.lean) proves this bracket, both extrema and uniqueness.

For example, at $p=0.16$ take $x=0.125689708$, $y=0.145716866$. This gives

$$
0.2178200932 \le V(0.16) \le 0.2178200939 \quad\text{nats}.
$$

[Trial.at_16](../Rati/Condensation/ParityTrialExamples.lean) verifies this enclosure in Lean. For any rational noise and interior marks, [Trial.bound](../Rati/Condensation/ParityTrial.lean) checks a proposed interval. This requires no information about which branch contains the noise.

The same idea identifies the threshold without inverting entropy or optimizing a table. Here each row asks for **one** trial satisfying its three comparisons.

| Trial | Exact conclusion |
|---|---|
| $A,B,J$ all strictly above $a$ | $p<p_\star$ |
| $A=B=J=a$ | $p=p_\star$, $x=q_\star$, $y=r_\star$ |
| $A,B,J$ all strictly below $a$ | $p>p_\star$ |

Each implication reverses. For a witness in all three cases, keep the **announcement law** at its crossing value. Set

$$
x=q_\star,\qquad
y=r_\star\frac{1-(1-p_\star)q_\star}{1-(1-p)q_\star}.
$$

This preserves the probabilities of both announcements, hence the message entropy. The first and second marks stay below $1/6$. When the flip entropy increases by $\Delta$, the [fixed-mass estimate](../Rati/Condensation/ParityTransport.lean) bounds the increase of each singleton cost by $\Delta/6$. Since $J=\log 2-h(p)+A+B-H(S)$, it falls by at least $2\Delta/3$. Relative to the gate, **every** cost falls by at least $\Delta/3$. This gives a margin of at least $|h(p)-h(p_\star)|/3$ on either side. [ParityCrossingLaw](../Rati/Condensation/ParityCrossingLaw.lean) proves all three tests and the margin.

The test compares with the gate even when silence is cheaper. In that range a trial beating the gate certifies the noise regime. The optimizing pair gives the strict improvement over silence.

**Now vary the noise too.** With both marks at most $1/2$, the [least and greatest of all four numbers](PARITY_PEAK.md#four-costs-pin-down-the-peak) bracket the global peak. Their spread in nats bounds $|p-p_\star|$. Both extrema identify the same unique triple of noise and marks. The [rational Newton iteration](PARITY_PEAK.md#arbitrary-precision) encloses all three coordinates and the peak to any requested width.

## What the marks buy

At $p=0.16$, marking one in eight and one in seven lowers the old score of $0.219834940$ to $0.218306092$ nats. Optimizing the marks lowers it further to $0.217820093$ nats. The second mark must be more likely because a simultaneous win goes to the first reader.

| Flip probability | First mark $q$ | Second mark $r$ | $V(p)$ in nats |
|---:|---:|---:|---:|
| 0.160 | 0.125689707558 | 0.145716865650 | 0.217820093323 |
| 0.170 | 0.115945091070 | 0.132333823281 | 0.206820209489 |
| 0.175 | 0.111265406562 | 0.126080484933 | 0.201321874455 |
| 0.180 | 0.106713485746 | 0.120098740337 | 0.195834687927 |
| 0.200 | 0.089761715893 | 0.098622283680 | 0.174126776670 |
| 0.250 | 0.055576415234 | 0.058529790334 | 0.123233307716 |
| 0.300 | 0.031475125360 | 0.032317664415 | 0.079635725930 |
| 0.400 | 0.005880723204 | 0.005904561849 | 0.020016678011 |
| 0.490 | 0.000033328815 | 0.000033329432 | 0.000200006669 |

[Trial.table_spec](../Rati/Condensation/ParityTrialExamples.lean) verifies the twelve decimal places of **all three columns** for every row in Lean. Two diagonal singleton tests enclose the exact mark probabilities after the trial bounds enclose the value.

Independent biased binary masks suffice. To use the same law on both sides, draw independently with masses $(q,r-q,1-r)$, marking the first atom on the left and the first two on the right. The inequalities $0<q<r<1$ hold whenever the pin exists. Only the mark probabilities are unique. Many choices of mask law and marked events give those probabilities. Strictly above the crossing this gives an [if-and-only-if test on the two laws](PARITY_EQUALITY.md#the-event-test). Every optimizer uses all three shared labels. A common binary mask law cannot attain the minimum there. At the crossing AND is still available on every mask law.

## Why a scalar equation works

For a shared message $S$ write $A=H(S\mid X)$, $B=H(S\mid Y)$ and $I=I(X;Y)=\log 2-h(p)$. The [two-reader objective](../Rati/Condensation/TwoReader.lean) is $\max(A,B,J)$ with $J=I+A+B-H(S)$. In particular,

$$
J-A=I-I(S;Y),\qquad J-B=I-I(S;X).
$$

Thus matching all three costs is exactly the pairwise information equality. The work is to show that an optimum really matches them.

**Spend both singleton budgets.** For a priority message with trial marks $x,y$, its [singleton costs](../Rati/Condensation/ParityPriority.lean) are

$$
2B=h(px)+h(dx),\qquad 2A=h(py)+(1-x)h(dy).
$$

For $a<1$, the function $h(px)+(1-a)h(dx)$ is strictly concave, starts at zero and ends at $(2-a)h(p)>2t$. Hence it crosses $2t$ exactly once and the affordable set is an initial interval. This argument works even if the function turns down near one. The constraint $B\le t$ forces $x\le q$. Increasing $x$ to $q$ only reduces $A$, so $A\le t$ also forces $y\le r$. The top corner $(q,r)$ is feasible and has $A=B=t$.

**Only silence contributes to the joint cost.** For a deterministic label, $J=I(X;Y\mid S)$. A left announcement fixes the left bit and a right announcement fixes the right bit. In either event the reports are independent. Under silence the joint bit masses before normalizing are

$$
\frac12
\begin{pmatrix}
d & p(1-y)\\
p(1-x) & d(1-x)(1-y)
\end{pmatrix}.
$$

Within each bit, the surviving mask choice adds no information about the other report. Transposing this table shows that $J$ is symmetric in the two marks even though the rule has an order.

Increasing a mark scales down a row or column. To see why that helps, give a row of masses $(a,b)$ the entropy $(a+b)h(a/(a+b))$. The contribution to $J$ is the entropy of the sum of the rows minus the sum of their entropies. Adding a positive multiple of the second row strictly increases this difference while the rows have different proportions. This follows by strict concavity of $h$ applied to the old sum and the added row. The determinant is positive for both marks below one. A mark of probability one makes $J=0$. [ParitySilence](../Rati/Condensation/ParitySilence.lean) proves this calculation, strict decrease and separate concavity.

**Balance the last cost.** At budget $t$, the least possible $J$ among priority rules satisfying both singleton constraints is therefore

$$R_p(t)=J(q,r)=I+t-F_p(t).$$

Both marks increase strictly and continuously with $t$. Hence $R_p$ decreases strictly from $I$, and $F_p$ increases by **more** than the increase in $t$. All three costs fit a trial budget exactly when $F_p(t)\ge I$. If the curves meet, the least feasible budget is the unique $t$ with $R_p(t)=t$. Any smaller mark in the feasible rectangle would increase $J$, so the minimizing mark pair is unique. If the curves fail to meet, every priority rule is strictly more expensive than AND. [ParityBudget](../Rati/Condensation/ParityBudget.lean) and [ParityBalance](../Rati/Condensation/ParityBalance.lean) prove these statements.

Two useful error checks follow for a pin of value $t$.

* A trial budget $u\in[0,h(p)/2]$ satisfies $|u-t|\le |F_p(u)-I|$.
* For **any** trial marks, $\min(A,B,J)\le t\le\max(A,B,J)$. Indeed, if both singletons exceed $t$, the first mark is at least $q$ and the second at least $r$. Then $J\le t$. This brackets the optimum even when the trial marks are approximate. In particular, equal pairwise informations force $A=B=J$ and the bracket collapses to a point. [`Pinned.optimal_iff_info`](../Rati/Condensation/ParityPinning.lean) proves the equivalence for arbitrary finite priority masks.

## Which bit should the readers flag?

Allow the left and right readers to run **any** Boolean tests $u(X)$ and $v(Y)$ on their own reports. Announce left if $u$ holds, right if only $v$ holds and neither otherwise. The tests can depend on both the bit and the mask, with different mask events at the two bit values.

**The same formula survives this change, for every noise level.** [Local.minimum](../Rati/Condensation/ParityLocalRule.lean) proves that the best choice between these rules and the parity-only solution still costs $V(p)$. Below $p_\star$ every such rule loses strictly. From $p_\star$ onward the pin wins or ties. Arbitrary finite extensions, renamings of the shared partition and decodable private slots are allowed.

There is also a converse for the tests themselves. With the order fixed, record their four probabilities conditional on their own bit, with bit zero first. At a pin $(q,r)$ the only minimizing rates, up to two symmetries, are

$$
\big(\Pr(u\mid0),\Pr(u\mid1)\big)=(0,q),
\qquad
\big(\Pr(v\mid0),\Pr(v\mid1)\big)=(0,r).
$$

One may flip both bits, or complement the second test, which just exchanges the last two messages. [Local.worst_iff](../Rati/Condensation/ParityLocalRule.lean) proves this test for the least cost at fixed flags, attained by raw private reports. Equal pairwise information is necessary here. The sufficiency argument above uses the original common-bit form.

**Why concentration works.** Write the rates as $(a,b),(c,d)$ and set $m(s,t)=(1-p)s+pt$. The [singleton costs](../Rati/Condensation/ParityLocalFlags.lean) are

$$
2B=h(m(a,b))+h(m(b,a)),\qquad
2A=(1-a)h(m(c,d))+(1-b)h(m(d,c)).
$$

After complementing the second test if necessary, $c+d\le1$. If $a+b\le1$ as well, using $(0,a+b),(0,c+d)$ lowers both costs weakly by [concavity of binary entropy](../Rati/Condensation/ParityLocalCosts.lean). For $B$ the two arguments move to the ends of their interval. For $A$ split the weights as $(1-a-b)(1,1)+(b,a)$. The first part has the same argument as $B$, and each entropy in the second part is at least $h(p(c+d))$.

Each message selects a rectangle of reports. Its contribution to $J$ is nonnegative. In the [silent rectangle](../Rati/Condensation/ParityLocalRectangle.lean), the mutual information times the mass is concave in the two retention rates on either axis. Thus a minimum at fixed sums occurs at endpoints. One bit is selected on each side. Do the choices agree?

For fixed marks $q,r$, set $k=1-2p$, $u=q/2$, $v=r/2$, $a'=1-u$, $b'=1-v$. Let $\Delta(k)$ be the joint cost for equal bit choices minus that for opposite choices. Then $\Delta(0)=0$ and

$$
\Delta'(k)=uv\log\frac{(1-k^2)((a'b')^2-u^2 v^2 k^2)}
{((a')^2-u^2 k^2)((b')^2-v^2 k^2)}.
$$

The numerator minus the denominator is just $-k^2(1-q)(1-r)$. [ParityOrientation](../Rati/Condensation/ParityOrientation.lean) proves that agreement strictly improves the joint cost for $0<q,r<1$. The concentrated rule spends nothing jointly on either announcement. That proves the third bound.

If $a+b>1$, the first announcement itself supplies the joint bound for the one-sided rule $(0,2-a-b),(0,0)$. Its right-reader cost is bounded by applying concentration to the complement of the first flag, and its left-reader cost is zero. Thus [Local.reduce](../Rati/Condensation/ParityLocalMinimum.lean) improves all three costs weakly, even if they have different budgets. The replacement may use different mask laws.

A general shared partition need not come from two local tests. For instance, a label can occupy diagonally opposite cells while omitting both other corners. The unrestricted lower bound below still needs a separate argument.

## Why the threshold is unique

Let $T=h(p)/2$ and $G(p)=H_3(\pi_p(T))+T-\log 2=T-R_p(T)$. The key to comparing two noise levels is to **keep the message law fixed**. [ParityTransport](../Rati/Condensation/ParityTransport.lean) checks the following argument without differentiating the inverse marks.

Fix a first mark $a$ and a second announcement of mass $m/2$. As the noise changes, use

$$b=1-(1-p)a,\qquad y=m/b.$$

Increasing $p$ decreases the required second mark $y$ or leaves it unchanged. The singleton cost $A$ satisfies

$$
\frac{d}{dp}(2A)
=\frac{(1-a)y}{b}\left[D(py)-D((1-p)y)\right],
\qquad D(x)=\log\frac{1-x}{x}.
$$

The bracket is at most $2D(p)$, since $p(1-py)\le(1-p)(1-(1-p)y)$. For $0<y\le1/2$ the prefactor is at most $1/2$. Thus $A-T$ cannot increase. Setting $a=0$ gives the same conclusion for $B-T$ at a fixed first mark.

The required bounds on the marks also follow. At $p=1/2$ a first mark of $1/4$ costs $h(1/8)>(\log 2)/2$. By the preceding comparison it is too expensive at every smaller noise as well. With $q\le1/4$, a second mark of $1/2$ costs at least $T$ since $h(p/2)\ge h(p)/2$ and $h((1-p)/2)\ge h(1/4)>2(\log 2)/3$.

Start with the balanced pair at $p$ and carry its announcements to $p'>p$. Both singleton costs fit the new budget. With $H(S)$ unchanged, the new joint cost is at most $\log 2-H(S)$, exactly the old joint cost. Rebalancing can only reduce it. Consequently,

$$
\boxed{G(p')-G(p)\ \ge\ \frac{h(p')-h(p)}2\ >0.}
$$

The [previously certified root](PARITY_THRESHOLD.md#the-priority-threshold-in-lean) is therefore the only one. In particular $|h(p)-h(p_\star)|\le 2|G(p)|$. This gives a check on threshold error independent of the score error bound above.

## The unrestricted converse

[ParityPinFormula](../Rati/Condensation/ParityPinFormula.lean) realizes $V(p)$ with two independent binary masks for **every** $p$. Use AND below $p_\star$ and the pinned rule from the crossing onward. [ParitySolution](../Rati/Condensation/ParitySolution.lean) proves the unrestricted converse in `pinScore_le`, the scalar maximum in `optimum_greatest` and the full classification in `fullSolution`.

For the value alone, one can reduce the converse to a finite table inequality. Write $\mathcal T(p,t)$ for `PinnedTableBound`. For every deterministic label table with at most four reports on each side and at most sixteen labels, if one label has positive mass and surprise below $2t$, require $\max(A,B,J)\ge t$. Lean proves the following equivalence in [`pinScore_window_iff`](../Rati/Condensation/ParityFlagReduction.lean).

$$
\boxed{\quad
(\forall p\in(0,1/2),\ \operatorname{optimum}(p)=V(p))
\iff (\forall p\in(0.157,0.30),\ \mathcal T(p,V(p))).\quad}
$$

Indeed the [four-report reduction](PARITY_THRESHOLD.md#why-four-reports-per-reader-suffice) applies to any cheaper model. The two singleton costs sum to less than $2t\le h(p)$, so [concentration](../Rati/Condensation/ParityConcentration.lean) supplies the required frequent label. Conversely every table can be realized with independent private masks at no higher cost. [ParityPinnedMinimum](../Rati/Condensation/ParityPinnedMinimum.lean) proves both directions of this reduction.

Lean proves a stronger statement about the pattern of every table that attains this bound. The [kernel-checked argument](PARITY_SOLUTION.md) uses rational price inequalities on rectangles of flag probabilities. There is also a separate calculation that subdivides the space of report weights and labels.

## Independent enumeration of report tables

The theorem `pinScore_all_iff` expresses the same boundary in the form used by [the checker](../examples/parity_threshold.cpp). The default mode proves `FourReportBound` on $[0.11,p_\star]$ by the [original threshold check](PARITY_THRESHOLD.md#independent-check-by-table-enumeration). The other two modes check $\mathcal T(p,V(p))$ on $[p_\star,1/5]$ and $[1/5,3/10]$. They cover closed intervals, including the exact crossing.

### Following the value between noise endpoints

Consider a noise interval $[p_0,p_1]$ and abbreviate $t=V(p)$. Use affine functions $U\ge t$ and $W\le I-t$. In the [same search over labelings and weight triangles](PARITY_THRESHOLD.md#complete-coverage), use four margins

$$A-U,\quad B-U,\quad W+A+B-H(S),\quad m-0.356,$$

where $m$ is the mass outside the frequent label. The checks $2U<-\log(1-0.356)$ and $W>0$ justify the mass cap and exclude a constant message. The [global peak bound](../Rati/Condensation/ParityPeak.lean) `pinScore_cap` also gives the needed cap directly for $V$ on the entire range. One nonzero vector of nonnegative prices with nonnegative weighted margin suffices for the value. A strictly positive margin also excludes a tie. The functions are separately concave in noise and each set of weights. [ParityInterpolation](../Rati/Condensation/ParityInterpolation.lean) proves the generic interpolation and exclusion steps `interpolate_adjusted` and `exclude_adjusted`. The partial label estimates in [ParityCells](../Rati/Condensation/ParityCells.lean) are unchanged.

To construct $U,W$, parametrize $p=p_0+u(p_1-p_0)$ with $u\in[0,1]$. Two polynomials propose trial marks. Their accuracy is immaterial to correctness. Interval arithmetic and the trial-pair bound give $t_-\le t\le t_+$ on **each entire cell** of a uniform subdivision into $2^{14}$ parts. Join endpoint upper bounds on $t$ by a line and raise it by the largest positive deficit against $t_+$ on any cell. Similarly lower the line for $I-t$ using $I-t_+$. This proves both affine comparisons throughout the interval.

The same cells certify that the optimal pair lies in a fixed rectangle $Q\times R$. At the lower corner both singleton costs are less than $t_-$ and at the upper corner both exceed $t_+$. The inverse comparisons in `Pinned.enclose` give the inclusion.

### Handling an exact tie at every noise level

Use the same [priority core, spare reports and copy tests](PARITY_THRESHOLD.md#the-neighborhood-of-equality). For a nonideal assignment of the spares at their extreme shares, check every combination of the two prices at the outer corners of the bias rectangle and the two noise endpoints. The affine comparisons above suffice there.

The **ideal core** has a moving tie. At fixed $p$ use the true score $t$ and write

$$M=J-t+\alpha(A-t)+\beta(B-t).$$

At the optimal pair $(q_t,r_t)$ all three terms vanish exactly. For trial marks $q,r$, take the lower of the two prices for $\beta$ if $q\le q_t$, the higher otherwise. Choose $\alpha$ from $r\le r_t$ in the same way. The combined margin is separately concave. To show that it increases going away from the pin, it suffices to verify a nonpositive derivative on the lower outer edge or a nonnegative derivative on the upper outer edge, as appropriate. Do this first for the $q$ coordinate, then for $r$.

With $s=q/2$, $v=(1-dq)r/2$, $z=1-s-v$ and $D(x)=\log((1-x)/x)$, the two derivatives are

$$
\begin{aligned}
2M_q&=(1+\beta)[pD(pq)+dD(dq)]-(1+\alpha)h(dr)
       -\log(z/s)+dr\log(z/v),\\
2M_r&=(1+\alpha)[pD(pr)+(1-q)dD(dr)]-(1-dq)\log(z/v).
\end{aligned}
$$

[ParityPinningPrices](../Rati/Condensation/ParityPinningPrices.lean) proves both identities, separate concavity and the implication from the signs to $M\ge0$. The checker verifies strict signs over $128\times128$ interval cells of noise and the other mark on each edge. Hence at any fixed noise and biases a single price pair works for the ideal core and **every** extreme choice of spare shares. Interpolate the two shares with that pair held fixed.

The following counts are for the default $2^{-50}$ interval arithmetic. Each row starts at the preceding endpoint, with the first starting at $p_\star$. The last column counts regions handled by the priority-core argument.

| Through $p$ | $Q$ | $R$ | Prices | Regions | Local |
|---:|---|---|---|---:|---:|
| 0.165 | [0.116, 0.131] | [0.135, 0.151] | 0.117, 0.142 | 6,900,115 | 461,285 |
| 0.170 | [0.112, 0.125] | [0.128, 0.143] | 0.110, 0.131 | 4,674,377 | 368,792 |
| 0.175 | [0.107, 0.120] | [0.122, 0.137] | 0.103, 0.122 | 4,090,760 | 232,084 |
| 0.180 | [0.103, 0.115] | [0.116, 0.130] | 0.097, 0.114 | 5,488,204 | 370,737 |
| 0.185 | [0.099, 0.110] | [0.111, 0.124] | 0.091, 0.107 | 4,823,177 | 359,266 |
| 0.190 | [0.094, 0.106] | [0.105, 0.118] | 0.085, 0.100 | 5,086,518 | 388,994 |
| 0.195 | [0.090, 0.101] | [0.100, 0.112] | 0.080, 0.094 | 5,334,857 | 343,467 |
| 0.200 | [0.086, 0.097] | [0.095, 0.107] | 0.075, 0.088 | 6,066,570 | 426,220 |

The eight bands above use `--pinning`. Their total is 42,464,578 regions, including 2,950,845 local ones. The `--middle` run continues from the exact rational endpoint $1/5$. Here the marks shrink faster relative to their size. The checker uses narrower bands and proposes boxes and prices from four degree-eight polynomials in $20p-5$. It verifies enclosure and all derivative signs afresh. For an extra report that differs from its group, the share limit is $0.10$ in a marked group and $0.05$ otherwise, in both the extreme-share check and the containment test. Copies still use $0.60$. The search also tries zero and the two endpoint prices on each singleton, with joint price one.

| Interval | Width | Bands | Regions | Local |
|---|---:|---:|---:|---:|
| $[0.20,0.24]$ | 0.005 | 8 | 78,011,475 | 8,861,899 |
| $[0.24,0.26]$ | 0.004 | 5 | 51,852,707 | 5,797,629 |
| $[0.26,0.28]$ | 0.0025 | 8 | 83,754,721 | 9,369,956 |
| $[0.28,0.30]$ | 0.002 | 10 | 122,444,439 | 13,721,874 |
| **Total** | | **31** | **336,063,342** | **37,751,358** |

### Reproduction

Run `lake build Rati.Condensation.ParityTrialExamples examples/Condensation.lean` for the [Lean proof and examples](../examples/Condensation.lean). The [Python calculation](../examples/parity_pinning.py) checks the displayed scores and biases separately. It bisects in floating point and verifies rounded digits with rational bounds from the full probability tables. The C++ modes below independently check the table inequalities.

```sh
lake build Rati.Condensation.ParityPinFormula Rati.Condensation.ParityPinningPrices \
  examples/Condensation.lean
python3 -B examples/parity_pinning.py
g++ -std=c++20 -O3 -fopenmp examples/parity_threshold.cpp -o /tmp/parity_threshold
OMP_NUM_THREADS=8 /tmp/parity_threshold
OMP_NUM_THREADS=8 /tmp/parity_threshold --pinning
OMP_NUM_THREADS=8 /tmp/parity_threshold --middle
```

Run all three modes to reproduce the numerical cross-check. The checker requires signed 128-bit integers. OpenMP is optional. Each successful run ends with `All regions certified.` The count of regions visited can depend on precision. For the [classification of unrestricted ties](PARITY_EQUALITY.md#strict-interval-certificates), the search requires strict separation away from the ideal patterns, including whenever a nonideal spare assignment has positive interpolation weight.
