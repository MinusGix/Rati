# When two reward losses disagree on which records matter

The [same score cutoff](SLT_POSTERIOR_CUT.md) minimizes every positive
reward moment at a fixed share of non-null posterior mass. What happens
when we hold the share of **another reward moment** fixed?

In the three-model experiment, put $A_p=\Pi(|x|^p)$ for the posterior
reward moment and write the prior odds as $r:1:\rho$ for the null,
direct and latent branches. Take any two powers $0<p<q$. The
[ordering theorem](../RatiSLT/RewardPowerFlip.lean) gives a sharp answer
for fixed $\rho\ge0$.

| Latent odds | Does $A_q/A_p$ increase with absolute score? |
| --- | --- |
| $\rho=0$ | Yes, strictly between distinct absolute scores |
| $0<\rho<p$ | Some pair violates the order for every sufficiently large sample size |
| $\rho\ge p$ | Yes, strictly between distinct absolute scores |

The positive results hold at every sample size for
[arbitrary designs](../RatiSLT/RewardPowerOrder.lean). For the negative
result assume $|d_i|\le1$ and $t=2+\sum_i d_i^2\to\infty$. The same pair
works for all null weights $r\ge0$. Failure of increasing order does
not by itself give decreasing order. The example below rules out both.

## A crossing for absolute and squared loss

Take weights $1:1:1-\sqrt{\log(t)/t}$, valid even for the first row.
Use [the adjusted score](SLT_HIDDEN_REWARD.md#means-at-moving-odds)
$X=Z_t^2/(2\log U)$ and width $w=\sqrt{2\log U/t}$. Under zero reward,
with independent fair choices in each row, let $C_p(b)$ be the fraction
of mean $A_p$ contributed by $X\le b^2$. For each $0\le b\le1$ the
[formal example](../RatiSLTExamples/PowerCrossing.lean) gives

$$
 \frac{C_2(b)-C_1(b)}{w^2}\longrightarrow
 \frac{b(1-b)(1-2b)}{6}.
$$

For large enough samples the squared loss has a larger share at
$X\le1/16$ and a smaller share at $X\le9/16$. This also forces an
ordering of individual records. Write $m=\mathbb E A_2/\mathbb E A_1$.
All three events in the table have **positive probability** in the
same row for every sufficiently large row.

| Score region | Relative size on the event |
| --- | --- |
| $X\le1/16$ | $A_2/A_1>m$ |
| $1/16<X\le9/16$ | $A_2/A_1<m$ |
| $X>9/16$ | $A_2/A_1>m$ |

The [general crossing argument](../Rati/Learning/ReportCrossing.lean)
subtracts the two cumulative shares to handle the middle region.
The probabilities need not be bounded away from zero.

## The common contribution and its sign

Write $D_p$ for the direct branch contribution to $A_p$ in the full
posterior, with $D_0$ the probability of that branch. The product
integral gives an [exact identity](../RatiSLT/BranchMoment.lean)

$$
 A_p=\frac{\rho}{p}D_0+\left(1-\frac{\rho}{p}\right)D_p .
$$

At $\rho=p$ the reward moment is precisely the direct probability.
On either side the [ordering of $A_p/D_0$](../RatiSLT/BranchOrder.lean)
changes direction. The ordering of $A_p$ relative to the combined
non-null mass stays increasing.

For a retention rule $h$ let $C_F(h)=\mathbb E[hF]/\mathbb E F$.
Under the [moving odds assumptions](SLT_HIDDEN_REWARD.md#means-at-moving-odds)
$U\to\infty$ and $\log U=o(t)$, one has

$$
\begin{aligned}
 r\mathbb E D_p &\sim \frac{w^{p+1}}{p+1},\\
 C_{A_p}(h)-C_{D_0}(h) &= \beta_p(C_{D_p}(h)-C_{D_0}(h)),\\
 \beta_p &=
 \frac{(p-\rho)w^p}{p w^p+(p+1)\rho}\,(1+o(1)).
\end{aligned}
$$

The first line holds for $p\ge0$. The other two require $p>0$.
The [shift](../RatiSLT/BranchShift.lean) is exact before approximating
its coefficient. The multiplicative error still works when the
numerator vanishes. A [global bound](../RatiSLT/FactorFloor.lean) on
the evidence ratio $K$ is useful for the [first line](../RatiSLT/BranchMean.lean).
The latent multiplier interval of width $1/(1+|\mathrm{score}|)$
next to one gives $K\ge1/(2e(1+|\mathrm{score}|))$ even on extreme
records. This permits arbitrarily large latent odds in these estimates.

## Resolving a tie between leading terms

When $\rho\to c>0$ the two score shares have the same limit $b$,
but the [difference](../RatiSLT/BranchContrast.lean) satisfies

$$
 \frac{C_q(b)-C_p(b)}{w^p}\longrightarrow
 \frac{p-c}{(p+1)c}(b-b^{p+1}).
$$

For $c<p$ this positive limit yields the violating pair in the table.
The largest absolute share difference over all measurable rules,
divided by $w^p$, tends to $|p-c|/((p+1)c)$ times the maximum of
$b-b^{p+1}$ on $[0,1]$.

When $\rho\to p$ and $(p-\rho)/w^{q-p}\to d$, the finer scale gives

$$
 \frac{C_q(b)-C_p(b)}{w^q}\longrightarrow
 \frac{d}{p(p+1)}(b-b^{p+1}) -
 \frac{q-p}{p(q+1)}(b-b^{q+1}).
$$

The crossing above takes $p=1$, $q=2$, $d=1$.

Run `lake build RatiSLTExamples.PowerCrossing` to check the example.
