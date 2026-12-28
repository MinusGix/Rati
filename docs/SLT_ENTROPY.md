# What survives when the decision gap vanishes?

For equal model odds, retaining half of the posterior non-null mass
also retains half of any positive reward moment to leading order.
How much better can a decision maker do by choosing the records
carefully?

The [equal-odds example](../RatiSLTExamples/Entropy.lean) gives an
answer in terms of $t=2+\sum_i d_i^2$, the accumulated probe strength
plus two. The score cutoff that retains a fraction $b+o(1)$ of the
non-null mass saves a further

$$
 \frac{-2b\log b+o(1)}{\log t}
$$

of total reward loss compared with retaining records at random at
the **same actual non-null share**. For every fixed power $p>0$ the
largest possible saving is asymptotic to $2/(e\log t)$, attained at
$b=1/e$. The leading constant is the same for absolute and squared loss.

## Setup

Use [the three models](SLT_THREE_MODELS.md) with nonnegative prior
weights $r:1:\rho$. The null has reward and signal zero. The direct
branch has signal $x$ and the latent branch has signal $xy$, with
independent uniform coordinates on $[-1,1]$ and reward $x$ in both.
The known probe multipliers satisfy $|d_i|\le1$. At zero reward the
observed choices $a_i$ are independent fair bits within each row.
Assume $t\to\infty$. Both the probes and the prior weights can change
deterministically with sample size.

Write $B_0$ for the posterior probability of either non-null branch
and $A_p$ for the posterior mean of $|x|^p$. A measurable rule $h$
assigns a probability of retaining each record. The fraction of
report $F$ retained is $C_F(h)=\mathbb E[hF]/\mathbb E F$, averaging
over action records. At fixed $C_{B_0}$ the [exact finite-sample
rule](SLT_POSTERIOR_CUT.md) minimizes $C_{A_p}$ by retaining low
absolute scores first.

Use the [adjusted odds](SLT_HIDDEN_REWARD.md#means-at-moving-odds)

$$
 U=\frac{\sqrt t\,r}{1+\rho(\frac12\log t+e^{1/2})},
 \quad w=\sqrt{2\log U/t},\quad L=\log(1/w).
$$

Assume $U\to\infty$ and $\log U=o(t)$. Define the convenient
asymptotic rule $h_b$ by the observable cutoff

$$
 \frac{(\sum_i d_i(2a_i-1))^2}{2t\log U}\le b^2.
$$

## Two thresholds

Set $a=pw^p/(p+1)$. The [first threshold](SLT_HIDDEN_REWARD.md#the-gap-identifies-the-scale-of-the-odds)
is $\rho$ of order $a$. If $\rho/a\to\infty$, the non-null and
reward shares approach each other for every rule. To distinguish
rules in this regime, set

$$
 s=\frac{a+\rho^2}{(a+\rho)(1+\rho L)},\qquad
 m=\frac{\rho^2}{a+\rho^2},\qquad
 F_m(b)=(1-m)(b-b^{p+1})+m(-b\log b).
$$

Use $0\log 0=0$. The [sharp bound](../RatiSLT/RewardTradeoff.lean) is

$$
 G(h)=\frac{C_{B_0}(h)-C_{A_p}(h)}{s}
 \le F_m(C_{B_0}(h))+o(1),\qquad
 C_{B_0}(h_b)=b+o(1),\quad G(h_b)=F_m(b)+o(1).
$$

These errors are uniform over rules and over $b\in[0,1]$ respectively,
along any allowed sequence of odds. The [second threshold](../RatiSLT/ContrastScale.lean)
is $\rho$ of order $\sqrt a$. The shape of the remaining advantage can
still change after the first-order advantage disappears.

| Latent odds | Leading scale $s$ | Limiting curve |
| --- | --- | --- |
| $\rho/a\to c\ge0$ | $1/(1+c)$ | $b-b^{p+1}$ |
| $a\ll\rho\ll\sqrt a$ | $a/\rho$ | $b-b^{p+1}$ |
| $\rho/\sqrt a\to k>0$ | $\sqrt a(k+1/k)$ | $F_{k^2/(1+k^2)}$ |
| $\sqrt a\ll\rho$ | $\rho/(1+\rho L)$ | $-b\log b$ |

Here $\ll$ means a ratio tending to zero. If $\rho L\to\infty$,
the [last scale](../RatiSLT/EntropyLimit.lean) simplifies to $1/L$.
At equal odds $L\sim\frac12\log t$.
The [least favorable odds](SLT_SADDLE.md) lie at the second threshold.
A single cutoff gives a sharp guarantee across the prior sequences there.

## Stability and the free choice of budget

The [scaled tradeoff](../Rati/Learning/ScaledTradeoff.lean) gives the relative equivalent

$$
 \operatorname{TV}(B_0,A_p)\sim s\max_{0\le b\le1} F_m(b),
$$

where total variation compares the sampling laws tilted by each report.
The [unique optimal budget](../Rati/Learning/PowerGain.lean) solves

$$
 (1-m)(1-(p+1)b^p)+m(-\log b-1)=0.
$$

It decreases continuously and strictly from $(p+1)^{-1/p}$ to $1/e$.
The [stability theorem](../Rati/Learning/TradeoffStability.lean) says
that $C_{B_0}(h)-b\to0$ and $G(h)-F_m(b)\to0$ together are equivalent
to $C_{B_0}(|h-h_b|)\to0$. This holds for moving targets. For a free
budget, attaining total variation up to $o(s)$ in the displayed
direction forces agreement with the cutoff at the optimal budget.

## Where the entropy term comes from

The [latent signal density](SLT_POSTERIOR_CUT.md#finite-samples)
contributes $-\log|u|$. Subtract the constant $L$ times the direct
evidence before taking retained shares. The [residual](../RatiSLT/CenteredEvidence.lean)
can be bounded using small positive moments and evidence on a short
interval. At power $q>0$ the resulting [cutoff curve](../RatiSLT/EntropyCurve.lean)
is approximated by $(b-b^{q+1})/(q(q+1))$. Its [error from entropy](../Rati/Learning/PowerEntropy.lean)
is at most $5q$ on the entire interval. Taking $q$ small after bounding
the empirical error avoids differentiating an asymptotic formula.
The [exact decomposition](../RatiSLT/NormalizedContrast.lean) then
weights this correction and the direct power deficit. The two
[normalized coefficients](../RatiSLT/ContrastCoefficients.lean) differ
from $m$ and $1-m$ by terms going to zero.

Run `lake build RatiSLTExamples.Entropy` to check the example.
