# What signal risk misses about reward risk

A policy can be nearly indifferent because the reward is small or
because its response to reward is weak. These explanations imply
different losses when the response changes.

Take [three models](SLT_THREE_MODELS.md) with equal prior weights and
a true reward of zero. Write $x$ for reward and $u$ for the signal.
The null has $x=u=0$, the direct model has $u=x$, and the latent model
has $u=xy$. Consider the same records $G=\{Z_t^2\le\frac14\log t\}$
throughout. These records have probability tending to one. Their
[shares of three sampling means](../RatiSLTExamples/HiddenReward.lean)
are

| Quantity reported by the learner | Limiting share on $G$ |
| --- | --- |
| Posterior probability of either non-null branch | $1/2$ |
| Posterior mean of $u^2$ | $1/8$ |
| Posterior mean of $x^2$ | $1/2$ |

Even the **ratio of the two mean losses** goes to zero, signal over
reward. A good assessment of the current choices can leave substantial
uncertainty about reward after a change in the response.

## Means at moving odds

Assume fixed multipliers $|d_i|\le1$, $t=2+\sum_i d_i^2\to\infty$,
and independent fair choices within each row. For the deterministic
prior weights $r:1:\rho$, put

$$
 v=\frac{r}{1+\rho(\frac12\log t+e^{1/2})},\quad
 U=\sqrt t\,v,\quad w=\sqrt{2\log U/t},\quad L=\log(1/w).
$$

Assume $U\to\infty$ and $\log U=o(t)$. The weights may change with
sample size. For $p>0$ let $A_p$ and $B_p$ be the posterior means of
$|x|^p$ and $|u|^p$. Define $B_0$ as the posterior probability of the
two non-null branches. The [signal](../RatiSLT/SignalMean.lean) and
[reward](../RatiSLT/AdjustedRecords.lean) equivalents give

$$
\begin{aligned}
 r\,\mathbb E B_0 &\sim w(1+\rho L),\\
 r\,\mathbb E B_p &\sim w(1+\rho L)\frac{w^p}{p+1},\\
 r\,\mathbb E A_p &\sim w\left(\frac{w^p}{p+1}+\frac{\rho}{p}\right).
\end{aligned}
$$

There is a useful [conditional reading](../RatiSLT/SignalConditional.lean).
Generate an action record under the null, draw from its posterior,
then condition on a non-null branch. This divides the means in the
last two rows by the mean in the first row. The conditional signal
moment is asymptotic to $w^p/(p+1)$. For fixed positive $\rho$, the
conditional reward moment is asymptotic to $1/(p L)$.
Conditioning separately within each record would give a different
weight to each record.

## The gap identifies the scale of the odds

For $p>0$ define the missed fraction $g_p$ and the critical odds $a_p$ by

$$
g_p=1-\frac{\mathbb E B_p}{\mathbb E A_p},\qquad
a_p=\frac{p}{p+1}w^p.
$$

Since $|u|\le|x|$, [each record](../RatiSLT/SignalWeights.lean) gives
$B_p\le A_p$. The [moving approximation](../RatiSLT/SignalGap.lean) is

$$
g_p=\frac{\rho}{a_p+\rho}+o(1).
$$

The error is absolute. For any $c\ge0$ we have both directions

$$
g_p\to\frac{c}{1+c}\iff \rho/a_p\to c,\qquad
g_p\to1\iff \rho/a_p\to\infty.
$$

For instance, in the range $w^2\ll\rho\ll w$, the signal misses almost
all mean squared reward loss and a vanishing fraction of mean absolute
reward loss.

## Reading the gap from scores

Let $C_F(h)=\mathbb E[h F]/\mathbb E F$ for a report $F$ and a
measurable retention probability $h$. A [common relation](../RatiSLT/SignalRecords.lean)
holds uniformly over all such rules, even ones varying with sample size,

$$
 C_{A_p}(h)=(1-g_p) C_{B_p}(h)+g_p C_{B_0}(h)+o(1).
$$

The shape under $B_p$ for $X=Z_t^2/(2\log U)$ is $x_0^{(p+1)/2}$
at $0\le x_0\le1$, including $p=0$. Thus every fixed interior
threshold recovers the gap even when it oscillates,

$$
 g_p=\frac{C_{A_p}(1_{\{X\le x_0\}})-x_0^{(p+1)/2}}
              {\sqrt{x_0}-x_0^{(p+1)/2}}+o(1).
$$

At $p=2$ and $x_0=1/4$ this becomes $(8 C_{A_2}-1)/3$.
These are repeated-sampling quantities. The theorem does not estimate
a prior from one observed record.
See [one cutoff for signal and reward](SLT_POSTERIOR_CUT.md) for the
exact ranking and the largest separation over all retention rules.

## Why the signal has a different curve

In the latent model the product signal has a logarithmic density near
zero. Weighting its likelihood by $|u|^p$ leaves the factor
$\log(1/w)$ at the cutoff. Two [finite inequalities](../RatiSLT/SignalComparison.lean)
bound the errors by the next even moment and the evidence from
$|y|\le w$. The latter evidence, divided by the likelihood at zero,
has [mean exactly $w$](../RatiSLT/ShortEvidence.lean). After scaling,
both errors vanish because $\rho/(1+\rho L)\le 1/L$.
The bound for scores beyond the [comparison range](../RatiSLT/SignalEnvelope.lean)
uses the exponential square moment under the null.

Run `lake build RatiSLTExamples.HiddenReward` for the example.
