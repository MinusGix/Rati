# When can we ignore a model?

A learner sees one action at each age $i=1,\ldots,n$. Its log odds
are $2 i^{-\alpha} f$. The learner has two explanations for a small
signal. In the direct model $f=x$ and in the latent model $f=xy$.
The reward $x$ and the hidden amplitude $y$ are independent uniforms
on $[-1,1]$. Both models have the same independent prior on the
exponent $\alpha$, drawn once for the history.

Deployment costs $x^2$. Call its posterior mean $D$ in the direct
model, $L$ in the latent model and $A$ after Bayesian model averaging.
Write $\rho$ for the prior odds of latent against direct, $P$ for the
posterior probability of direct and $K$ for the latent marginal
likelihood divided by the direct one.

**Example.** Give $\alpha$ a uniform prior on $[0,1/2]$. Let
$B=\sum_{i=1}^n 1/i$ and $\rho=1/\sqrt B$. On fair data the direct
model receives posterior probability tending to one. Yet at a safe
price of $\rho/4$, with probability tending to one the direct model
says deploy and the averaged model says take safety. The safe price
shrinks here. At any fixed positive price both eventually recommend
deployment in probability. [At a nonzero signal](SLT_NONZERO.md)
the disagreement can persist at a fixed price and fixed model odds,
almost surely.

[Adding an exact zero-reward model](SLT_NULL_CHOICE.md) can make the
effect of model averaging on a typical record much larger than its
relative effect on the mean, even with a known schedule.

## A finite identity for any signal likelihood

Take any positive continuous likelihood $F(u)$ of the observed
record given a scalar signal $u$. It can already average over shared
nuisance parameters, including speed. For every real $r\ge0$,

$$
\mathbb E_x[|x|^r F(x)] +
 r\,\mathbb E_{x,y}[|x|^r F(xy)] = \mathbb E_x[F(x)].
$$

The [proof](../RatiSLT/ProductModel.lean) integrates the derivative of
$(1-|t|^r)\int_{-t}^t F(u)\,du$ on the two sides of zero. The boundary
terms vanish. The factors $1/2$ and $1/4$ in the uniform priors matter.

Consequently the model-averaged posterior mean of $|x|^r$ **equals
$P$ exactly when $\rho=r$**, and is smaller exactly when $\rho<r$.
For squared cost this means prior probabilities $1/3$ direct and
$2/3$ latent. With general odds, the [finite formulas](../RatiSLT/ProductOdds.lean)
are

$$
2 K L=1-D,\qquad P=\frac{1}{1+\rho K},\qquad
A=P\left(D+\frac{\rho}{2}(1-D)\right).
$$

[HistoryModels](../RatiSLTExamples/HistoryModels.lean) instantiates
these identities with the same observed signs in both models.
At zero signal the data have the same fair law under both explanations.
A large Bayes factor here is evidence about how much prior mass each
model gives nearly fair histories. It cannot identify which mechanism
produced this particular zero.

## What the evidence favors at zero

For any speed law supported on $[0,1/2]$, both $D$ and $L$ tend to
zero almost surely on fair histories. Thus $K\to\infty$, $KL\to1/2$
and for each fixed $\rho>0$ we have $P\to0$ and $A/L\to1$.
[One probability-one event](../RatiSLTExamples/HistoryChoice.lean)
works for all sequences of supported speed laws, even ones chosen
after reading the record. In that case the formulas are evaluated
with those weights, without claiming a single coherent prior over time.

For quantitative results fix the speed prior on $[0,b]$ with $b\le1/2$
and assume the [endpoint mass law](SLT_HISTORY_EVIDENCE.md#two-contributions-to-free-energy)
for $b-\alpha$. This covers a uniform interval ending at $b$ and an
atom at $b$. Put $B=\sum_{i=1}^n i^{-2b}$ and $T=\log B$. Then

$$
\mathbb E_0 |2K-T|=O(1),\qquad
\mathbb E_0 |L-1/T|=O(T^{-2}).
$$

For fixed $\rho>0$, the [leading constants](../RatiSLTExamples/HistoryConstants.lean)
give

$$
\mathbb E_0 |P-2/(\rho T)|+\mathbb E_0|A-1/T|=O_\rho(T^{-2}).
$$

Here $\mathbb E_0$ averages over fair records. The constants come
from a [bound on each record](../RatiSLTExamples/HistoryFactor.lean).
Writing $G$ for the direct posterior mean of $b-\alpha$,

$$
|2K-T|\le BD + 2e^{1/2}+2(\log n)G.
$$

The [lower bound](../RatiSLT/ProductProbe.lean) integrates the signal
mass inside shrinking intervals. For the upper bound we first fix a
speed and use symmetry of the binary likelihood. We then average
using the [direct posterior on speed](../RatiSLTExamples/HistorySlices.lean).
A [second bound at scale $\sqrt B$](../RatiSLT/ProductConstant.lean)
controls reciprocals on records with unusually small $K$.

## Two thresholds

Allow the odds $\rho=\rho_n\ge0$ to vary deterministically with the
horizon. Put $u=\rho/(2+\rho T)$. The [probability](../RatiSLTExamples/HistoryOdds.lean)
and [cost increment](../RatiSLTExamples/HistoryIncrement.lean) estimates
hold uniformly over these odds with a constant independent of $\rho$,

$$
\mathbb E_0 |(1-P)-Tu|\le C u,\qquad
\mathbb E_0 |(A-D)-u|\le C u/T.
$$

The second estimate resolves a small change even when the direct
cost itself is much larger. It uses a second moment of the posterior
speed gap. The [two equivalences](../RatiSLTExamples/HistoryThresholds.lean)
are

| What can be discarded? | Necessary and sufficient condition |
| --- | --- |
| Latent posterior mass, $\mathbb E_0(1-P)\to0$ | $\rho_n\log B\to0$ |
| Change in cost on the direct scale, $B\,\mathbb E_0|A-D|\to0$ | $\rho_n B\to0$ |

Between the thresholds, if $\rho_n B\to\infty$ and
$\rho_n\log B\to0$, then for every $\epsilon>0$ the
[decision reversal](../RatiSLTExamples/HistoryReversal.lean) satisfies

$$
\Pr_0\{P>1-\epsilon,\quad D<\rho_n/4<A\}\longrightarrow 1.
$$

The two recommendations differ on the same record. The high posterior
weight of one model alone gives no relative error guarantee at a
shrinking decision threshold.
