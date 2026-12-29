# Agreement about the population, disagreement about the prediction

Two analysts observe the same [retained sign records](SLT_PREDICTION_VOLUME.md).
One allows a fraction of people to differ from the rest. The
other allows a shift affecting everybody. Their [priors](SLT_EQUAL_MEAN_PRIORS.md)
agree on the full distribution of the population mean. Each
assigns probability $0<p<1$ to the pure population $H=\delta_1$.

Let $B_n=\sum_{i<n}N_i m_i d_i^2\to\infty$ with
$\sup_i m_i d_i^2<\infty$. Predict a fresh signal $X$ as
$+1$ at loss $B_n^\delta(1-X)^2$ or $-1$ at loss $(1+X)^2$.
Fix $1<\delta<3/2$. Write $Q_0,Q_1$ for the two prior predictive
probabilities of the **whole record** $Y_n$ and $\Pi_0,\Pi_1$
for the two posterior distributions over populations.

For every $\varepsilon>0$, conditional on $H$, the probability
that all three statements hold **together** tends to one.

1. The Bayes factor is close to neutral,
   $|Q_0(Y_n)/Q_1(Y_n)-1|<\varepsilon$.
2. The posterior probabilities of every measurable event differ
   by less than $\varepsilon$, uniformly over events.
3. The shift analyst predicts $+1$. The contamination analyst
   predicts $-1$.

[`uniform_evidence_conflict`](../RatiSLTExamples/PredictionMerging.lean)
proves this for any two distinct members of the equal-mean family
at a price strictly between their critical powers. It is a limit
in probability under $H$, an event with fixed positive prior mass.
It makes no claim that the Bayes factor is close to one at every
other true population.

## Where the decision comes from

For these priors the expected posterior distance tends to zero.
The two-sided order **in probability** of their distance is
$B_n^{-1/2}$. Conditional on $H$ the statistics scale as follows.

| Posterior quantity | Contamination | Shift |
| --- | --- | --- |
| Probability away from $H$ | $B_n^{-1/2}$ | $B_n^{-1/2}$ |
| Expected $(1-X)^2$ | $B_n^{-1}$ | $B_n^{-3/2}$ |
| Priced cost of $+1$ | $B_n^{\delta-1}$ | $B_n^{\delta-3/2}$ |

The first row measures how much probability lies away from
the atom. The second also measures how costly the remaining
possibilities are. For a given mean gap $K=1-E X$, contamination
has cost $2K$ and shift has cost $K^2$. An increasing price
can amplify the difference. The [cost of using one rule](SLT_RISK_BUDGET.md)
quantifies the resulting conflict even for randomized decisions.

For [nearby equivalent priors](SLT_EQUIVALENT_PRIORS.md) even the
actions can agree with probability tending to one. Rare disagreements
can still carry unbounded expected regret.

## General results behind the example

For a finite observation and an arbitrary measurable state
space, [`posteriorTV`](../RatiSLT/PosteriorVariation.lean) takes
the supremum of the absolute posterior probability difference
over all measurable sets. On a record possible at a common prior
atom $x$, write $e_\pi=1-\Pi_\pi(\{x\}\mid Y)$. Then

$$
\|\Pi_\pi-\Pi_\nu\|_{\rm TV}\le\max(e_\pi,e_\nu),\qquad
Q_\pi(Y)(1-e_\pi)=\pi(\{x\})P_x(Y).
$$

* For an [endpoint scale](../RatiSLT/EndpointScale.lean) with
  $K(w)>0$ for $w\ne x$, [the expected off-atom mass](../RatiSLT/EndpointConcentration.lean)
  tends to zero under $P_x$. This uses a bounded inverse moment
  of a likelihood tilt and dominated convergence. Both priors
  may otherwise be arbitrary.
* Consequently [expected total variation](../RatiSLT/EndpointMerging.lean)
  tends to zero. The [Bayes factor](../RatiSLT/EndpointBayesFactor.lean)
  converges in probability to the ratio of the two prior atom masses.
* When the measures restricted to the complement of $x$ are mutually
  singular, the variation bound is [an equality](../RatiSLT/SeparatedPriors.lean).
  With power-log volumes the [larger unweighted volume](../RatiSLT/SlabVariation.lean)
  gives the two-sided order in probability. For the family here, the
  relation $E(1-X)^2=4(K/2)^{1+z}$ identifies the family parameter
  $z$ whenever $0<K<2$. The uniform component assigns zero probability
  to the two exceptional radii.
