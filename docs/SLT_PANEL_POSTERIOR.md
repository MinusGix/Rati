# What the posterior learns from a fresh panel

A learner with a countable prior can recover the **exact population**
in a design where a learner with a different prior cannot even recover
the **third moment**. Both learners know the sampling law and use
Bayes' rule. The distinction comes from which alternatives their priors
put weight on.

Consider [two actions per person](../RatiSLTExamples/TwoActions.lean),
mismatch $d_n=1/(n+1)$ and $N_n=(n+1)^n$ people. Write $M_j$ for the
$j$th moment of the signal population. [PriorContrast](../RatiSLTExamples/PriorContrast.lean)
proves two statements for exactly this design.

* For any countably supported prior and each population of positive
  prior mass, the expected posterior mass of that population tends to one.
  The prior can put mass on a dense list. Every bounded measurable
  decision also has vanishing integrated squared loss.
* For every $c<1/16$ there is **one fixed atomless prior** under which
  the posterior mean of $M_3$ eventually incurs squared loss at least
  $c$, averaged over the prior and the data. The prior can depend on
  $c$. It stays fixed as the panel size grows.

The second statement also holds with one action per person, where
countable priors still learn $M_3$. [The one-action example](SLT_POPULATION_LISTS.md#a-single-action-can-reveal-a-higher-odd-moment)
explains why such priors can fail to learn $M_2$.

The distinction depends on discarding previous panels. With
[all the earlier panels retained](SLT_RETAINED_PANELS.md), the
same design recovers the whole law uniformly, and every fixed prior
learns every continuous scalar decision in mean square.
[The criterion for one prior](SLT_POOLED_PRIOR.md) explains when a
decision can still be learned with fewer informative observations.

## The experiment and the thresholds

A prior $\pi$ draws a population $\mu$ of signals in $[-1,1]$. At stage
$i$ each of $N_i$ people draws one independent $x\sim\mu$ and makes
$m_i$ conditionally independent choices with sign mean $\tanh(d_i x)$.
The learner knows the positive mismatch $d_i\to0$ and uses the current
stage alone. The observation law $P_i(\mu)$ is the distribution of the
whole panel. In its prior predictive law $\int P_i(\mu)\,d\pi(\mu)$ the
same population is shared by **all** people.

For a continuous real decision $g$, the posterior report and risk are

$$
  \widehat g_i(y) =
  \frac{\int g(\mu) P_i(\mu)(y)\,d\pi(\mu)}
       {\int P_i(\mu)(y)\,d\pi(\mu)},\qquad
  R_i(\pi,g)=\mathbb E_{\pi,P_i}
        [(\widehat g_i(Y)-g(\mu))^2].
$$

The report on a prior-predictive null outcome does not affect the
risk. A fresh posterior draw of the decision has exactly twice this
integrated loss. See [ReportRisk](../RatiSLT/ReportRisk.lean) and
[BayesConsistency](../RatiSLT/BayesConsistency.lean).

Call a positive order $j$ sufficiently sampled when
$N_i\min(1,m_i d_i^2)^j\to\infty$. In each row of the table, the
criterion for $R_i(\pi,g)\to0$ is that populations agreeing on the
listed moments must have the same $g$.

| Quantifier over fixed priors | Which sufficiently sampled orders count |
| --- | --- |
| [Every countably supported prior](../RatiSLT/PanelPosterior.lean) | Odd orders, plus even orders if eventually $m_i\ge 2$ |
| [Every atomless prior](../RatiSLT/PanelBayesCriterion.lean) | Orders $j$ with eventually $m_i\ge j$ |
| [Every prior](../RatiSLT/PanelBayesCriterion.lean) | Orders $j$ with eventually $m_i\ge j$ |

The last two criteria also characterize the existence of a single
[uniformly consistent estimator](SLT_BATCH_MOMENTS.md) independent
of the prior. Convergence of posterior risk is required separately for
each prior. The equivalence allows oscillating sample sizes.

## Why countable priors work

[AtomicPriors](../RatiSLT/AtomicPriors.lean) gives a criterion for one
particular countably supported prior in **any** sequence of finite
experiments. Each pair of positive-mass parameters with different
answers must admit tests with both errors tending to zero. For
sufficiency, enlarge a finite list of candidates as the tests improve.
The resulting estimator is consistent at each atom. Clip the estimator
to a bound for the decision, integrate by dominated convergence, then
use posterior optimality. For necessity, integrated risk bounds the risk
at each atom times its mass. A consistent posterior mean distinguishes
two atoms with different answers.

Apply the same argument to the indicator of the entire correct answer
class. [AnswerMass](../RatiSLT/AnswerMass.lean) obtains convergence of
its expected posterior probability to one even when incorrect answers
can be arbitrarily close. This addresses recovery of the value itself,
including the case of several candidates with one value.

## Why diffuse priors can be harder

Suppose two populations agree below order $k$ and have different
decisions. Choose small neighborhoods on which the decisions stay at
least $d>0$ apart. [WeightPriors](../RatiSLT/WeightPriors.lean)
constructs fixed atomless priors $\pi_0,\pi_1$ in those neighborhoods.

1. Choose $k$ distinct signals $a_j$ outside the atoms of both original
   populations. For the first population use
   $(\mu+\sum t_j\delta_{a_j})/(1+\sum t_j)$, and likewise for the
   second. Draw positive weights uniformly in a small open ball.
   The [weights are identifiable](../RatiSLT/AnchorCoordinates.lean)
   from the perturbed population, so its law has no point masses.
2. On a short stage $m_i<k$, [a single translation](../RatiSLT/MatchingAnchors.lean)
   of the weights matches every observable response moment. The
   translation is independent of the starting weights and tends to
   zero. The [fraction of the ball retained](../Rati/Math/LocalTranslation.lean)
   tends to one. The [predictive laws](../RatiSLT/CommonData.lean)
   then approach one another in total variation, whatever the head count.
3. At any record length the same perturbations can be simulated by
   [randomly replacing records](../RatiSLT/AnchorChannel.lean). Thus
   predictive testing is also bounded by the original pair's testing
   performance when there is too little information across people.

For the equal mixture of these priors, [PriorGap](../RatiSLT/PriorGap.lean)
bounds the integrated squared loss of **every** rule from below by
$d^2(1-\operatorname{TV})/4$, with TV computed between the two
predictive distributions. [DiffuseRisk](../RatiSLT/DiffuseRisk.lean)
lets the gap approach the original decision difference. For the
third-moment example, put probability $1/3$ at $-1$ and $2/3$ at
$1/2$, then reflect the population. Both means are zero, both second
moments are $1/2$, and the third moments are $-1/4$ and $1/4$.
The resulting squared half-gap is $1/16$.
[The minimax result](SLT_PANEL_MINIMAX.md) proves that this constant
is sharp whenever the mean is estimable and no third action is available.

The [measurability argument](../RatiSLT/PopulationPriors.lean)
identifies the evaluation σ-algebra on signal populations with the
weak Borel σ-algebra. The construction therefore uses ordinary measures
on populations throughout.

Run `lake build RatiSLTExamples.PriorContrast` to check the example
and its dependencies.
