# What a nonlinear response reveals as the discount error vanishes

A demonstrator's discount approaches the correct value, $1/2$.
Each action remains a Boltzmann draw at fixed inverse temperature
one. The vanishing part of the irrationality is the planning error.
Can an observer learn both a reward $x$ and the unknown amplitude
$y>0$ of that error?

Use the [shaped MDP](SLT_IRRATIONALITY.md) and retain every action.
The signed immediate reward gap is $4x$. At input $d\ge0$, change
the previous linear mismatch $yd$ to a saturating response.

$$
  \gamma(d)=\frac12-\frac14\frac{yd}{1+yd},
  \qquad f(d)=x\frac{yd}{1+yd}.
$$

[SaturatingDiscount](../RatiSLTExamples/SaturatingDiscount.lean) checks
the Bellman fixed point, the discount bounds and the limiting discount.
The conditional log odds of action $+1$ against $-1$ are $2 f(d)$.
The responses coincide at zero. Their first two derivatives are

$$
  f'(0)=xy,\qquad f''(0)=-2xy^2.
$$

With the linear mismatch even the whole infinite record depends only
on $xy$. With saturation, the ratio $-f''(0)/(2f'(0))$ gives $y$
whenever $xy\ne0$. Recovering $x$ then takes one more division.

For [continuous and correlated priors](SLT_CONTINUOUS_PRIORS.md),
the same threshold governs concentration of the full reward
posterior when the joint prior has a density. With known amplitude
the first derivative is already enough.

## Two thresholds on one history

For $d_n=(n+1)^{-\alpha}$, $\alpha>0$, with known inputs, the
[power schedule](../RatiSLTExamples/SaturatingPower.lean) gives
the following classification.

| Exponent | What a single learner can recover almost surely |
|---|---|
| $0<\alpha\le1/4$ | Reward, hence also its immediate gap. Amplitude too whenever the reward is nonzero |
| $1/4<\alpha\le1/2$ | The product $xy$. Distinct rewards sharing a nonzero product remain possible |
| $1/2<\alpha$ | All the stream laws in the model are mutually absolutely continuous. Even distinct products cannot be separated reliably |

The reward theorem is pointwise at **every** $x\in[-1,1]$ and
$y>0$. It needs no known lower bound on $y$. At $x=0$ a consistent
zero test protects the estimate from division by a vanishing slope.
At $y=0$ every action is fair for every reward, which explains the
positive-amplitude assumption. The results concern one growing
record. A [fresh batch](SLT_UNKNOWN_SPEED.md) has a different design.

For example take the pairs $(x,y)=(1,1/2)$ and $(1/2,1)$.
Their slopes are both $1/2$ and their second derivatives are
$-1/2$ and $-1$. The initial input is one, so their initial half
log odds are $1/3$ and $1/4$. For $\alpha>1/4$ the two laws have the
same null events yet the observations improve decisions. Under an
equal prior the limiting probability of error is **strictly between
zero and one half**. [SaturatingRisk](../RatiSLTExamples/SaturatingRisk.lean)
proves this for any two different rewards with equal nonzero product.

### The same four demonstrators as in the linear model

Allow either reward sign in the preceding two pairs. Keep the
[rewards, amplitudes and probes](SLT_INFORMATION.md) fixed. With
the linear response, the sign is all a long record can reveal
through $\alpha=1/2$. With saturation the [posterior support and
decision values](../RatiSLTExamples/CurvedReward.lean) change.

| Exponent | Candidates retaining positive limiting mass under a full-support prior | Information with a uniform prior |
|---|---|---|
| $0<\alpha\le1/4$ | Just the truth | Two bits |
| $1/4<\alpha\le1/2$ | Both of the true sign | Strictly between one and two bits |
| $1/2<\alpha$ | All four | Strictly between zero and two bits |

The formal information statements use natural logarithms. For **any**
full-support prior in the middle regime, the sum of the expected
posterior KL updates is strictly between the sign entropy and the
whole prior entropy. Above $1/4$ no deterministic finite label of the
state can simulate the records and be recovered from them with
vanishing worst-case error.

[ResidualInformation](../Rati/Learning/ResidualInformation.lean)
gives the general reason. If a refining sequence $K_n$ can asymptotically
simulate a finite experiment $A$ and the least prior mass is $c>0$,
then for **every** prefix $m$,

$$
  2c\,\delta(A,K_m)^2
  \le \lim_n I(\theta;K_n)-I(\theta;A).
$$

Equality of the two information quantities holds exactly when $A$
can also reproduce every prefix. In the example knowing the sign
cannot reproduce even the initial action probabilities.

## Which terms of an analytic response can be learned?

The rest of the result works for a general predictable input $d_i$
chosen using past actions. Let $f$ be any real response analytic
near zero. On a history with $d_i\to0$, call order $k$ visible if

$$
                  \sum_i (d_i^k)^2=\infty.
$$

* **What survives.** The [analytic order](../Rati/Learning/ObservableOrder.lean)
  of $g-f$ is the first order of disagreement. Unless the responses
  agree near zero, their difference is that power times a factor
  with a finite nonzero limit. The [Hellinger test](../RatiSLT/ResponseOrder.lean)
  therefore retains precisely the hypotheses agreeing at **all**
  visible orders. Early probes can have arbitrary finite size.
* **Which actions can be learned.** For a finite prior,
  [ResponsePosterior](../RatiSLT/ResponsePosterior.lean) identifies
  exactly the limiting posterior support on these histories.
  Full-information payoff is attainable when the
  [surviving candidates share an optimal action](SLT_OPTIMAL_ACTIONS.md)
  almost surely. Above the second threshold a surviving alternative
  can still have a very small positive weight.
* **What an observer can estimate.** One finite-record estimator
  works for every analytic response. For each truth it converges
  almost surely at **every visible order simultaneously**. For
  [power inputs](../RatiSLTExamples/PowerResponse.lean) order $k$
  is visible precisely when $\alpha k\le1/2$, including equality.
* **Why the cutoff is sharp.** For all analytic responses with
  $f(0)=0$ one can perturb $f$ by $d^k$ for any $k>0$. On histories
  where order $k$ has finite squared strength, almost sure correctness
  would have to transfer between models with different derivatives.
  [DerivativeLearning](../RatiSLT/DerivativeLearning.lean) also covers
  classes with any alternative matching the lower derivatives.
  For the smaller saturating family, compare $(x,y)$ to
  $(x/2,2y)$. [SaturatingIdentification](../RatiSLT/SaturatingIdentification.lean)
  shows that divergence of $\sum_i d_i^4$ under every nonzero reward
  on shrinking histories is necessary and sufficient for learning
  every reward. At zero reward, divergence of $\sum_i d_i^2$ suffices
  and follows from the nonzero cases by transfer on the overlap.

## How the estimator handles very different scales

Let $Z_i\in\{-1,1\}$ be the observed sign and
$m(d)=\mathbb E[Z_i\mid d_i=d]=\tanh f(d)$. Write $a_j$ for its
Taylor coefficients. For order $k$, consider each prefix $t\le n$.
With $D=2+\sum_{i<t}d_i^{2k}$, form

$$
 Y_k(t)=\frac{\sum_{i<t} d_i^k Z_i}{D},
 \qquad L_{kj}(t)=\frac{\sum_{i<t}d_i^{k+j}}{D}.
$$

Then $Y_k(t)$ is $a_k+\sum_{j<k} L_{kj}(t)a_j$ up to an error
bounded by a path-dependent constant times

$$
 r_k(t)=\frac{1+\sqrt{D(1+\log D)}+
                     \sum_{i<t} d_i^{2k}|d_i|}{D}.
$$

The [moment bounds](../Rati/Learning/ResponseRecovery.lean) combine
the Taylor remainder with a [time-uniform contrast bound](../RatiSLT/AdaptiveContrast.lean).
This matters because the estimator chooses its prefix from the data.

The loadings $L_{kj}$ can grow very large. At time $n$ use the
latest lower estimates $\hat a_j(n)$, with error scales $q_j(n)$,
to correct each old equation. Choose the prefix minimizing
$r_k(t)+\sum_{j<k}|L_{kj}(t)|q_j(n)$. Its minimum is $q_k(n)$.
For any fixed prefix the propagated error vanishes. The prefix can
first be chosen long enough to make its own scale small. This
[triangular argument](../Rati/Learning/TriangularRecovery.lean)
needs no relative rates of convergence and allows pauses in the input.

The [finite-record estimate](../RatiSLT/ResponseEstimator.lean)
uses only the observed prefix and the known input rule. A
[squared deviation test](../RatiSLT/ResponseTests.lean) against
$q_k(n)$ decides equality to any fixed coefficient value eventually.
Finally $m'=f'(1-m^2)$ gives a [triangular inversion](../RatiSLT/LogitEstimator.lean)
with positive diagonal $1-m(0)^2$. The construction is mathematical
and uses exact real arithmetic. It supplies no uniform sample bound
as the reward or amplitude approaches zero.

Run `lake build RatiSLTExamples.CurvedReward` to check the worked
example, or `bash tools/check_slt.sh` for the combined axiom audit.
