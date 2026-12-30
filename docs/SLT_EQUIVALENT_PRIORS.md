# Rare mistakes and unbounded regret

Suppose two learners see the same signs, use the same model, and
differ only in their prior weights. Both predict the uniquely best
sign with probability tending to one, even when evaluated under the
other prior. Can switching from one Bayes rule to the other cost
arbitrarily much in expectation?

**Yes, even for equivalent priors arbitrarily close in total variation.**
The price of a mistake matters as well as its frequency.

With [moving spike weights](SLT_PRIOR_KL.md), both KL divergences
can tend to zero while the relative cost diverges. In that example
the absolute cost vanishes under every evaluation weight.

[Fixing an endpoint miss tolerance](SLT_CONFIDENCE.md) gives a
complementary positive result. A single rule works for all
eligible priors with power-log cost-weighted volume.

## The comparison

Use the [retained sign model](SLT_PREDICTION_VOLUME.md). In panel
$i$, each of $N_i$ people gives $m_i$ signs with mismatch $d_i$.
Assume bounded $m_i d_i^2$ and $B_n=\sum_{i<n}N_i m_i d_i^2\to\infty$.
The losses for predicting $+1$ and $-1$ are $C_n(1-X)^2$ and
$(1+X)^2$. Regret subtracts the lower of the two population losses.
Write $R_\sigma(d,n)$ for its expectation over a population drawn
from $\sigma$, the history and any randomization in rule $d$.

Fix $0<p<1$ and $0\le z<1$. Set $C_n=B_n^{1+z/2}$. For example,
$z=0$ gives the price $B_n$. There is one **fixed reference prior**
$\rho$. For every $\varepsilon>0$ there is a second fixed prior
$\sigma$ with the following properties.

* $\rho$ and $\sigma$ are mutually absolutely continuous. The
  probability of any event changes by less than $\varepsilon$.
  The predictive laws of the complete history are within
  $\varepsilon$ in total variation at **every** sample size.
* Both assign mass $p$ to the population $H$ concentrated at
  $+1$. The entire prior law of the mean $E X$ is identical.
* Given records from $H$, the Bayes factor tends to one and
  posterior total variation tends to zero in probability. On
  those same records both Bayes decisions are $+1$ with probability
  tending to one. The decisions also agree with probability tending
  to one under **either prior predictive law**.

Let $d_\rho,d_\sigma$ be the respective Bayes rules.
[`equivalent_prior_failure`](../RatiSLTExamples/EquivalentPriors.lean)
gives the following limits, with one strictly increasing sequence
$n_j$.

| Evaluation | Probability of failing to choose the unique optimum | Expected regret |
| --- | --- | --- |
| $d_\rho$ under $\rho$ | tends to zero | tends to zero |
| $d_\sigma$ under $\sigma$ | tends to zero | tends to zero |
| $d_\rho$ under $\sigma$ | tends to zero | tends to infinity along $n_j$ |

The probability column counts ties as failures. All three
probabilities converge along the full sequence. The posterior and
Bayes factor statements condition on $H$, a set of prior mass $p$.
Unconditional action agreement follows by a separate argument.

## Where the priors differ

Use the [equal-mean construction](SLT_EQUAL_MEAN_PRIORS.md). In a
component of shape $a$, start with the atom $p$ at $H$. Otherwise
draw $u$ uniformly from $[0,1]$. Move a fraction $u^{1-a}$ of the
people from $+1$ to $1-2u^a$. The mean gap and unpriced cost are

$$
K=1-E X=2u,\qquad b=E(1-X)^2=4u^{1+a}.
$$

[The reference prior](../RatiSLTExamples/ApproachingPrices.lean)
mixes the shapes $a_j=z+(1-z)/(j+1)$ with weights $2^{-j-1}$,
starting at $j=0$. The second prior keeps a fraction $1-h$ of
this mixture and redistributes $0<h<\min(1,\varepsilon)$ among
the same components. This gives the [distance and null-set
guarantees](../RatiSLT/PriorPerturbation.lean).

For each $a_j>z$, the [cost-weighted Laplace integral](../RatiSLTExamples/ShapeLaplace.lean)

$$
C_n\int b\,\exp(-\sqrt{B_n}\,K)\,d\rho_{a_j}
$$

is $O(B_n^{(z-a_j)/2})$ and tends to zero. All these integrals
are bounded above by the one for shape $z$, which stays bounded.
[Passing the limit through the weights](../RatiSLT/GeometricLimits.lean)
therefore proves [Bayes learning for both mixtures](../RatiSLTExamples/MixtureLearning.lean).

## How a fixed reweighting hurts

At the missing limit shape $z$, the price is exactly critical.
Any rule accepting $+1$ reliably at $H$ must incur
[diverging regret](../RatiSLTExamples/PriceInstability.lean) at
that shape. Every learner under the reference prior is reliable
there. For each finite horizon, the [risk](../RatiSLT/RiskContinuity.lean)
is continuous in the prior for the weak topology, and the components
[converge weakly](../RatiSLT/PathLimits.lean) to the limit shape.

Choose a large horizon where regret at the limit already exceeds
$j/(h\,2^{-j-1})$. Choose a component close enough to keep this
strict inequality at that horizon, and assign it added weight
$h\,2^{-j-1}$. Regret is nonnegative, so this component alone
contributes at least $j$. Repeat with increasing horizons.
[One diagonal construction](../RatiSLT/MixtureExplosion.lean)
can enforce the bound for all reliable rules among the first
$j$ entries of any given countable list. The new prior is chosen
once, before data are observed.

Only the probability of mistakes is protected by absolute
continuity. At each fixed state the loss gap between the two
actions eventually stays positive. Hence vanishing mean regret
controls the [probability of a mistake](../RatiSLT/StrictError.lean)
under every absolutely continuous prior. The cutoff can depend
on the state. [A bounded test](../RatiSLT/BoundedTransfer.lean)
passes to the new prior even when the regret itself does not.
This also gives [predictive action agreement](../RatiSLT/DecisionAgreement.lean).

## What knowing a list buys

Give the learner any countable list of the reweighted priors.
[`countable_nearby`](../RatiSLTExamples/EquivalentPriors.lean)
provides a single deterministic rule learning under each one.
Conversely, for any countable list of rules, the same theorem
file constructs **one** nearby prior under which none learns.
Every listed rule learning under $\rho$ then has vanishing error
probability and diverging expected regret along the **same** $n_j$.
The reference Bayes rule is included automatically.

The positive result [holds more generally](../RatiSLT/CountableAdaptation.lean)
for individually learnable priors charging a common endpoint,
even with a different diverging price per prior. Enforce a
[slowly growing prefix of reliable tests](../RatiSLT/CountableScreen.lean).
Accept only when each test assigns probability greater than
one half to acceptance. The combined rule remains reliable at
the endpoint. Eventually its acceptance probability is bounded
by twice that of each fixed test, preserving vanishing priced cost.
