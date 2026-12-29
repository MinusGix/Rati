# How many questions should we prepare before learning the price?

Suppose we will predict the next person's trait by $+1$ or $-1$. We pay squared error and multiply it by $c>0$ for positive predictions. We have a fresh panel of people. Everyone sends one bit. **When do we learn $c$?**

* If we know the price before designing the survey, **one question** suffices whenever the prediction can be learned at all.
* If we must prepare for **two different prices**, we need **two questions**. They can be as close together as we like.
* The same two questions suffice for **every fixed positive price**. Each person answers just one. The researcher can make every assignment in advance.

The [exact result](../RatiSLTExamples/PriceQuestions.lean) concerns vanishing expected regret relative to an observer who knows the population. The lower bound permits a researcher who sees each reply before asking the next person and only has to succeed at each population separately. It counts the full list of questions available at this stage, including unused branches. The construction works uniformly over populations for each fixed price. It supplies no single rate uniform over the unbounded range of prices.

## Evidence and questions are separate costs

Write $M_j=\mathbb E[X^j]$ for moments of a trait in $[-1,1]$. At stage $i$, each person supplies $\ell_i$ signs of conditional mean $\tanh(d_i X)$, independent given that person's trait. The mismatch $d_i$ tends to zero through positive values. Let $S_i$ be [total link strength](SLT_BATCH_BITS.md), equal to the number of people with noiseless transmission. Order $j$ is available if eventually $\ell_i\ge j$ and
$$S_i\min(1,\ell_i d_i^2)^j\longrightarrow\infty.$$

| Price known when assigning questions | Required order | Minimum positive list size |
| --- | ---: | ---: |
| $c=1$ | 1 | 1 |
| A specified $c\ne 1$ | 2 | 1 |
| Any two or more possible prices | 2 | 2 |

The expected advantage of predicting $+1$ is
$$G_c=2(1+c)M_1+(1-c)(1+M_2).$$
At one price, one can focus the entire survey on a single linear combination, $M_1+bM_2$ with $b=(1-c)/(2(1+c))$. Two different prices give linearly independent equations. Thus their exact advantages determine $M_1$ and $M_2$. The delicate step is proving that a good **choice** requires this information even when no numerical estimate is requested.

## How much randomness does the one question need?

Take exactly two signs per person. A table gives a probability of yes for each of the four inputs. We may change this common table at every stage. Suppose each person privately draws one of $m_i$ equally likely values, independently. The possible probabilities are precisely the multiples of $1/m_i$ by [`grid_iff_seed`](../RatiSLT/TwoReportBudget.lean).

Along with the required evidence above, the sharp condition is
$$
\min\{a_c,m_i d_i\}\longrightarrow a_c,\qquad
a_c=\frac{|c-1|}{2(1+c)}.
$$

[`price_grid` and `price_grid_uniform`](../RatiSLTExamples/PriceGrid.lean) give the same criterion for pointwise and uniform success. At $c=1$ the condition is automatic. At $c=3$ or $1/3$ it requires $m_i d_i$ to approach at least $1/4$. With $d_i=1/(i+1)$ and $(i+1)^i$ people on noiseless links, $m_i=\lceil(i+1)/4\rceil$ works at $c=3$, including equality. Here $m_i$ counts seed **outcomes**. The bit transmitted and the private draw are separate resources.

The [necessity proof](../RatiSLT/TwoReportWeights.lean) reads off the relative influence of the first and second moments by comparing populations concentrated at $-1,0,1$. The linear contrast is eventually nonzero, with magnitude at least $1/(2m_i)$. The quadratic contrast has magnitude at most $1/2$. Their ratio times $\tanh(d_i)$ must tend to $b$. In fact for unequal costs **no fixed finite collection of tables** works, even with arbitrary real probabilities and free switching between stages. This includes all sixteen deterministic tables.

For sufficiency, [adjust the rounding rule](../RatiSLT/TwoReportAdjusted.lean) for $M_1+M_2$ to the mismatch $d_i/|b|$ when $b\ne0$. The random seed sometimes selects a question about the first sign, sometimes a question about agreement and otherwise gives a fixed response. Reverse both signs if $b<0$. This preserves agreement. [The calibration proof](../RatiSLT/TwoReportGrid.lean) controls both the error and the amount of signal left at the receiver.

**Keeping old answers changes the problem.** With the very same two signs, a [fixed deterministic gate](SLT_TABLE_DECISIONS.md) can work for every positive price when answers at different mismatches accumulate. Each mismatch effectively measures a different average. The fresh survey sees just the current replies.

## How a choice reveals a number

Imagine a rule for choosing between two actions that works for every population. To test whether the payoff difference exceeds a threshold, dilute the unknown population by a known background and apply the rule. A background favoring the opposite action moves the switching point. Varying the background and the proportion makes numerical distinctions visible through choices.

For a [general finite menu](SLT_ACTIONS.md#expected-utility-has-a-stronger-criterion) of continuous affine payoffs, keep the differences between **essential** actions. An action is essential if it wins somewhere against every action with a different payoff function. An optimum of this kind always exists. Two populations have the same differences precisely when, after every common dilution, the resulting pair shares an optimal action. This is [`gapProfile_mix_iff`](../Rati/Learning/PayoffProfile.lean).

There are two versions of the experimental argument.

1. **Same observation.** If a randomized operation on the observation can simulate the mixture, use the distribution of the rule's action after that operation. For a product of independent records or preassigned replies, independently replace each entry by a simulated background entry with the prescribed probability. [One decoder](../Rati/Learning/ActionReadout.lean) fits a population to a growing list of tests. At each target accuracy a finite sum of expected regrets bounds its failure probability, up to a fixed multiplier. The simulations may be dependent. Conversely, for finitely many menus, max error below $r$ on the essential gaps gives regret at most $2r$ on that event. See [ProfileDecision](../Rati/Learning/ProfileDecision.lean) and [ChoiceFactors](../Rati/Learning/ChoiceFactors.lean).
2. **Adaptive survey.** Editing one early reply might change all later questions. For a lower bound, give the researcher [extra independent observations](../Rati/Learning/ActionObservation.lean) at known mixtures. These still depend on the original population through the same list of affine readings. The [dimension bound](SLT_DIMENSION.md) applies even to this more informative experiment. The [link bound](../Rati/Learning/BinaryActionEvidence.lean) uses an incompatible pair after mixing and allows zero probabilities. A new preassigned survey attains both requirements. Its questions may differ from the originals.

## What generalizes beyond prediction?

Take any family of tasks on a common finite nonempty action set, each with continuous affine payoffs. The receiver learns the task after data collection. Form the vector of **all** essential gaps over these tasks. A countable sublist preserves equality on a second-countable parameter space by [`countable_coordinates`](../Rati/Learning/ExperimentFactors.lean). The list only needs to separate the same pairs. No uniform approximation across all tasks is asserted.

* For [fresh panels](../RatiSLT/BatchChoices.lean), available moments must determine the vector. For polynomial rewards check every positive degree at which two essential actions in one task have different coefficients. [ChoiceMoments](../RatiSLT/ChoiceMoments.lean) gives the same test for moment archives with their own available orders.
* For [nested histories](../RatiSLT/HistoryChoices.lean), the laws at eventually available lengths must determine the vector. Total strength must diverge whenever the vector varies across populations.
* In both models, whenever the number of prepared questions is at most $k$ infinitely often, $k$ continuous population averages must determine the vector. Together these conditions are necessary and sufficient, even for changing list sizes.

The affine assumption matters. For arbitrary continuous losses, pairwise compatibility can miss a failure involving [three or more tied choices](SLT_ACTIONS.md#how-many-truths-can-witness-failure).

Run `lake build RatiSLT.HistoryChoices RatiSLTExamples.PriceGrid` for the history model, the fresh-panel theorem and the price examples. The [SLT checker](../tools/CheckSLT.lean) audits the proof dependencies.
