# When is it possible to learn an optimal action?

Choosing the right action can require much less information than
estimating its value. For example, suppose we want to predict a new
person's reward by either $-1$ or $+1$. With squared error, the sign
of the population mean determines an optimal prediction. Neither
prediction's expected loss need be identifiable. [An arbitrarily small
cost asymmetry](SLT_PREDICTION.md) can change the required number of
observations per person and the critical rate of discount mismatch.

For a fixed menu of expected payoffs, [finite sample bounds](SLT_MENU_RATES.md)
relate worst prior regret to the precision of payoff differences.

[Keeping a single bit per person](SLT_TABLE_DECISIONS.md) preserves
these action criteria on noiseless links. Noisy links give their own
exact grouping, even with feedback and ties.

## Which populations need a common action?

Use the [retained panel experiment](SLT_RETAINED_PANELS.md). Each
person has a fresh signal $x\in[-1,1]$ drawn from an unknown law $\mu$.
In period $i$ each of $N_i$ people supplies $m_i$ signs, conditionally
independent with mean $\tanh(d_i x)$. Mismatches $d_i$ are known, tend
to zero and are eventually positive. Panels are independent given $\mu$.

Group populations by their **pooled moments** $M_k=\int x^k\,d\mu$.
Include degree $k>0$ if

$$
\sum_{i:m_i\ge w_k}N_i\min(1,m_i d_i^2)^k=\infty,
\qquad w_k=1\text{ for odd }k,\quad w_k=2\text{ for even }k.
$$

Two populations are in the same group when they agree on every
included moment. Their data laws may differ, even at the first panel.
The available observations cannot distinguish the two with vanishing
error. This distinction matters for the size of the residual risk.

For a finite nonempty menu, write $L(\mu,a)\ge0$ for the loss of an
action. In particular, for payoff $u$ the regret is
$L(\mu,a)=\max_b u(\mu,b)-u(\mu,a)$. Allow ties. For continuous
losses, [the following are equivalent](../RatiSLT/PooledActions.lean).

* Every group has **one** action with zero loss everywhere in that group.
* A sequence of rules has expected loss tending to zero at every truth.
* A sequence has expected loss tending to zero uniformly over truths.
* Optimal Bayes risk tends to zero for every fixed prior.
* The same holds for every [atomless prior](../RatiSLT/DiffuseActions.lean).

These are existence statements. A rule has access to the schedule
and the observed history. The Bayes rule also uses its specified prior.
Expectations over observations are conditional on the true population.
Bayes risk averages these expectations over the prior.

For a **single prior** $\pi$ and bounded measurable losses, the test is
the same after removing one measurable $\pi$-null set of populations.
Require a common action on each remaining group. Failure gives a
strictly positive lower bound at every horizon. For continuous payoffs
this is exactly the criterion for a posterior reward maximizer to
attain the informed value in the limit, under any tie-breaking rule.
See [posterior regret](../RatiSLT/PosteriorRegret.lean),
[learning actions](../RatiSLT/ActionLearning.lean) and
[`posterior_value_iff`](../RatiSLT/PooledUtility.lean).

## How many truths can witness failure?

With $b$ actions it suffices to test equal-weight lists of length $b$,
allowing repeated truths. If a group lacks a common action, pick one
counterexample in it against each action. [This list](../RatiSLT/ActionWitness.lean)
makes the optimal Bayes risk stay positive.

The number $b$ is sharp, even with continuous losses. Let $b\ge2$,
number the actions from zero and set

$$
L(\mu,a)=\max\{0,1-2|b M_2(\mu)-a|\}.
$$

A population rules out at most one action. Any prior concentrated on
fewer than $b$ populations has zero risk without seeing data. For each
$a$ put total mass $a/b$ equally at $\pm1$ and the rest at zero.
Population $a$ gives loss one to action $a$ and zero to every other
action. With one sign per person, every population in the list gives
the same data law. The uniform prior therefore gives **every rule**
risk $1/b$ at every horizon. For $b=3$, all pairs have a perfect
choice but the triple does not. See [`Exclusion.all_rules`](../RatiSLTExamples/ActionWitness.lean).

## Expected utility has a stronger criterion

Suppose each payoff is continuous and affine under population mixing,
as for $u(\mu,a)=\int v_a(x)\,d\mu(x)$. Call an action **essential**
if at some population it wins outright up to duplicates with identical
payoff functions. Even when the menu contains redundant options, some
essential action is optimal at every population.

In this setting two-point priors **suffice**. The universal criterion
above is equivalent to each of the following.

1. Every pair in a group has some common optimal action.
2. Every payoff difference between essential actions is constant on
   each group.
3. Every such payoff difference is uniformly estimable.

For the key implication, take two populations $\mu,\nu$ in a group.
Give each a small weight $t>0$ in the same background $\rho$.
The resulting pair still has the same pooled moments. At a common
optimum $a$ the difference of the two best values is
$t(u(\mu,a)-u(\nu,a))$. As the background moves along a segment
this difference is continuous and ranges over a finite set. It is
constant. Choosing endpoints at which different essential actions win
shows that both actions have the same payoff change. The argument
works on [general mixture spaces](../Rati/Learning/AffineActions.lean).
The [essential action lemma](../Rati/Learning/EssentialActions.lean)
uses a smallest attainable set of tied optimizers inside the current
one.

For polynomial $v_a$, check every positive degree at which **two
essential actions have different coefficients**. Success is equivalent
to pooling all these degrees. If one is missing, take the largest
missing degree with nonzero coefficient in a difference. There are two
populations agreeing below this degree and on every pooled moment,
yet differing at that degree. All other terms cancel. See
[`pooled_polynomial_regret`](../RatiSLT/PooledPolynomial.lean).

There is a way to [recover these differences from a decision rule](SLT_PRICE_QUESTIONS.md#how-a-choice-reveals-a-number) on the very same observation whenever one can simulate admixture. It also gives exact survey budgets when the researcher only learns which menu matters after collecting the data.

## Why the general test works

* [Uniform absolute continuity](../Rati/Learning/PrefixComparison.lean)
  transfers vanishing event probabilities between members of a group.
  Each coordinate has positive probabilities and the sum of negative
  log affinities is finite. Allow a bounded likelihood ratio on a finite
  initial record and make the remaining Hellinger error arbitrarily small.
  Any action that is wrong at one member must become rare at all members.
  A finite menu cannot have all its actions become rare.
* [Compactness](../Rati/Learning/FeatureActions.lean) gives a finite
  set of moments and a precision sufficient to find a near-optimal
  action. Otherwise one could find a bad population for every action
  with all their measured features arbitrarily close. A limit would
  contradict the common optimum. This direction even allows an infinite
  menu with a uniform loss bound. For a fixed prior use compact pieces
  of the [graph of all losses](../Rati/Learning/AlmostActions.lean).
* For continuous losses the largest optimal Bayes risk over priors
  decreases as the history grows. [One fixed prior](../RatiSLT/PooledWorst.lean)
  attains its limiting value. At each horizon the set of priors giving
  risk at least the limiting value is nonempty and closed. These sets
  are nested inside a compact space. See the [general proof](../RatiSLT/WorstPrior.lean).
* With one price growing without bound, [a local criterion](SLT_ENDPOINT_TEST.md)
  replaces the fixed-loss argument. It separates learning under every
  fixed prior from learning uniformly over priors.
  [Prediction at a cube-root price](SLT_FIXED_PRICE_PRIORS.md)
  gives a case where the distinction is maximal.
