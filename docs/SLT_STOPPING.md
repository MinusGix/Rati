# When can a learner safely stop?

At age $i\ge 1$ a demonstrator acts with log odds $2x i^{-b}$.
Actions are independent, $|x|\le1$ and $b\ge0$. Imagine deciding
whether collecting more actions has an unlimited information budget.
For $x\ne0$ the sum $\sum_i x^2 i^{-2b}$ is finite exactly when $b>1/2$.

An answer that can be revised [eventually settles correctly](../RatiSLTExamples/StoppingSpeed.lean)
at every nonzero signal using two integer counts per horizon.
What if the decision is irreversible?

## The effect of a known signal floor

Suppose $0<|x|\le1$ and $|x|\ge c$. Require the probability of
**ever** giving a wrong answer to be at most $\delta$ at every
allowed pair. A blank answer is permitted. The first nonblank answer
is taken at a stopping time. For arbitrarily small positive $\delta$,
where is almost sure termination possible?

| True speed | Only $x\ne0$ known | A known $c>0$ |
| --- | --- | --- |
| $b<1/2$ | Yes | Yes |
| $b=1/2$ | No | No |
| $b>1/2$ | No | Yes |

[The whole table](../RatiSLTExamples/StoppingSpeed.lean) holds
pointwise, including at $x=1$. One rule per error budget suffices
simultaneously at all the yes entries in its column.

At $b=1/2$, the probability of ever answering is at most $2\delta$.
A faster model with the same signal can approximate the law of any
fixed prefix. At $b>1/2$ without a floor, it is at most

$$
\delta+\sqrt\delta\,\exp\left(\frac{x^2}{2}\sum_{i\ge1}i^{-2b}\right).
$$

Here the obstruction acts through a different model. Infinitesimal
slow signals approximate fair actions on each prefix. Fair actions
and the true fast stream have the same null sets. The [comparison
bound](../RatiSLTExamples/StoppingBound.lean) transfers the error
guarantee from fair actions back to the truth. A positive floor
removes this way of approaching the fair model.

## General criterion

A hidden state $\theta$ determines the pair $p(\theta)=(x,b)$ and
a desired label $f(\theta)$ of arbitrary type. The model can be any
subset of the parameter space, with many states giving the same pair.
Use coordinates $w=(x,e^{-b})$ in $[-1,1]\times[0,1]$.
The added edge $e^{-b}=0$ means only the first action is informative.

* For $x\ne0$ and $b\le1/2$, put $V(w)=\{w\}$.
* For every other pair, let $V(w)$ contain all zero signals and
  all speeds above $1/2$, including the added edge.

These are precisely the classes with identical almost sure events.
The [stopping criterion](../RatiSLTExamples/CompactStopping.lean)
at $\theta$ is that **no point of $V(w)$ belongs to the closure of
pairs giving a different answer**. The closure is taken in the full
rectangle and $V(w)$ includes points outside the model. When this
holds everywhere, a single safe rule per budget stops almost surely
at every truth. If it fails at one state, even requiring termination
only at that state cannot be done for arbitrarily small error.

There is a [list version](../Rati/Learning/StreamStopping.lean).
Maintain confidence regions with probability at most $\delta$ of
ever dropping the correct answer. Almost sure resolution to a
nonempty list of length at most $m$ for arbitrarily small budgets
is possible exactly when some open set containing all of $V(w)$
meets the model in at most $m$ distinct labels. A single construction
works for all eligible states and list sizes. It eventually maintains
such a short list even on almost every trajectory where an early
confidence statement was wrong.

## How the proof works

The [general theorem](../Rati/Learning/StreamProfile.lean) uses a
compact parameter space, continuous predictions at each horizon,
and a statistic uniformly accurate in probability. Predicted values
for pairs in distinct classes must eventually stay a positive distance
apart. Here [two rounded counts](../RatiSLTExamples/CompactCounts.lean)
suffice at each scheduled checkpoint. [Separation](../RatiSLTExamples/CompactClasses.lean)
uses the coordinates $(x,xb)$ for active pairs, and $(0,0)$ for the
finite-information class.

Schedule checks with shrinking tolerances and a summable error
budget. Keep the labels of all states fitting the checks so far.
If no state fits, [drop the fewest initial checks](../Rati/Learning/StreamRegions.lean)
needed to restore a nonempty set. Almost surely only finitely many
checks ever fail at the truth. Compactness then forces the surviving
states inside every open neighborhood of its class. The procedure
can use old checkpoint results. The theorem gives mathematical
existence and makes no bounded-memory or computability guarantee.

For the converse, continuity of prefix probabilities protects labels
near each point of the class up to [every finite deadline](../Rati/Learning/StreamDeadlines.lean).
The laws at different points can assign quite different probabilities
to the same event. To combine their requirements, use a sequence of
summable error budgets. Each required label is almost surely protected
for all sufficiently small budgets in that sequence, and this event
[transfers across equivalent laws](../Rati/Learning/StreamCompatibility.lean).
Any $m+1$ required labels would preclude almost sure resolution to
$m$. A local finite-list argument handles labels that vary along
a convergent sequence.

Almost sure termination leaves the time to a decision open.
[Waiting for a safe sign decision](SLT_WAITING.md) gives an exact
moment cutoff and an example where the mean wait must be infinite.

See also [revisable decisions](SLT_HISTORY_DECISIONS.md) and
[safe stopping in the i.i.d. model](LEARNING_STOPPING.md).
