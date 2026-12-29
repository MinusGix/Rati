# How many tasks certify a representation?

A reference instrument $B$ observes a finite hidden state. A replacement $K$ has a different display, possibly with many more labels. Can we test a handful of actions and then trust the display for uses we have not imagined?

Use the **optimal expected payoff** for each task. Actions are finite and rewards lie in $[0,1]$. A task includes a prior. We can use one fixed prior $\pi$ that gives every state positive mass. Passing means the two experiments can simulate each other, so they have exactly the same [decision options](LEARNING_COMPARISON.md) under **all** priors.

| What is known about $K$? | What suffices? | What is necessary? |
|---|---|---|
| It is a randomized readout of $B$. | One task, with one action per distinct realized posterior of $B$. | That many actions in any single certifying task. |
| It is arbitrary. The columns of $B$ are linearly independent. | Two tasks. One has at most one more action than the number of states. The other is the posterior task above. | Two tasks if $B$ is informative and imperfect. |
| It is arbitrary, with no rank condition on $B$. | A [finite list](LEARNING_COMPARISON.md) checks simulation from $B$. The posterior task checks the reverse once that is known. | One task can work alone only for the uninformative and fully revealing extremes. |

The first row concerns a *known direction* of simulation. A shorter file or a smaller alphabet provides no such assurance. The [parity audit](CONDENSATION_TRANSFER.md) makes the second row concrete with two and five actions on four states.

The same count of distinct posteriors gives the minimum size of a record preserving all expected decision values for [a sequence approaching a finite experiment](CONDENSATION_RECORDS.md#how-to-compute-the-three-sizes). Fewer labels may preserve every reliably solvable choice.

For a [categorical sample of length $n$](CONDENSATION_UNIVERSAL.md#one-forecast-can-certify-the-whole-archive), just two carefully chosen laws on $d$ letters give $\binom{n+d-1}{n}$ distinct posteriors. The one forecast test for those two laws certifies exact statistical reuse under **all** laws on the alphabet. Saving the optimal action proves why the test needs as many answers as the archive needs labels.

## Why one task can be enough

For each signal $y$ of positive probability under $\pi$, compute the posterior $p_y$ on the states. Make a list of these distributions, keeping only distinct entries. The test asks for one distribution $q$ from the list. If the state is $\theta$, pay

$$
u(\theta,q)=q(\theta)+\frac{1-\sum_j q(j)^2}{2}.
$$

This is a bounded quadratic score. At posterior $p$, reporting $q$ instead of $p$ loses $\tfrac12\sum_j(p(j)-q(j))^2$ in expectation. The correct action is unique. [PosteriorTest](../Rati/Learning/PosteriorTest.lean) proves the score bounds, the loss identity and the separation property.

A more familiar task can work just as well. Here is the exact test for a proposed payoff table.

> **No two distinct realized posteriors may share any optimal action.**

The qualification about ties matters. If two signals share an optimal action, a deterministic decoder can choose it on both, preserving the full value while merging those signals. Reporting the original posterior is then impossible on both, so some other decision suffers. Conversely, with disjoint optimal actions, each successful action tells us which posterior it came from. The user can substitute an optimal action for any new task.

This proves both directions of [`certifies_iff`](../Rati/Learning/DecisionCertificate.lean) and the minimum action count in `minimum_actions`. The result counts posteriors of positive-probability signals. Splitting a signal into several synonyms changes no count.

## What about approximate success?

Write $V_u(K)$ for optimal value under $\pi$. At every realized posterior, list the strictly positive regrets of the actions in the test. Let $d>0$ be a lower bound on those numbers. If all the regrets vanish, any positive $d$ works. For the quadratic test one may take half the least squared Euclidean separation between two distinct listed distributions when there are at least two.

For a randomized readout and a separating task $u$, any other bounded task $v$ at the same prior satisfies

$$
d\big[V_v(B)-V_v(K)\big]\le V_u(B)-V_u(K).
$$

There is a [decoder-level statement](../Rati/Learning/DecisionTransfer.lean). For a specified $v$, choose an action for each test answer using the posterior it identifies. A test answer that is never optimal may map anywhere. When the test action is optimal this prescription is optimal too. Otherwise the new loss is at most one and the test regret is at least $d$. Average over the original signals, the randomized readout and the decoder. This also works if the given test decoder falls short of optimality.

For arbitrary $K$, let $\varepsilon=\delta(B,K)$ be the worst-state error in simulating $K$ from $B$ and let $c=\min_\theta\pi(\theta)$. Then

$$
dc\,\delta(K,B)
\le V_u(B)-V_u(K)+(1+dc)\varepsilon.
$$

The [proof](../Rati/Learning/DecisionStability.lean) compares $K$ to the closest actual readout of $B$. Both simulation errors between the two are at most $\varepsilon$. Changing to an arbitrary decision prior costs at most the additional factor $1/c$. A small $d$ or a rare state can make this bound loose.

If $\varepsilon\to0$, matching this one score is equivalent to convergence in both simulation directions. It is also equivalent to matching [mutual information](SLT_INFORMATION.md) under any one full-support prior. The observation alphabets may grow. The reference and its test stay fixed.

For a **moving reference**, the [quadratic loss between the two posterior forecasts](LEARNING_FORECAST_MEMORY.md) gives a bound independent of the separation $d$ for actual readouts. If the goal is to save only a fixed number of labels, [the sharp two-state bound](LEARNING_TWO_STATE_RECORDS.md) works for every instrument and every prior.

## How to check the missing direction

Suppose the columns of the matrix $B(y\mid\theta)$ are linearly independent. This is statistical completeness. Reconstruct candidate transition probabilities using a signed left inverse. A purported simulation can fail because a recovered probability is negative, or because the recovered table fails to reproduce some state. [ResidualTests](../Rati/Learning/ResidualTests.lean) reduces these checks to one binary bet per hidden state.

Every bet has a common option to decline for zero. Combine them into **one** task offering a choice of one bet or declining all. At any reference signal each bet has conditional expected value at most zero, so adapting which bet to take does not improve on passing. Under a rival, this menu can attain at least the value of any individual bet. Shifting each row and using one positive scale gives a bounded payoff $w$ at the prescribed prior. The [combined test](../Rati/Learning/CombinedBets.lean) satisfies

$$
\delta(B,K)\le C\big[V_w(K)-V_w(B)\big]
$$

with $C>0$ independent of $K$. This is the other direction needed above. [TwoDecisionTests](../Rati/Learning/TwoDecisionTests.lean) gives finite tolerances, exact equivalence and convergence with changing observation alphabets. The action count for this extra test is an upper bound.

## Why one task alone fails in the middle

Assume at least two states. Fix **any** task and prior. Imagine turning a dial from no information to revealing the whole state.

* One device sometimes replaces the state with a uniform draw, without flagging the replacement.
* Another sometimes reports nothing, and otherwise tells you the true state.

Both optimal payoffs vary continuously from the uninformed value to the perfect value. Each device can therefore match the reference's score. Whenever replacement still happens, every output of the first device has positive probability under every state. It cannot simulate even a small chance of revealing one particular state with certainty. If one task identified the reference, both matching devices would have to reproduce each other. That forces one of the extremes.

[`Identifies.endpoints` and `single_iff`](../Rati/Learning/SingleDecisionTest.lean) prove the obstruction and the converse for a full-support prior. The two tasks above are thus minimal in number for any complete reference strictly between the extremes. This result concerns fixed tasks and optimal expected values. [Two one-sided tests on fresh data](CONDENSATION_VALIDATION.md) give simultaneous confidence bounds without a factor for the observation alphabet. Repeated labels can matter greatly for the power of the test.
