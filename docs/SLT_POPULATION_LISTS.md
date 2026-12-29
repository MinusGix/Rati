# Why distinguishing every pair can still leave a decision unlearnable

Give each person two actions with known mismatch $d_n=1/(n+1)$.
Observe a fresh panel of $(n+1)^n$ independent people at each stage.
Every person has a signal $x\in[-1,1]$ drawn from the same unknown
population $\mu$, and each action has conditional mean $\tanh(d_n x)$.
The estimator sees only the current stage.

[TwoActions](../RatiSLTExamples/TwoActions.lean) proves all of the following
for this one design.

| What the estimator knows | What the data permit |
| --- | --- |
| Two fixed candidate populations | A test with both error probabilities tending to zero |
| Any given countable list | One estimator that returns the exact population with probability tending to one at each entry |
| A dense countable list | The same pointwise guarantee, yet even the third moment cannot be estimated uniformly |
| All populations | No estimator of the third moment consistent at every population |

[The Bayesian version](SLT_PANEL_POSTERIOR.md) recovers the exact
population under any countably supported prior. There are fixed
atomless priors with positive limiting lower bounds on third-moment risk.

What if each person reports only whether **both** actions were positive? [The same list guarantee survives](SLT_GATE.md), while the uniform obstruction moves down to the second moment.

The uniform and pointwise claims concern the *same* dense list.
An estimator may depend on the list. Its input omits the index of
the true population. Parameter spaces are mathematical objects
here, so the existence of an estimator does not assert its computability.

## The two criteria

Use the [fresh-panel notation](SLT_BATCH_MOMENTS.md) $B=md^2$,
$M_k(\mu)=\int x^k\,d\mu(x)$. Assume $d\to0$ through positive
values and eventually $m\ge2$. Write

$$
    J=\{k\ge1:N\min(1,B)^k\to\infty\},
    \qquad L=\{k\in J:m\ge k\text{ eventually}\}.
$$

A continuous decision $F$ is determined by a set of moments if it
takes the same value on any two populations agreeing at those orders.

* [PopulationLists](../RatiSLT/PopulationLists.lean) proves that
  $J$ determines $F$ exactly when every fixed pair giving different
  answers can be separated. Equivalently, each countable list admits a
  pointwise consistent estimator. Even the exact answer can then be
  recovered with probability tending to one at each list entry.
* [AvailableMoments](../RatiSLT/AvailableMoments.lean) proves that
  $L$ determines $F$ exactly when one estimator is consistent at
  every population. In that case a uniformly consistent estimator
  also exists.

For the two-action example $J$ includes every positive order while
$L=\{1,2\}$. Hence the continuous targets learnable across all
populations are exactly the functions of the mean and second moment.
The variance is one such target. The third moment separates some
populations with the same first two moments.

## A single action can reveal a higher odd moment

For unrestricted record lengths, replace $J$ in the list criterion
by the set of positive orders in $J$ that are **odd** or for which
there are eventually at least two actions per person. The
all-populations criterion still uses $L$. These statements include
oscillating designs. See [TestableOrders](../RatiSLT/TestableOrders.lean).

[OneAction](../RatiSLTExamples/OneAction.lean) keeps the same panel
sizes and mismatch as the two-action example, but each person
supplies just one sign. On each known countable list one can
recover any fixed odd moment exactly with probability tending to
one. A pair of symmetric populations can hide every positive even
order. Across all populations, the consistently learnable continuous
decisions are exactly the functions of the mean.

Here is the subtle step for arbitrary continuous targets. When
one-action stages recur, [the test criterion](SLT_PAIR_TESTS.md#one-action-or-occasionally-no-actions)
forces the target to depend only on odd moments. Separately, it
must depend only on orders in $J$. Feasible moment vectors do not
vary independently. Why should the intersection suffice?

[MomentTransfer](../RatiSLT/MomentTransfer.lean) constructs an
interpolation. If $\mu,\nu$ agree on the odd orders in $J$, the
two reflected mixtures $\alpha,\beta$ agree on $J$ and preserve
the odd-moment differences of $\mu,\nu$. Form a mixture of $n+1$
equal parts, starting with $n$ copies of $\mu$ and one of $\beta$.
Replace a copy of $\mu$ by $\nu$ while replacing $\beta$ by $\alpha$.
Every odd moment stays unchanged. Change $\alpha$ back to $\beta$.
Every moment in $J$ stays unchanged. Neither step changes the
decision. Repeat $n$ times, then let $n$ grow to remove the auxiliary
part by continuity.

## What two actions reveal

Conditional independence makes the mean product of two signs
$\tanh(dx)^2$. Thus even two actions per person reveal samples for
estimating both linked moments

$$
    T_j(d,\mu)=\int \tanh(dx)^j\,d\mu(x),\qquad j=1,2.
$$

Suppose $k$ is the **first** moment at which $\mu$ and $\nu$ differ.
Let $c_{jk}$ be the degree-$k$ coefficient of $\tanh(z)^j$. A
[Taylor argument](../RatiSLT/ShortContrast.lean) gives

$$
 T_j(d,\mu)-T_j(d,\nu)
   =c_{jk}\big(M_k(\mu)-M_k(\nu)\big)d^k + O(d^{k+1}).
$$

[TanhTaylor](../RatiSLT/TanhTaylor.lean) proves that $c_{1k}\ne0$
at every positive odd order and $c_{2k}\ne0$ at every positive even
order. The proof uses the recurrence for the derivatives of powers
of $\tanh$ obtained from $\tanh'=1-\tanh^2$. In particular the
contrast has magnitude at least $c d^k$ for one of these two tests.
Here $c>0$ can depend on the pair.

For any statistic $t$ of a record, [AffinityTest](../Rati/Learning/AffinityTest.lean)
bounds the contrast between its means under laws $p,q$ by

$$
   (\mathbb E_p t-\mathbb E_q t)^2
      \le 2H^2(p,q)(\mathbb E_p t^2+\mathbb E_q t^2),
   \qquad H^2(p,q)=\sum_a(\sqrt{p(a)}-\sqrt{q(a)})^2.
$$

For $2\le m<k$, use the two short tests. For $m\ge k$, use an order-$k$
[product of block averages](../RatiSLT/BlockContrast.lean).
[PairSeparation](../RatiSLT/PairSeparation.lean) obtains a common
lower bound $H^2\ge c'\min(1,B)^k$ for every $m\ge2$ at sufficiently
small $d$. Total overlap of the two panel laws is at most
$\exp(-NH^2/2)$, which tends to zero when $k\in J$.

For a specified pair, [the sharp test criterion](SLT_PAIR_TESTS.md)
also covers bounded numbers of people. It depends on whether the
populations share positive probability mass.

## From a pair to a list

[CountableExperiments](../Rati/Learning/CountableExperiments.lean)
works for arbitrary sequences of finite experiments. On a finite
list, choose a most likely entry. At a true entry, the probability
of giving a wrong answer is bounded by the sum of its pairwise
overlaps with entries giving other answers. Grow the finite prefix
only once a common bound holds on the entire prefix. Every fixed
entry is eventually included and its error tends to zero.

A dense list may contain harder and harder competitors as the
stage changes. Uniform control of a continuous target on that list
would extend to all populations by continuity of the record laws.
The [moving alternatives argument](SLT_BATCH_MOMENTS.md#why-a-large-panel-cannot-replace-repeated-actions)
then rules it out for the third moment. A different competitor can
give exactly the same law at each new stage.

Run `lake build RatiSLTExamples.TwoActions` or `bash tools/check_slt.sh`.
