# Can we learn the exact order of a tag from samples?

Fix a known finite shared source $\sigma$. A proposed independent bit tag has unknown bias $q$ in an open interval inside $(0,1)$. We see independent draws of **the tag**. The question is how many inspections of the source word and the decoded tags can be free at literally zero excess.

For example, take the source of bias $2^{-1/3}$ and promise that the answer is one of **zero, one or infinity**. This is possible even if we already know $0.499999<q<0.500001$.

* At every fixed sample size, the largest success probability guaranteed across all such biases is **one third**.
* Given any one fixed bias in the promise, the same learner can get arbitrarily close to **one half** from below. No learner can get at least one half eventually at every bias.
* Remove zero from the promise and the best fixed-sample guarantee rises to **one half**. Pointwise success can now tend to **one**. The error of any consistent learner decays slower than every exponential at every allowed bias.

The [public example](../examples/Condensation.lean) checks the three-way separation. The [general classification results](LEARNING_CLASSIFICATION.md) explain why all three statements can hold at once.

## The number being learned

[`tagOrder σ q`](../Rati/Condensation/TagOrder.lean) takes values in $\mathbb N\cup\{\infty\}$.

* **Zero** means no finite deterministic word of source letters can give a bit of this bias even for a single inspection.
* **A positive integer $k$** is the exact cutoff. On every sufficiently long word the free inspection sizes are precisely those at most $k$.
* **Infinity** means free inspection on a fixed positive fraction of the word.

To avoid an off-by-one error, let $S_r$ consist of biases obtainable by a deterministic event independent of every choice of up to $r$ input letters on some finite word. Then

$$
q\in S_r \quad\Longleftrightarrow\quad r < \operatorname{tagOrder}_\sigma(q).
$$

One inspection position carries the tag, leaving at most $r$ other source positions to hide it from. The equivalence at infinity uses the [positive fraction theorem](CONDENSATION_FRACTION.md). The Lean proofs use [the actual finite-word definition](../Rati/Condensation/ExactCutoff.lean), including impossibility of a longer free inspection at *any* positive word length above a finite cutoff.

## Two facts behind the separation

**Countability.** At each length there are only finitely many Boolean functions of a source word. All nonzero orders together therefore occur on a [countable set](../Rati/Condensation/BitClasses.lean) of biases. In particular, every open interval contains biases of order zero.

**Density.** For every source, each $S_r$ is either empty or dense in $(0,1)$. The same holds for the biases of infinite order. Repetition and complementation are enough. On a [mixed source](CONDENSATION_FRACTION.md#the-test-on-a-common-source), each [individual positive cutoff](CONDENSATION_JETS.md#why-the-exact-cutoff-is-dense) is also either empty or dense. The proof of this finer statement uses arithmetic. Together they give [`tagOrder_dense`](../Rati/Condensation/TagOrder.lean).

In particular, for $p^d=1/2$ with $d$ a positive integer other than a power of two, [`radical_menu`](../Rati/Condensation/OrderMenu.lean) supplies **every order**. Every open bias window still has every order.

## The complete answer for a promised menu

Fix a mixed source and any collection $L$ of attainable orders. Promise that the order belongs to $L$ and that the bias lies in an open window meeting $(0,1)$. Assume $L$ is nonempty. The learner can depend on the source, window and menu. It cannot depend on which allowed bias generated the data.

| Allowed orders | Optimal uniform success at any fixed sample size | What a single sequence of rules can do at each bias |
|---|---|---|
| One order | $1$ | Always correct |
| At least two, excluding zero | $1/|L|$ | Success tending to one, with no positive exponential error rate anywhere |
| Zero and one other order | $1/2$ | Half is attainable. Eventually beating it at every bias is impossible |
| Zero and at least two other orders | $1/|L|$ | Can approach half. Eventually reaching half at every bias is impossible |

For an infinite menu read $1/|L|$ as zero. Uniform success means one common lower bound over **all** admissible biases. Pointwise claims allow a different starting time for each bias. The impossibilities include randomized procedures with abstention counted against success.

[`menu_uniform`, `menu_uniform_infinite`, `menu_beats_iff` and `menu_half_iff`](../Rati/Condensation/MenuBoundary.lean) give the exact thresholds. [`menu_learnable`](../Rati/Condensation/OrderMenu.lean) and [`menu_slow`](../Rati/Condensation/MenuCoverage.lean) establish the second row. [`order_rate`](../Rati/Condensation/OrderBoundary.lean) gives the lower bound, for any chosen $g(n)\to\infty$ with $g(n)=o(n)$,

$$
\Pr_q(\text{correct at }n)\ \ge\ \tfrac12-2\exp(-g(n))
$$

eventually at every $q$. The proof works for any function of the order and does not need mixing. A list can reserve one slot for the answer at zero and one for the countable exceptional set. When zero is excluded the entire promise is countable, so [any property of the bias](../Rati/Condensation/BiasLearning.lean) is pointwise learnable. These are existence proofs using classical choice. They do not require or supply an effective way of enumerating valid tags.

### Why approaching half differs from reaching half

When zero is allowed, only countably many biases are removed from the open window. The remaining space is a Baire space. Suppose every bias eventually gets success at least one half. For each answer and each possible starting time, the laws where it gets that probability forever after form a relatively closed set. The sets cover the promise. One answer must therefore get at least half on a whole relative open region, from a **fixed** time onward.

There is a bias in that region with a second correct answer. At all sufficiently large sample sizes the two answers together use the entire probability budget there. But every finite Boolean word has positive probability at every interior bias. A third answer given with positive probability anywhere would then have positive probability there too. This contradicts success at a bias with the third answer. See [`Statistic.half_iff`](../Rati/Learning/HalfBoundary.lean).

### If wrong answers alone are penalized

Set a uniform budget $\delta\in[0,1]$ on giving a wrong definite answer. On a menu of size $m>1$ the maximum probability of **any** definite answer, at each allowed bias, is

$$
\min\!\left(1,\frac{m}{m-1}\delta\right).
$$

For infinitely many orders it is $\delta$. With three orders and $\delta=1/32$ the maximum is $3/64$ regardless of sample size. A uniform guess made sufficiently infrequently is optimal. The [coverage results](../Rati/Condensation/MenuCoverage.lean) also bound the supremum over deadlines for procedures whose cumulative answers respect the budget by every deadline. See the [precise rule model](LEARNING_CLASSIFICATION.md#what-if-a-rule-can-abstain).

## What can be certified on one stream?

[`menu_two`](../Rati/Condensation/MenuStopping.lean) says that one deterministic list of at most two answers eventually contains the true order forever, almost surely for each admissible bias. The guesses may change. This works for every source. On the mixed-source menu above, [`menu_stabilizes_iff`](../Rati/Condensation/MenuStopping.lean) says a single guess can stabilize correctly precisely when zero is excluded or is the only possible answer.

Require instead that the probability of **ever excluding the true order** is at most $\delta$ at every allowed bias. With $k$ allowed orders, [`menu_short_limit`](../Rati/Condensation/MenuStopping.lean) bounds the probability of reaching a nonempty list of at most $j<k$ orders by $k\delta/(k-j)$. For $\{0,1,\infty\}$ and $\delta=1/32$ the probability of reaching two guesses is at most $3/32$. The probability of reaching a singleton is at most $3/64$.

With infinitely many orders, [`menu_finite_limit`](../Rati/Condensation/MenuStopping.lean) bounds the probability of reaching **any nonempty finite set** by $\delta$. This remains true if zero is excluded. A learner can stabilize almost surely on one order, yet no uniformly reliable procedure can usually certify even a finite list. The [general stopping theorem](LEARNING_STOPPING.md) explains why density has this effect.

## Which yes or no questions can be answered?

Without a promise beyond a nonempty open interval of biases, even eventual success strictly above half at each bias is impossible for each of these properties unless the affirmative class is empty.

* The bit can be isolated from any prescribed $r$ letters.
* The bit can be repeated on a positive fraction of the word.
* The exact order is a given positive $k$, assuming mixing for this statement.

[`test_order_iff`, `test_repeatable_iff` and `test_cutoff_iff`](../Rati/Condensation/BitLearnability.lean) prove these statements. For a mixed source, [any nonconstant function of the order](../Rati/Condensation/OrderBoundary.lean) has the same obstruction. A pointwise learnable answer on an open interval would have to be constant on a smaller open interval by [Baire category](../Rati/Learning/BaireLabels.lean).

This is different from the [noisy parity transition](PARITY_SAMPLING.md#deciding-at-every-fixed-population). There the two answers meet at a single threshold in noise. Here they can meet everywhere. And the [integer polynomial tests](CONDENSATION_JETS.md) take **exact** biases as input. No finite precision estimate confers that information.
