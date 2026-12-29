# Which decisions survive compression?

Two readers recover their own reports exactly using a shared message and two private records. A third person sees **only the shared message**. How well can that person act on a pair of reports chosen at a uniformly random position of a long word?

For noisy parity at optimal cost there is a short answer. Any attainable performance on a finite list of additive tests can be matched by **seeing one fair bit and randomizing an action from it**. For bounded rewards the comparison is uniform over all finite decision problems. One sequence of codes reaches the optimum simultaneously for all of them in the limit. Another sequence at the same limiting cost makes every individual bit unpredictable.

For a single pair with freely chosen independent private masks, the [finite decision region](CONDENSATION_FORECASTS.md#a-finite-optimization-for-two-readers) gives support bounds and exact attainable expectations. The rest of this guide studies long words.

A [two-task audit](CONDENSATION_TRANSFER.md) checks whether a proposed record retains all the decision value of this bit without adding any other information. One ordinary prediction suffices when the record is already known to be a randomized readout.

## The experiment to compare against

Let $X,Y$ be fair bits disagreeing with probability $0<p<1/2$. Give the third person a fair bit $B$ with this conditional distribution for the original pair.

| $B$ | $00$ | $01$ | $10$ | $11$ |
| --- | ---: | ---: | ---: | ---: |
| 0 | $1-3p/2$ | $p/2$ | $p/2$ | $p/2$ |
| 1 | $p/2$ | $p/2$ | $p/2$ | $1-3p/2$ |

This is the [symmetric triple](CONDENSATION_BLOCKS.md#the-binary-formula). For a loss $\ell(x,y,a)$ and a finite set of actions, minimize expected loss separately in each row, then average the two minima. That gives the best attainable limiting loss at the optimal compression budget. No search over codebooks is needed.

* To guess either bit, return $B$. This has error $p$.
* To guess whether the bits disagree, always predict agreement. Both rows put the same mass $p$ on disagreement. Even the best shared message at the limiting cost cannot improve on this baseline.
* To choose between costly interventions, put the cost of each action on each of the four cells and compare the two row averages for each action.

[`Bayes.minimum`](../Rati/Condensation/ParityUniversal.lean) proves the rule. [`noise_error`](../Rati/Condensation/ParityDecisionSignals.lean) checks the disagreement example.

**One encoder for every task.** At each length $n$, choose the [informative cover](../Rati/Condensation/ParityUniversal.lean) of the triple before the task is specified. It outputs a bit word. For any loss and any bit-to-action rule, applying that rule at each position has *exactly* the expected loss of the table, averaged over positions. The excess above the limiting cost is $O(\log n)$ for the entire word. This identity alone leaves open how much a decoder could gain by inspecting the other output bits.

**What about every other encoder?** For any finite family of tests, [`playable_via_bit`](../Rati/Condensation/ParityDecisionRegion.lean) identifies the full set of limiting loss vectors at the optimal cost. Choose any joint law of a fair bit $B$ and a finite action $A$, and draw the pair from the corresponding row independently of $A$ given $B$. Compute the losses on $(X,Y,A)$. Every resulting vector is attainable and this accounts for all of them. Taking indicators of the cells $(x,y,a)$ tests the whole joint distribution at a sampled position.

## One simulator for every decision

Fix a uniformly sampled position $I$. The hidden state is $(X_I,Y_I)$. Write $M$ for the **whole** shared message and let $K$ generate the reference bit. On agreement $K$ flips the common value with probability $p/[2(1-p)]$. On disagreement it tosses a fair coin.

For every $\varepsilon>0$ there is a positive cost tolerance $\delta$ such that any code within $\delta$ nats per pair of the limit satisfies the following comparisons. An arrow means a single randomized simulator with total variation error at most $\varepsilon$ **in each of the four states**.
$$
B\ \longleftrightarrow\ (M,I,X_{<I},Y_{<I})
\ \longrightarrow\ (M,I).
$$
The last arrow simply discards the past. The two-way comparison uses the past from both reports. The first simulator can generate the earlier pairs jointly with the whole message and index. The tolerance works for every length, every finite alphabet and every independent private refinement covered by [`history`](../Rati/Condensation/ParityHistory.lean). More generally the reports may be refined without increasing their mutual information.

By [finite comparison](LEARNING_COMPARISON.md#simulation-is-the-worst-decision-loss), this gives the same $\varepsilon$ bound on possible gains over $B$ for **all** finite tasks with rewards in $[0,1]$. The task, number of actions and prior may change with length. Changing the prior here reweights the four rows of the conditional experiment. The source used for pricing the code stays fixed.

For the informative code the reverse arrow from $(M,I)$ to $B$ is exact even at finite length. Return $M_I$. [`cover_experiment` and `universal_experiment`](../Rati/Condensation/ParityHistory.lean) prove this and the vanishing error in the other direction. The [general stability argument](../Rati/Condensation/BlockComparison.lean) applies whenever all optimal one-position auxiliaries are equivalent. To control a comparison against any fixed reference, choose a bounded task witnessing the worst loss and [preserve its optimized score](../Rati/Condensation/AuxiliaryValue.lean). On $N$ source atoms, [at most $N+3$ labels](../Rati/Condensation/ComparisonStability.lean) suffice for the worst comparison in either direction. Compactness then gives the uniform slack.

**Which public observations can occur?** Precisely all randomized postprocessings of $B$, up to vanishing two-way simulation error. The [public experiment theorem](CONDENSATION_EXPERIMENTS.md) gives a construction for each one. For a target outside that set, the least limiting two-way error is the directed deficiency from $B$ to the target. [`quantitative_cover`](../Rati/Condensation/ParityCoverRate.lean) gives an explicit finite error bound for the informative code.

This compares conditional experiments at a sampled position. It gives no simulation of the joint law of the entire hidden word and its message, or a separate guarantee at each fixed position.

## How many actions reveal the difference?

Two attainable observations may predict either bit equally well. At $p=1/5$, flipping the public bit with probability $1/6$ and erasing it with probability $1/3$ both give $70\%$ accuracy. Still, a decision with two possible actions can gain $1/18$ by switching to the erasure. Allowing a third action raises the largest gain to $1/15$.

The [sharp action bounds](CONDENSATION_ACTIONS.md) apply to every pair of attainable observations, with the actual source prior. Three actions always suffice. Two suffice for every pair exactly when $p\ge1/3$. The guide gives the largest gain a binary test can miss, a finite formula for a specified pair, and a [calculator](../examples/parity_actions.py).

## Why the two prediction errors agree

At any fixed length, let $e_X,e_Y$ be the two Bayes errors per position. Each decoder may use the whole shared message. They can choose different rules. At the optimal limiting cost, the exact set of simultaneous limits is

$$
\{(t,t)\mid p\le t\le 1/2\}.
$$

Both rows of the table are symmetric in $X,Y$. A fixed guess therefore has the same risk for either target. By [compactness](../Rati/Condensation/DecisionStability.lean), every rule at sufficiently close to the optimal rate has nearly equal errors on the two targets. Use a near-best rule for $X$ on $Y$, then interchange them. The Bayes errors must approach one another. This removes the [one-pair priority advantage](CONDENSATION_FRONTIERS.md#an-operational-separation).

The [hidden flip construction](CONDENSATION_BLOCKS.md#what-can-be-predicted-from-the-message-alone) reaches every point of the segment. [`limit_errors_iff`](../Rati/Condensation/ParityDecisionSignals.lean) checks both directions. The code with a fair flip is particularly instructive. Conditioned on the full message, each individual bit is fair. Relations among the positions can still be informative.

## The general theorem for any finite pair

Fix a finite joint action set and $m$ real losses $\ell_j(x,y,a)$. A decision at position $i$ is any function of the whole shared message and $i$. To test several decoders jointly, use a tuple of actions. Let $v$ be the allowed maximum excess per pair in nats. For any finite pair $(X,Y)$, the following are equivalent.

1. For every $\varepsilon>0$ and all sufficiently large $n$, some exactly decodable length-$n$ code costs at most $n(v+\varepsilon)$ and admits decisions whose expected losses per pair are within $\varepsilon$ of the prescribed $t_j$.
2. A finite auxiliary $Q$ and decision $a(Q)$ attain all $t_j$ exactly and satisfy
   $$
   \max\{I(Y;Q\mid X), I(X;Q\mid Y), I(X;Y\mid Q)\}\le v.
   $$
3. The first assertion holds with **zero error in all the expected losses**, retaining the $\varepsilon$ in the cost budget.

[`playable_iff` and `Feasible.plays`](../Rati/Condensation/BlockDecision.lean) check the equivalence. If the underlying positive source has $N$ atoms, [at most $N+2+m$ auxiliary values suffice](../Rati/Condensation/DecisionRegion.lean). The bound is independent of the size of the action set.

The proof reuses three ideas from the [block limit](CONDENSATION_BLOCKS.md#the-many-pair-limit).

* **Sample a position.** Put the position, the shared message and both prefixes in $Q$. Tension can only decrease per pair. The old decision can ignore the prefixes and still has exactly its old mean losses.
* **Keep the tests during sparsification.** Preserve each expected loss as one extra linear constraint on the mixture of posteriors. Minimize on the resulting compact family of tables. A strict constraint valid for all feasible experiments at a budget remains valid with some positive slack. [`stable_tests`](../Rati/Condensation/DecisionStability.lean) makes that slack uniform over all lengths, including extra private observations that preserve the mutual information of the words.
* **Cover with the histogram fixed.** The [cover](../Rati/Condensation/WordCover.lean) preserves every additive loss of the chosen action rule, since reassignment keeps both the observation word and the histogram of the extension. Use the original private words for exact decoding.

For noisy parity every optimal auxiliary has just the two posterior types in the table. Group its labels by type and keep the distribution of the action in each group. Conversely split the two types with the desired action probabilities. This gives the randomized-bit description.

The [refinement theorem](../Rati/Condensation/DecisionRefinement.lean) shows that **every** vector in this region remains attainable when the readers have additional observations that preserve mutual information, even when these vary with length. Couple the chosen message to the finer source over the original word. The private slots recover the enlarged reports, the expected losses on the original reports stay fixed and the cost can only decrease. The sampling converse rules out an enlargement of the limiting region.

## How to use the result

For mean Hamming loss on noisy parity, the [exact prediction curve](CONDENSATION_PREDICTION.md) evaluates this region at every cost, including a closed form for a price per mistake.

The [worked Lean examples](../examples/Condensation.lean) are in `CondensationExamples.ParityWords`. The framework covers additive tasks on the two reported symbols. Choosing a rule after seeing the task is allowed. Tests involving long-range structure, distribution shift, or how many training samples it takes to learn a rule ask for additional guarantees.

For comparison, [`common_record`](../Rati/Condensation/Decision.lean) uses Rati's [decision memory](../Rati/Physics/DecisionMemory.lean) to ask which decisions are possible from a record that each reader must compute on its own. That exact requirement excludes every nonconstant record in the positive-noise example. Allowing one encoder to read both reports changes what is available for decisions.
