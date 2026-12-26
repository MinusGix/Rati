# Which decisions survive compression?

Two readers recover their own reports exactly using a shared message and two private records. A third person sees **only the shared message**. How well can that person act on a pair of reports chosen at a uniformly random position of a long word?

For noisy parity at optimal cost there is a short answer. Any attainable performance on a finite list of additive tests can be matched by **seeing one fair bit and randomizing an action from it**. One particular sequence of codes is simultaneously optimal for every fixed finite decision problem in the limit. Another sequence at the same limiting cost makes every individual bit unpredictable.

For a single pair with freely chosen independent private masks, the [finite decision region](CONDENSATION_FORECASTS.md#a-finite-optimization-for-two-readers) gives support bounds and exact attainable expectations. The rest of this guide studies long words.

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

**One encoder for every task.** At each length $n$, choose the [informative cover](../Rati/Condensation/ParityUniversal.lean) of the triple before the task is specified. It outputs a bit word. For any loss and any bit-to-action rule, applying that rule at each position has *exactly* the expected loss of the table, averaged over positions. The excess above the limiting cost is $O(\log n)$ for the entire word. For each fixed finite action set and loss, even a decoder seeing all $n$ output bits cannot improve on the best table rule by a fixed amount as $n$ grows. The cost tolerance in this last assertion can depend on the loss.

**What about every other encoder?** For any finite family of tests, [`playable_via_bit`](../Rati/Condensation/ParityDecisionRegion.lean) identifies the full set of limiting loss vectors at the optimal cost. Choose any joint law of a fair bit $B$ and a finite action $A$, and draw the pair from the corresponding row independently of $A$ given $B$. Compute the losses on $(X,Y,A)$. Every resulting vector is attainable and this accounts for all of them. Taking indicators of the cells $(x,y,a)$ tests the whole joint distribution at a sampled position.

This is a comparison in the sense of [Blackwell's work on experiments](https://doi.org/10.1214/aoms/1177729032). A randomized rule based on one observation can reproduce the decision statistics of another. Here the statement concerns the limiting statistics of a sampled pair. It gives no simulation of the full joint law of an entire word and its shared message.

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
