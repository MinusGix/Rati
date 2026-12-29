# Can we choose the archive before we know the task?

A laboratory says it can afford to keep enough evidence to support **any one** decision. It can pick a different file for each decision. Can we ask for one file now and decide what to do with it later?

**Yes, for a fixed reference experiment and all bounded decision problems.** At the limiting storage price both promises give exactly the same guarantee. A single task measures the loss that even the best designer cannot avoid. At every positive block length the general construction pays at most a logarithmic extra storage charge to keep that guarantee.

## What is fixed

* The finite state $Z$ has a specified positive distribution $\mu$. Two readers have reports $X,Y$ determined by $Z$. An encoder can see the states, including details that the reports omit. The readers must recover their own actual words without error.
* The state word consists of independent draws from $\mu$. Each reader can use the shared message and its own private file. The storage budget is the largest of the three [entropy excesses](CONDENSATION_BLOCKS.md#the-same-charge-in-all-three-coordinates) per draw, in nats.
* An analyst sees the **whole shared message and a uniformly sampled position**. A decision concerns the state there. The reference experiment $K$ is any finite observation of that state, such as the state itself, an instrument or a statistic.
* A task specifies a prior $\pi$, a finite action menu and rewards $u$ between zero and one. The analyst may choose a new action rule for each task. The prior reweights the conditional rows of the experiment. It leaves the storage law $\mu$ fixed.

Write $V(L,\pi,u)$ for the best expected reward using $L$, and $D_v$ for the finite experiments attainable at limiting price $v$. The [single-draw criterion](CONDENSATION_EXPERIMENTS.md#the-finite-optimization-behind-the-result) describes $D_v$ with finite probability tables. It allows randomization. Choose $v$ at least the least unconstrained rate $r$.

## The designer and the tester can move in either order

Let $\Delta(L,\pi,u)=V(K,\pi,u)-V(L,\pi,u)$. Then

$$
\boxed{
\min_{L\in D_v}\ \max_{\pi,u}\Delta(L,\pi,u)
=
\max_{\pi,u}\ \inf_{L\in D_v}\Delta(L,\pi,u)
=
\min_{L\in D_v}\delta(L,K).
}
$$

Here $\delta$ is the smallest [worst-state simulation error](LEARNING_COMPARISON.md#simulation-is-the-worst-decision-loss). Both players have optimal choices. On the left the analyst may use any finite menu. On the right **as many actions as outputs of $K$ suffice**. The hardest task can depend on the target, budget and storage law. It works against every affordable experiment, whatever the size of its alphabet. The optimal experiment can use the same output alphabet as $K$.

The equality has an operational form. Suppose for every positive slack, each task on that smaller menu admits some block code meeting the storage and loss bounds up to that slack. The length can depend on the task and slack. Then for every $n\ge1$ there is **one deterministic table**, even when the separate codes used randomization, that works on all finite menus with the original loss bound and at most $nv+O(\log(n+1))$ total storage excess. Conversely a task witnessing the unavoidable loss works against all finite codes meeting the exact budget $nv$. At the limit we may request the same loss bound in the reverse direction as well.

| Lean result | Guarantee |
|---|---|
| [`saddle`](../Rati/Condensation/DecisionSaddle.lean) | One optimizer and one worst task with equal value |
| [`separate_blocks_iff`, `together_iff` and `Separately.publish`](../Rati/Condensation/DecisionTransfer.lean) | Reversal with separate lengths, a single experiment, and a finite code |
| [`deterministic_iff` and `deterministic_price`](../Rati/Condensation/DeterministicSaddle.lean) | A deterministic table per length, even at the minimum price up to a logarithmic fee |
| [`deterministic_accounts`](../Rati/Condensation/DeterministicPublication.lean) | Each coalition keeps its own upper bound |
| [`CondensationExamples.Decisions`](../examples/Condensation.lean) | Direct use for an arbitrary source and target |

**Why can the tester move first?** Consider all affordable tables with outputs in the alphabet of $K$. This includes the results of all decision rules with that action menu. Mixing two designs is possible at their average budget. Use an independent selector, include it in the auxiliary signal, and finally read out only the requested observation. Each conditional entropy averages over the selector.

For each design there is a state and an event on which its probability falls short of the reference by at least the optimal error. Finite separation gives one distribution on state-event pairs with that average shortfall against every design. Draw a pair secretly and reward an action by one if it belongs to the event. Conditional on the state, this gives an ordinary bounded payoff for each action. The reference can simply name its observation. The designer can optimize its entire file and action rule and still faces the lower bound. The [comparison argument](../Rati/Learning/DesignComparison.lean) applies to any convex collection of designs closed under postprocessing.

## The file can be deterministic

A randomized encoder for a finite input has $j$ private reports to preserve. A public query, drawn independently after storage, selects a state of interest with $N$ possible values. For instance the query might select a position of a word. Assume the reader can simulate a $d$-output instrument about that state from the file and the query.

[`Push.deterministic_observation`](../Rati/Condensation/DeterministicObservation.lean) replaces the encoder by a function of the input. Every private conditional entropy weakly decreases. The shared file costs at most $\log(1+j+Nd)$ additional nats. The reader can still simulate the instrument, using randomization if needed. The number of queries, priors, rewards and actions never enters this bound.

The proof preserves the $Nd$ joint masses of the state and the simulated output and $j$ expected log losses. A [sparse solution](../Rati/Condensation/SparseDecision.lean) has at most $j+Nd$ rows beyond the one per input that is unavoidable. Announce each input with several rows by name. On these cells the reader can compute the state once the query arrives. On all other cells the original file is available. This gives the simulation and explains why the file can reveal **more** than the instrument.

For a length-$n$ word put $b=Nd+2$. The two-reader guarantee pays at most

$$
Nb\log(n+1)+1+\log\log(1+b^n)+\log(3+Nd)
$$

extra nats in total, at exactly the requested forward tolerance. It combines a [bounded auxiliary](../Rati/Condensation/SmallReadout.lean), [coding with a prescribed average letter law](../Rati/Condensation/MeanObservation.lean) and the replacement above. If the analyst must also learn little beyond the reference, the [randomized construction](CONDENSATION_EXPERIMENTS.md) controls the reverse error.

## The value of an extra nat

The storage bill has three entries. For an auxiliary $Q$ from which the analyst's observation $L$ can be read, let $C=I(Z;Q)$. The [entries](../Rati/Condensation/ExperimentAccounts.lean) are

$$
p_X=C+H(X\mid Q)-H(X),\qquad
p_Y=C+H(Y\mid Q)-H(Y),\qquad
p_{XY}=C+H(X\mid Q)+H(Y\mid Q)-H(X,Y).
$$

Let $e(v)$ denote the optimum error above. Whenever $v>r$, one can choose the hardest task and three nonnegative prices $c_i$ so that **every** design, including one outside the budget, obeys

$$
\Delta(L,\pi,u)+\sum_i c_i(p_i-v)\ \ge\ e(v).
$$

A saving on one bill with a positive price makes the decision requirement stricter. Every optimum at $v$ must therefore spend the whole budget on each such bill. In particular, for any alternative budget $w$,

$$
e(w)\ge e(v)-(w-v)\sum_i c_i,\qquad
(v-r)\sum_i c_i\le 1-e(v).
$$

[`prices`, `Support.tight` and `Support.slope`](../Rati/Condensation/DecisionPrices.lean) establish these claims. The [finite separation lemma](../Rati/Math/FinitePrices.lean) uses strict feasibility to put positive mass on decisions. At $v=r$ the unpriced task theorem still applies.

## Fix the tolerated loss instead

Let $m(t)$ be the least price at loss at most $t\ge0$. There is one probability distribution $w$ on the two readers and their union such that every design meeting the loss bound has $\sum_i w_i p_i\ge m(t)$. The best design keeps every entry at most $m(t)$. This works even at zero tolerance.

The same weights work across **all block lengths and private encodings**. Any exactly decodable code meeting the decision guarantee has weighted total excess at least $n m(t)$. There are deterministic codes with every total excess at most $n m(t)+O(\log(n+1))$. See [`weights`](../Rati/Condensation/SharedWeights.lean), [`sampled_costs`](../Rati/Condensation/CoalitionCost.lean) and [`word_weights`](../Rati/Condensation/CoalitionWords.lean).

There is also an [exact reduction to ordinary condensation](CONDENSATION_DISCLOSURE.md). At zero tolerance, include the instrument output in both reports and translate each budget by the output's conditional information. At positive tolerance, optimize over a common choice of nearby output channel.

## Where the quantifiers matter

The reference stays fixed across tasks. A list of tasks that individually admit cheap codes need not include the separating task. The result allows the reader's action to change with the task. It gives no single rule for all priors, nor does it restore the original word from the public file.

The three prices can depend on $\mu$. For [any fixed weighting](CONDENSATION_WEIGHTS.md), even one agreed before learning the source, the total extra storage over the weighted optimum is at most logarithmic uniformly in the law. The **file and simulator** can be chosen before $\mu$ is known. A [single archive](CONDENSATION_DESIGN.md) keeps the target guarantee for the actual marked state and exactly preserves the statistical experiment about the source. Its excess over $n m(t)$ is at most of square-root order uniformly in the law. For statistical reuse alone [two independent adjustments](CONDENSATION_ADAPTATION.md) give logarithmic total overhead at every fixed law.
