# One observation, three memory budgets

Suppose you can watch another agent for as long as you like, but you get to send only one label to the person who will use the evidence. The recipient chooses the question **after** you send the label. How many different labels do you need?

For the same [three possible rewards](SLT_OPTIMAL_ACTIONS.md), the answers are **one, three and six** when $0<\alpha\le 1/2$.

| What the recipient must retain | Minimum number of labels | What to send |
|---|---:|---|
| Every learnable fact about the reward | 1 | Always send the same thing |
| Every choice that can be made reliably | 3 | Name a pair of possible rewards containing the truth |
| The optimal expected value of every bounded decision | 6 | Name either a singleton or a pair, keeping the distinction |

These are sizes of a fixed alphabet. The corresponding fixed-width records take 0, 2 and 3 bits. They measure what to save **after** processing the observation. The cost of doing that processing and the [entropy price of giving two readers a shared file](CONDENSATION_SYNTHESIS.md) answer different questions.

Make the very same evidence fade faster, with $\alpha>1/2$. Now one label keeps both the facts and the reliable choices. **No bounded number of labels** keeps all values, even asymptotically. [Why weaker evidence can take more space](LEARNING_FORECAST_MEMORY.md) proves the sharp change and explains why any growth to infinity is enough.

## Why a pair can be more useful than a fact

The possible immediate reward gaps are 2, 3 and 4. The first two actions are fair coins. They nominate a gap $T$ with probabilities $1/2,1/4,1/4$. The next actions gradually reveal the answer to **“Was $T$ right?”** The strength of this signal at step $n$ decays like $n^{-\alpha}$. Take $0<\alpha\le 1/2$, including the endpoint. The full record then [approaches the experiment](../RatiSLT/FollowupAnswers.lean) that reports the nomination and its correct yes-or-no answer.

* If the answer is yes, the gap is known. If the answer is no, the other two gaps are still possible. **Every pair** can be left together by a negative answer. Any fact that is always learnable has to take the same value on every pair.
* The observer can still reliably cross out one wrong gap. After a negative answer, cross out the nominee. After a positive answer, cross out either of the others. Every choice that can be made reliably has a common acceptable answer on each pair. The three negative cases force three different records even with randomization.
* On a positive answer the scientist knows more than the pair conveys. Under a uniform prior, the six posteriors are the three point masses and the three distributions uniform on a pair. A user rewarded for accurate probability forecasts cares which of the six occurred. Any positive prior gives six distinct posteriors.

With a uniform prior, the best probability of guessing the entire state tends to $2/3$. The best probability of crossing out a wrong state tends to 1. No nonconstant binary question about the state can be answered with error tending to zero. The reward model, including the agent's planning equation, is checked in [ExclusionMDP](../RatiSLTExamples/ExclusionMDP.lean). The limits are in [Exclusion](../RatiSLTExamples/Exclusion.lean), and the minimal records in [`one_three_six` and `three_stable`](../RatiSLTExamples/ExclusionStorage.lean).

## How to compute the three sizes

Let $F_n(y\mid i)$ be the probability of observation $y$ under state $i$ at horizon $n$. There are finitely many states. Each observation space is finite and may grow. For a nonempty set $S$ of states, measure how much probability they **all** have in common,

$$
\omega_n(S)=\sum_y\min_{i\in S}F_n(y\mid i).
$$

Call $S$ persistent if this common mass does not tend to zero. Singletons always persist. For a pair, the mass is one minus total variation. If a later observation can simulate each earlier one, the mass is nonincreasing, and persistence means a positive lower bound. If the observations tend to a finite experiment $B$ in both directions of simulation, $S$ persists exactly when **one output of $B$ is possible in all states in $S$**. These [tests for persistence](../Rati/Learning/PersistentGroups.lean) work even when every raw history has positive probability in every state.

1. **Facts.** Join states whose pair persists. Take connected components. A function of the state is learnable with error tending to zero exactly when constant on each component. The number of components is the [minimum alphabet for all such functions](../Rati/Condensation/FactRecord.lean). For [several readers](CONDENSATION_LEARNABLE.md), include an edge if any reader needs it.
2. **Reliable choices.** Specify which answers each state accepts. A rule with vanishing error in every state exists exactly when each persistent group accepts at least one common answer. Keep only the inclusion-maximal groups. Naming one containing the truth works for **every** such task on the same successful event. With accumulating evidence their number is the [minimum alphabet](../Rati/Learning/DecisionStorage.lean).
3. **Expected values.** Given a finite limit $B$, count its distinct positive-probability posteriors at any full-support prior. This is the [minimum alphabet](../Rati/Learning/ValueStorage.lean) for retaining $B$ up to vanishing simulation error in both directions, equivalently all bounded decision values under all priors. Repeated columns proportional to each other count once. A deterministic encoder can save the best action in one [quadratic forecasting task](LEARNING_DECISION_TESTS.md).

[`Record.ordered` and `Record.sizes`](../Rati/Condensation/RecordSpectrum.lean) prove the ordering and all three minima together under the stated refinement and finite limit hypotheses. The lower bounds allow randomized encoding and different rules at every horizon. All three upper bounds use deterministic encoders. With a finite limit you can do the counting directly on its columns. The graph forgets which states occur **together**. The maximal groups forget their **relative probabilities**.

## How reliable is the group test at a finite horizon?

If no answer works throughout $S$, any rule makes a mistake somewhere on every observation. Weight that mistake by the smallest probability of the observation over $S$ and sum. For errors $e_i$ under state $i$,

$$
\omega_n(S) \le \sum_{i\in S} e_i.
$$

This also holds for [randomized rules with finite answers](../Rati/Learning/GroupDecision.lean). Conversely there is a deterministic rule whose error in **each** state is at most the sum of $\omega_n(S)$ over the incompatible sets. With $a$ possible answers one need only sum over incompatible sets of size at most $a$. Choose a witness state ruling out each answer. On each observation there is an answer that works in all states with likelihood above the [sum of these minimum likelihoods](../Rati/Learning/ObstructionMenu.lean).

[The limiting criterion](../Rati/Learning/UniversalReport.lean) allows even infinite answer spaces. For a finite payoff table, call every maximizer in each state acceptable. Under any full-support prior, the optimum then [reaches the fully informed value](../Rati/Learning/GroupLoss.lean) exactly for the tasks that pass the group test. This differs from preserving the original observation's value on every task, including tasks where even the original observation falls short.

## How large can the list of groups be?

Ten states can require **252** labels to keep every reliable choice. Imagine a sensor reporting a uniformly selected five-element set containing the truth. Every pair shares an output. Asking for a list of five containing the truth forces the precise set that came back, since all five states are still possible. Each of the $\binom{10}{5}=252$ sets can occur.

For $d\ge1$ states the [sharp worst case](../Rati/Learning/DecisionLayers.lean) is $\binom{d}{\lfloor d/2\rfloor}$. Distinct maximal groups are incomparable by inclusion, so [Sperner's theorem](../Rati/Math/MaximalFamily.lean) bounds their count. A sensor using a middle layer attains it. The [worked example](../examples/Condensation.lean) checks the ten-state case. The size of a single reported list and the number of labels needed to specify **which** list are different quantities.

## Can the stored answer settle permanently?

For a finite family of feedback laws on binary actions, **yes, at the same alphabet size**. Give each state positive prior probability. On an infinite action stream, the survivors are the hypotheses with positive limiting posterior. Equivalently their cumulative Hellinger discrepancy from the true model is finite along this stream.

The finite observation formula has a second reading. With prior $\pi$ and posterior $p_n$,

$$
\omega_n(S)=\mathbb E_{\pi}\!\left[\min_{i\in S}\frac{p_n(i)}{\pi(i)}\right].
$$

This [identity](../Rati/Learning/OverlapPosterior.lean) lets us take the limit. A group persists exactly when it can [survive together with positive probability](../RatiSLT/JointSurvival.lean). The solvable tasks are the same whether we ask for vanishing error or for eventual correctness almost surely. Different rules may witness these two statements.

A [single deterministic threshold schedule](../RatiSLT/StableSurvival.lean) tending slowly enough to zero eventually identifies the entire random survivor set, almost surely. The [proof](../Rati/Math/AlmostSureRate.lean) uses almost uniform convergence outside successively smaller exceptional sets with summable probabilities. Assign each possible survivor set to a fixed maximal group containing it. This gives a [record that settles](../RatiSLT/StableRecord.lean). The recipient needs only a fixed decoding table for each chosen task. Even allowing the decoder to know the horizon and the record to keep changing cannot reduce the minimum.

The encoder can inspect the full history at each horizon. The proof gives no effective deadline or indication that the last change has taken place. A [rule that must know when to commit](LEARNING_STOPPING.md) faces a different problem. A [continuous prior](SLT_CONTINUOUS_PRIORS.md) also needs separate arguments.

## What if a question comes with a fresh observation?

A stored record might have to answer a query using a local reading, such as the result of trying to restore a premise. Regard a whole contingent plan as one action. For **each** persistent group, query and local reading, the states in that group giving that reading must admit a common acceptable answer. This [criterion](../Rati/Bridge/LearnedMemory.lean) permits infinite queries, readings and answers. It reduces exactly to [decision memory](DECISION_MEMORY.md) when the evidence is a fixed deterministic record.

Run `lake build examples.Condensation examples.CondensationAudit RatiSLTExamples.ExclusionThreshold` to check the examples and their dependencies.
