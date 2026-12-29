# One bit from each person

Suppose we have independent people, each with a private history of actions. A scientist wants to know how rewards are distributed in the population. It may be impossible to determine even the sign of **one** person's reward, however long we watch. What can we learn if each person sends us one bit?

**The questions matter.** For a population mean, everyone can answer the same randomized question. To learn a whole distribution with infinitely many possible feature values, the number of different binary questions must grow. Even if the questions can change every time we run the survey, an arbitrarily large crowd answering a fixed number of them cannot do it.

**The kind of error matters too.** Knowing which reports were lost can make consistent estimation possible even when a channel with exactly the same single-bit guessing accuracy makes it impossible. This holds even against a central encoder with noiseless feedback. See [the reliability calculation](SLT_LINKS.md).

**Who sees the raw data matters when the observations change.** The records here retain their early actions. In [fresh panels](SLT_BATCH_BITS.md), even the first action gets weaker over time. For one such schedule, seeing the entire panel before choosing the bits makes the difference between learning only constants and recovering the whole population.

## The experiment

At stage $i$, observe $N_i$ independent people. Each draws one hidden parameter $w$ from the same unknown population $\mu$ and generates $n_i$ actions. We use the [panel model](SLT_PANELS.md), with compact metric parameter space, finite records, continuous record probabilities and deterministic truncation. Records within one person can be dependent. An estimator uses that stage alone. Both sample sizes can fluctuate.

For the [saturating model](SLT_RESPONSE.md), write $w=(x,y)$ for reward and nonnegative amplitude. Take any positive decay exponent $\alpha$. The class $xy=0$ is indistinguishable even with all the record laws, so a feature $f$ must be constant on that class. Suppose $f$ is continuous, takes values in a separable metric space and has infinite range on the compact allowed set. The target is the distribution of $f(w)$ in the weak topology.

In every row below we need that condition on $f$ and $n_i\to\infty$. The other **necessary and sufficient** conditions are as follows.

| What the scientist can read | Further requirement |
|---|---|
| The complete histories | $N_i\to\infty$ |
| $B_i$ bits chosen jointly after seeing every history, with $B_i\le N_i$ | $B_i\to\infty$ |
| One predetermined yes-or-no answer from each of any $B_i$ distinct people, everyone else silent | $B_i\to\infty$ |
| A list of $J_i$ possible questions, one question assigned to each person, $A_i$ possible answers | $N_i\to\infty$ and $J_i(A_i-1)\to\infty$ |
| One bit each, $J_i$ possible questions, known noisy channels | $J_i\to\infty$ and [total strength](SLT_LINKS.md) $\to\infty$ |

The upper bounds give **uniform** convergence in probability over populations. The lower bounds require only pointwise convergence at every fixed population. Assignments and positions are public and fixed before observing the data. The costs count reports, with no charge for specifying the questions or for computation. Alphabet sizes in the list model are positive. Private randomization in local questions is independent across people. For [adaptive selection from a prepared list](SLT_FOLLOWUP.md#what-if-we-charge-for-the-whole-list) the same list sizes suffice with preassignment. A shared random source is outside this comparison.

## A schedule that knows nothing about the task

For a fixed prefix length $k$ and a possible prefix $z$, ask

> Did your history begin with $z$?

Allocate half the people to length zero, a quarter to length one, an eighth to length two, and so on. Cycle through all possible $z$ of a given length. The length-zero question can be redundant. This simple rule lets us index a person by their position alone. The decoder can ignore questions whose prefixes are too long for this stage.

For a prefix alphabet $E_k$, [the schedule](../Rati/Learning/PanelQuestions.lean) gives at least $L$ independent trials per entry using

$$
2^{k+1}|E_k| L
$$

people. For $0<r\le1$, the probability that any estimated entry differs from the true entry by at least $r$ is at most $2|E_k|\exp(-Lr^2/4)$. The entries come from separate people and need not sum to one. Fit the closest feasible table in the maximum norm. At each target tolerance compactness supplies a fixed prefix and a positive accuracy sufficient for that fit. The [same schedule](../Rati/Learning/PanelOneBit.lean) works for every identifiable continuous target in the compact panel model. The decoder and its choice of precision may depend on the target.

Even a slowly growing subset of the panel suffices. Conversely, for each finite collection of distinct target values choose disjoint small balls around them. Consistency forces a central decoder to have at least one possible message landing in each ball eventually. This proves [the total-bit threshold](../Rati/Learning/PanelCommunication.lean). It gives no equality of finite-sample efficiency.

## Why more people cannot always replace more questions

A question with $A$ possible answers contributes at most $A-1$ independent probabilities. Each is a linear average over the population, including when the respondent uses a private coin. Repeating that question may estimate those same probabilities extremely well.

The delicate case is a **different** list of questions at every stage. Two populations that give identical answers today could separate tomorrow. A pointwise lower bound must rule out this possibility too.

* Choose $2d$ people with distinct feature values and form $d$ pairs. Vary how the mass of each pair is split. This gives a $d$-dimensional cube of different target laws.
* Fewer than $d$ linear averages leave some unit direction invisible. The direction can change with the stage. Throughout a smaller ball, translating by it leaves the data law unchanged and moves the target by at least a fixed positive amount.
* Pointwise convergence of the error probabilities implies almost uniform convergence outside a set of arbitrarily small volume. Translation preserves volume, so at a late stage one can choose **both** ends of the invisible shift outside that set. The same data law cannot put probability greater than one half on each of two disjoint success regions.

This [moving-direction argument](../Rati/Math/UniformShifts.lean) applies to [any finite experiment with continuous probabilities](../RatiSLT/PopulationTests.lean) whose law depends on the population through a list of measurable expectations. For an infinite-range feature distribution the list length must diverge.

Conversely, at fixed precision either send the whole required prefix as one of many labels, or use finitely many binary questions. As $J_i(A_i-1)$ diverges, one of these methods is always available eventually, even if the methods alternate forever. [PopulationSurvey](../RatiSLT/PopulationSurvey.lean) and [RewardSurvey](../RatiSLTExamples/RewardSurvey.lean) give the matching statements.

## What changes for a mean

The [one-question criterion](SLT_COMMON_QUESTION.md) now covers any continuous target on all populations. In addition to the ordinary identification and transmission requirements, the target must be determined by the mean of one continuous individual score. This condition is necessary even if each stage changes the randomized question. The [finite-menu theorem](SLT_DIMENSION.md) extends the test to every fixed positive number of questions.

A [population mean](SLT_PANEL_MEANS.md) can be approximated by averaging one table $t$ of record scores. If $t$ takes values in $[l,l+R]$, each person can instead send a bit with probability $(t-l)/R$ of being one. Rescale the observed frequency by $R$ and add $l$. The rule is identical for everyone at that stage. Even [unreliable channels](../RatiSLT/MeanLinks.lean) preserve the consistency threshold when decoded with their known strengths.

For positive amplitude, with infinitely many rewards at some fixed amplitude, both mean reward and the whole reward distribution require long records and many people. The difference is how many distinct questions must be asked. Fixed record lengths can work for [two specified rewards](../RatiSLTExamples/TwoRewards.lean). The general theorem for a common question permits private randomization.

A useful comparison is [one-bit randomized rounding](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2021.25). The survey also needs to infer a suitable score of a hidden variable from a history. Its existence and possible range are separate statistical questions. [Fresh batches](SLT_BATCH_MOMENTS.md) require particular care because even the earliest actions can get weaker with sample size.

Run `lake build RatiSLTExamples.RewardBits RatiSLTExamples.RewardSurvey RatiSLTExamples.RewardReliability`. The combined axiom check is `bash tools/check_slt.sh`.
