# When does a noisy bit count?

At position $j=1,2,\ldots$ give each person a link with reliability $s_j=j^{-3/4}$. Compare two ways to send a bit.

* **Flip** it with probability $(1-s_j)/2$.
* **Erase** it with probability $1-s_j$. When the erasure is marked, guess a fair coin.

Both give success probability $(1+s_j)/2$ for guessing a fair input. Yet with the marked erasures a survey can consistently estimate an entire reward distribution. With the flips even a sender who sees everyone's raw history and receives noiseless feedback cannot achieve consistency.

[RewardReliability](../RatiSLTExamples/RewardReliability.lean) proves the separation throughout $1/2<\beta\le1$ for $s_j=j^{-\beta}$. Stage $i$ has $i$ people with $i$ actions each. The assumptions on the [saturating reward model](SLT_ONE_BIT.md#the-experiment) are unchanged. The decay $\alpha$ of a person's action bias and the decay $\beta$ of reporting reliability refer to **different** mechanisms.

There is a different regime when every action is collected at the same vanishing signal level and even the first action loses information. In those [fresh panels](SLT_BATCH_BITS.md), the timing of pooling can determine whether a population law is learnable.

## A sum that works even for asymmetric links

Let $K_j$ be the known channel from a binary input to a finite output at position $j$, with rows $P_0,P_1$. Take $m=(P_0+P_1)/2$ and put

$$
q(y)=\frac{P_1(y)-P_0(y)}{P_1(y)+P_0(y)},\qquad
c(K_j)=\mathbb E_m q^2,\qquad
S=\sum_j c(K_j).
$$

Set $q=0$ on impossible outputs. The score $q$ is the conditional expectation of the signed input under a fair prior. Thus $c$ is the fraction of its variance explained by the output. It lies in $[0,1]$. For a [flip and an erasure of equal guessing accuracy](../Rati/Learning/BinaryLinkExamples.lean) the values are $s_j^2$ and $s_j$. The two critical exponents now follow by summing powers.

The very same strength governs [simulation of the entire bit stream](LEARNING_BINARY_RECOVERY.md) from repeated uses of a fixed link when the bias can range from zero to a half. It is one of two numbers needed. The other is the chance a true input issues a reading impossible on a false input. Two links can agree on guessing accuracy, strength and the fair output distribution, yet have different sample requirements even in the power of the sample size.

For a compact regular panel family with continuous target of infinite range, the following conditions are equivalent.

1. A sender with all histories, randomization and exact feedback can achieve pointwise consistency.
2. The record lengths eventually available jointly identify the target, and $S_i\to\infty$.
3. For **any growing list size** $J_i\to\infty$, one can preassign deterministic binary questions to individuals, using at most $J_i$ different tests at stage $i$, and achieve uniform consistency.

Here the sender has one use of each prescribed link, in order. Each channel invocation is fresh and depends on the past through its input. The decoder sees only the ordered outputs. In the local protocol there is one link per person, and each input depends only on that person's record and their assigned test. There are no assumptions about relative growth rates or monotone schedules. These are [consistency statements](../Rati/Learning/SurveyLinkUniform.lean). A central encoder may achieve much better rates.

For the law of a continuous, infinite-range feature over arbitrary populations, $J_i\to\infty$ is also **necessary** for the local protocol. Here $J_i$ counts ways to choose the input bit, before the channel acts. A changing collection of reporting errors cannot manufacture more independent questions. The formal statements are [PopulationLinks](../RatiSLT/PopulationLinks.lean) and [RewardLinks](../RatiSLTExamples/RewardLinks.lean). For a nonconstant mean [one common randomized question](../RatiSLT/MeanLinks.lean) suffices under condition 2.

## How to read the answers

When a particular question has true yes-probability $p$, the received score has expectation $(2p-1)c$ and second moment at most $2c$. For a group with total strength $L>0$ use

$$
\widehat p=\frac12\left(1+\frac{\sum_j q_j(Y_j)}{L}\right).
$$

[BinaryEstimate](../Rati/Learning/BinaryEstimate.lean) proves
$\Pr(|\widehat p-p|\ge r)\le 2\exp(-Lr^2/2)$ for $0<r\le 1$.
For a score table on an interval of width $R$, randomize a bit with the corresponding rescaled probability and undo that scaling at the end. The same bound holds at error $Rr$ about the expected table score. Any bias relative to the target has to be added separately.

To estimate $d$ prefix frequencies, [assign](../Rati/Learning/BinaryBalance.lean) each next person to a question with the smallest accumulated strength. Since no link contributes more than one unit, $S\ge d(L+1)$ suffices to give every question strength at least $L$. A union bound and fitting the table give the result. An entirely useless link costs nothing in this calculation.

## Why feedback cannot remove the threshold

Fix any finite collection of $m$ possible target values more than $2\varepsilon$ apart. Let $a_j$ denote the probability of estimating target $j$ to within $\varepsilon$ when it is true. [BinaryTesting](../Rati/Learning/BinaryTesting.lean) proves the finite bound

$$
\sum_{j=1}^m a_j^2\le \exp(S).
$$

The common reference is the output law from independent fair inputs. Every conditional input bias $b\in[-1,1]$ gives output density $1+bq$ and second moment $1+b^2c\le\exp(c)$. Iterate this bound along a [feedback transcript](../Rati/Learning/BinaryFeedback.lean). By Cauchy–Schwarz, squared success is at most $\exp(S)$ times the reference probability of its success region. Those regions are disjoint. A random initial observation is allowed. Arbitrarily large finite collections of targets then [force divergence](../Rati/Learning/BinaryLimit.lean), even for pointwise consistency.

## A matching criterion for the central sender

For an arbitrary sequence of finite experiments and a target with **compact infinite range**, [BinaryRelay](../Rati/Learning/BinaryRelay.lean) proves that pointwise consistency with a central sender is possible exactly when it is possible from the raw data and $S\to\infty$. If the raw estimates are uniform, the encoder can preserve that guarantee. The encoder is deterministic and uses no feedback. For a finite target range the growth condition need not be necessary. A single noiseless link can send a binary answer exactly.

The finite coding estimate gives some sense of scale. For $M$ labels, [BinaryCode](../Rati/Learning/BinaryCode.lean) supplies a code with

$$
\max_i\Pr(\text{error}\mid i)\le
(M-1)\prod_j\frac{1+\sum_y\sqrt{K_j(y\mid0)K_j(y\mid1)}}2
\le (M-1)e^{-S/4}.
$$

Choose the input words to minimize the sum of the pairwise affinities of their output laws. Replace a single word. The change in the sum counts its interaction with each competitor twice, once in each direction. It cannot decrease the total. Average that replacement over a fair independent word to bound the original sum against every word's competitors. [Maximum likelihood decoding](../Rati/Learning/CodingAffinity.lean) charges every error to one of these affinities. This controls the worst label directly.

Thus the logarithm of the number of transmittable labels can grow proportionally to $S$, and the packing bound prevents faster growth at a fixed positive success probability. The constants in the two bounds differ. For consistency it suffices to transmit a label for a nearby point in a finite net and refine the net slowly.

This connects two methods in distributed inference. [Acharya, Canonne and Tyagi](https://proceedings.mlr.press/v99/acharya19a.html) analyze contraction of chi-square fluctuations through constrained observations. [Barnes, Han and Özgür](https://jmlr.org/papers/v21/19-737.html) study the Fisher information that survives quantization. Here the same elementary score controls the second moment in a testing bound and gives an estimator. Indeed $1+bq$ has derivative $q$ in $b$, so $c$ is the Fisher information for input bias at zero. The comparison with these papers is explanatory.

Run `lake build RatiSLTExamples.RewardReliability` or `bash tools/check_slt.sh` for the combined axiom audit.
