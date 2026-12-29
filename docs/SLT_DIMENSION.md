# How many distinct questions does a decision require?

Consider two scientists using the same population, the same survey and one transmitted bit per person. Both want to summarize the first ten moments of a trait $X\in[-1,1]$ by one number.

| Target | Minimum number of questions |
| --- | ---: |
| $M_1+\cdots+M_{10}$ | 1 |
| $M_1^2+\cdots+M_{10}^2$ | 10 |

Here $M_j=\mathbb E[X^j]$. Everyone in the first survey answers the same randomized yes-or-no question about their own actions. The second survey needs ten groups, even with randomized questions. Deterministic questions suffice for those ten groups. Nobody sends ten bits. [QuestionCount](../RatiSLTExamples/QuestionCount.lean) works this out for every positive number of moments on one [explicit schedule with erasures](../RatiSLTExamples/PanelPooling.lean).

Which measurement is missing when we save a question? Comparing decisions on two populations in isolation gives an incomplete answer. Compare the decisions **after each population is blended with the same background**.

When the target is a **choice**, use the vector of essential payoff differences. In [an example with two possible prices](SLT_PRICE_QUESTIONS.md), any single price takes one question. Two distinct prices take two questions even though there are still only two actions.

## A test using only the decision

Take the space of all probability laws on a compact metric type space $W$. The target $F$ is a continuous function of the law, with values in any metric space. Say that $\mu$ and $\nu$ are interchangeable if

$$
 F((1-t)\rho+t\mu)=F((1-t)\rho+t\nu)
 \quad\text{for every population }\rho\text{ and every }0\le t\le 1.
$$

Define the dimension of $F$ as the least $d$ such that $d$ continuous individual scores $g_j:W\to\mathbb R$ suffice. That means that agreement on their population averages implies agreement on $F$. A constant decision has dimension zero. The dimension can be infinite.

Whenever the dimension is finite, the scores can be chosen so that

$$
 \mu,\nu\text{ are interchangeable}
 \quad\Longleftrightarrow\quad
 \int g_j\,d\mu=\int g_j\,d\nu\quad(1\le j\le d).
$$

This equivalence matters. A sufficient list can contain measurements the experiment cannot provide. With these scores, any family of linear measurements that determines the decision also determines every one of its coordinates. Changing the list of coordinates only changes the affine basis. Choosing a population for the origin and one for each axis fixes the scores uniquely. [FrameMinimal](../Rati/Learning/FrameMinimal.lean) proves minimality and the explicit change of basis. [PopulationDimension](../RatiSLT/PopulationDimension.lean) identifies the scores at point masses.

### Why does squaring matter?

Write $v(\mu)=(M_1(\mu),\ldots,M_k(\mu))$. For $F(\mu)=\|v(\mu)\|_2^2$,

$$
 2F(\mu)+2F(\nu)-4F((\mu+\nu)/2)
   = \sum_{j=1}^k \big(M_j(\mu)-M_j(\nu)\big)^2 .
$$

If $\mu$ and $\nu$ are interchangeable, all three values of $F$ on the left agree. Every one of the $k$ moments must agree. For each $j$ there are [two laws](../RatiSLT/MomentDegree.lean) agreeing on all lower moments and differing at $j$. These successive distinctions force $k$ independent coordinates. The argument works for [other lists of averages](../Rati/Learning/DecisionChain.lean) with the same property.

By contrast the sum itself is the average of $x+x^2+\cdots+x^k$. For this job the individual contributions can be added before averaging.

## From averages to transmitted bits

In each stage a researcher preassigns one of at most $m$ questions to each person. A question is a probability of saying yes for each possible individual record. The coins are independent, the output channels can differ, and both the assignment and the questions can change at every stage. The decoder sees only the current replies. The following criteria apply for $m\ge1$.

* In [fresh panels](SLT_BATCH_BITS.md), each person produces $\ell_i$ independent signs given their type $x$, with mean $\tanh(d_ix)$ and $d_i\to0$ through positive values. Write $S_i$ for total link strength. A positive order $j$ is available if eventually $\ell_i\ge j$ and $S_i\min(1,\ell_i d_i^2)^j\to\infty$. The [criterion](../RatiSLT/BatchQuestions.lean) is that the available moments determine $F$ **and** its dimension is at most $m$. In particular, [sums of squares](../RatiSLT/MomentQuestions.lean) require order $k$ to be available and $m\ge k$.
* For [nested action histories](SLT_ONE_BIT.md) with continuous row laws and a nonconstant decision, the [criterion](../RatiSLT/HistoryQuestions.lean) is that the record laws at all eventually available lengths determine $F$, total strength diverges, and the dimension is at most $m$. A constant decision requires no evidence.

Success at every fixed population already implies these conditions. When they hold, the construction succeeds **uniformly** over populations. At any fixed precision approximate each coordinate by a score on one record. Rescale each score to a probability. Split the links by [total strength](../Rati/Learning/BinaryMenu.lean) so all estimates concentrate simultaneously. Compactness transfers the estimates to the target. For deterministic tables the dimension remains a lower bound. Attaining it can [require private randomness](SLT_GATE.md).

## Why changing the questions cannot evade the bound

The probability of a yes before transmission is affine in the population. Every output probability, including the probability of a whole vector of replies, is a function of just the list of yes probabilities. A stronger lower bound therefore applies to [any such observation](../Rati/Learning/VectorObservation.lean) with continuous output probabilities. A shortage of questions on even one infinite subsequence is enough.

1. [Remove interchangeable differences](../Rati/Learning/MixtureSubspace.lean) from the vector of all affine test values. This is a linear quotient. The key cancellation step uses continuity to show that if one displacement is invisible in all backgrounds, every feasible proportional displacement is invisible too.
2. Choose independent directions in that quotient. Around a suitable mixture there is a [small cube](../Rati/Learning/MixtureCube.lean) containing all those directions. A shorter list of tests misses a unit direction on the cube. The direction can change with every stage.
3. Pass to a convergent subsequence of directions. The [moving alternatives argument](../Rati/Learning/MovingExperiments.lean) uses the Baire theorem on an open ball. At every background, pointwise consistency forces equal answers at the two limiting points. This contradicts independence. A pair moving with the sample size alone would only obstruct uniform consistency.
4. Choose a [basis](../Rati/Learning/DecisionBasis.lean) of the remaining directions. If a coordinate jumped along a convergent sequence, we could offset the jump by moving the background on the cube. The limit would make a nonzero displacement invisible. This proves [continuity](../Rati/Learning/FrameContinuity.lean). On a space of laws, every continuous affine coordinate is a [population average](../RatiSLT/PopulationAffine.lean).

Counting every question prepared gives [the same answer even with feedback](SLT_FOLLOWUP.md#what-if-we-charge-for-the-whole-list). Counting just the questions used on one run can give a dramatic saving. [Mean absolute deviation](SLT_FOLLOWUP.md) needs two successive questions and a growing number of preassigned questions. These results use the full set of populations. A [known countable list](SLT_GATE.md) can give an entirely different answer.

```sh
lake build RatiSLT.HistoryQuestions RatiSLTExamples.QuestionCount
```
