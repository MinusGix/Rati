# When does pooling before sending a bit help?

To learn the second moment of a population, ask each person a question.

> Split your actions into two equal blocks. Did the two majorities agree?

A yes contributes $+1$, a no contributes $-1$. Someone with a strong negative tendency can produce two negative majorities. They contribute to the second moment in the same direction as someone with a strong positive tendency. For the mean, ask for the sign of just one majority.

In the model below, one deterministic question per person can match the consistency threshold of the **entire data set** on noiseless links. As the links deteriorate, it can matter enormously who sees the records before choosing the bits.

Here the receiver uses only the latest panel. [Keeping earlier bits](SLT_RETAINED_BITS.md#three-thresholds-on-the-same-links) gives a third answer. In the pooling example this recovers the first two moments, even though no nonconstant continuous function can be learned from the current individual replies.

## Three ways to read a panel

Use a [fresh panel](SLT_BATCH_MOMENTS.md) at each stage. There are $N$ independent people with latent signals $x\in[-1,1]$ drawn from an unknown population $\mu$. Each person supplies $m$ conditionally independent signs with mean $\tanh(dx)$. All actions at that stage use the same known $d$, eventually positive and tending to zero. Only this stage's data are available. Neither $N$ nor $m$ has to grow monotonically.

Each of $N$ known channels takes one bit and produces a finite output. Write $P_0,P_1$ for its output laws and define

$$
 b=\min(1,md^2),\quad
 c(K)=\frac12\sum_y\frac{(P_1(y)-P_0(y))^2}{P_1(y)+P_0(y)},\quad
 S=\sum_{j=1}^N c(K_j).
$$

A term with zero denominator contributes zero. Thus $b$ measures the evidence in one record, capped at one. $S$ measures the [strength of the links](SLT_LINKS.md), between zero and $N$.

For the $k$th moment $M_k(\mu)=\int x^k\,d\mu(x)$, $k\ge1$, **every row needs $m\ge k$ eventually**. These are the exact remaining conditions.

| Who sees the data? | Necessary and sufficient |
|---|---|
| The statistician sees all raw records | $N b^k\to\infty$ |
| A joint sender sees all raw records, then sends $N$ bits | $N b^k\to\infty$ and $S\to\infty$ |
| Each person sees only their own record, then sends one bit | $S b^k\to\infty$ |

[BatchLocalLimit](../RatiSLT/BatchLocalLimit.lean) allows the next person's randomized question to depend on all earlier **received answers**. The converse holds even for this sequential procedure. A single predetermined deterministic question per stage, repeated by everyone, suffices for an individual moment. Each person participates once. There is no exchange of raw records.

[BatchJoint](../RatiSLT/BatchJoint.lean) allows a central sender to randomize and use noiseless feedback. A deterministic joint encoder with no feedback attains the threshold. With $S\ge cN$ eventually for any constant $c>0$, the three criteria coincide. With strongly informative records ($b$ bounded below), the two communication criteria also coincide.

For **any continuous target** $F$ of the population in the weak topology, retain the orders satisfying the appropriate row, including the length requirement. The target is consistently estimable exactly when equality of all those moments implies equality of $F$. The proof gives uniform consistency over all populations from a condition necessary even for pointwise consistency. The local construction can use different preassigned questions for different people. At each precision only finitely many moments are needed. For instance the variance uses $M_1$ and $M_2$. A growing menu is allowed for the entire population law.

## A calculation with powers

Let $m=n$, $d=n^{-\alpha}$ and $N=\lceil n^\beta\rceil$, where $\alpha,\beta>0$. Suppose the average strength of a link is $n^{-\lambda}$ at every sufficiently large stage. Set $a=k\max(0,2\alpha-1)$. The required growth exponents are

$$
\begin{array}{c|c}
\text{raw records} & \beta>a\\
\text{joint sender} & \beta>\max(\lambda,a)\\
\text{individual senders} & \beta>\lambda+a .
\end{array}
$$

Equality fails. The [power law proof](../RatiSLTExamples/PanelLinkPowers.lean) compares the effective budgets to powers of $n$ within a factor of two. With reliability $s=n^{-\gamma}$, a flip with probability $(1-s)/2$ costs $\lambda=2\gamma$. A marked erasure with probability $1-s$ costs $\lambda=\gamma$. The two have [identical fair-bit accuracy](../RatiSLTExamples/PanelReportNoise.lean), $(1+s)/2$.

Take $\alpha=\gamma=1$ and $\beta=3$. With unmarked flips the local threshold for the mean is the strict inequality $3>3$, so **only constants** are learnable locally. With marked erasures we can learn the mean. Pooling before using the flips gives both the mean and second moment, hence also the variance. No method can recover the third moment at every population on this schedule.

## A gap as large as the whole distribution

[PanelPooling](../RatiSLTExamples/PanelPooling.lean) gives a single design with all three conclusions below. Set $A=n^n$, $N=nA^2$, $m=n$, $d=1/n$ and $s=1/A$, for $n\ge1$. Then $b=1/n$.

| Design | Calculation | What survives |
|---|---|---|
| One local bit through flips | $S=n$, so $Sb=1$ | Only constant continuous targets, even with feedback |
| Pool first, use the same flip links | $S=n$, $Nb^k=n^{2n+1-k}$ | Every continuous target, including the whole law |
| One local bit through marked erasures | $S=nA$, so $Sb^k=n^{n+1-k}$ | Every continuous target, including the whole law |

Here recovery of the law means weak convergence in probability. This example uses very large panels to separate what is possible in principle. It does not give a practical sample-size prescription.

## Why one bit can work

For a block of $s$ fair signs, let $Z$ be their sum and $v_s=\mathbb E|Z|$. Use the first sign to break a tie. [BatchVote](../RatiSLT/BatchVote.lean) proves $s/3\le v_s^2\le s$. The majority is centered under fair signs. Its first-order response is as large as that of any signed bit, since $|\mathbb E[Z f]|\le v_s$ and majority attains equality. [BatchLinearVote](../RatiSLT/BatchLinearVote.lean) bounds the error in this linear expansion by $sd^2$ when $sd^2\le1$.

For any $d\le u\le1/4$, [choose](../RatiSLT/BatchVoteSize.lean)

$$
s=\min(\lfloor m/k\rfloor,\lfloor u^2/d^2\rfloor).
$$

Use $k$ disjoint blocks of that size and ignore the rest. Send the sign of the product of their majority votes. With $a=(dv_s)^k$, [BatchVoteTable](../RatiSLT/BatchVoteTable.lean) proves

$$
a^2\ge \left(\frac{u^2}{6k}\right)^k b^k,\qquad
\left|\frac{2\Pr(\mathrm{yes})-1}{a}-M_k(\mu)\right|\le 4\cdot3^k u .
$$

First choose $u$ small enough for the desired bias. The [noisy estimation bound](../Rati/Learning/BinaryReadout.lean) then uses the divergence of $Sa^2$ to control the random error. [BinaryVector](../Rati/Learning/BinaryVector.lean) allocates link strength across a finite set of questions. The accuracy may increase arbitrarily slowly. These bounds prove a sharp consistency threshold, without claiming optimal constants for a given sample size.

## Why asking the next person more cleverly cannot fix a shortfall

Mix a small common share $\eta>0$ of neutral people into two populations. By continuity we can do this while keeping their target values different. Each one-person law $p,q$ now gives every possible record at least $\eta$ times its probability under the fair law $r$. Put $D_r(p,q)=\sum_w(p(w)-q(w))^2/r(w)$.

[BinaryContraction](../Rati/Learning/BinaryContraction.lean) bounds the affinity remaining after **any** randomized binary question through a link. [BinarySequential](../Rati/Learning/BinarySequential.lean) iterates the bound on every branch. For the final transcript laws $P,Q$ this gives

$$
\sum_y\sqrt{P(y)Q(y)}\ \ge\ \exp\big(-S D_r(p,q)/\eta^2\big).
$$

Consistent estimates of different answers force the left side to zero. When the populations agree below order $k$ and $md^2\le1/2$, [BatchDistance](../RatiSLT/BatchDistance.lean) gives $D_r(p,q)\le C(md^2)^k$. At stronger stages the [feedback packing bound](SLT_LINKS.md#why-feedback-cannot-remove-the-threshold) forces $S$ to grow for a nonconstant continuous target, since the range contains [infinitely many answers](../RatiSLT/PopulationRange.lean). The length requirement comes independently from the [raw-data obstruction](SLT_BATCH_MOMENTS.md#why-a-large-panel-cannot-replace-repeated-actions).

A joint sender can first estimate the answer from the raw panel, then [relay it](../Rati/Learning/BinaryRelay.lean) by sending a label for a nearby point in a finite net. That is why the two budgets separate.

## One question for everyone

A fixed collection of tests can assign different questions to different people. Requiring everyone to answer the same randomized question adds [exactly one condition](SLT_COMMON_QUESTION.md) to the local criterion. The target must factor through a single continuous population mean. [Variance](../RatiSLT/BatchVariance.lean) needs two groups, whereas the sum of the first two moments needs just [one carefully tuned coin](SLT_GATE.md#how-a-vanishing-amount-of-private-randomness-helps).

## Scope and checks

For any fixed positive number of preassigned questions, [the exact condition](SLT_DIMENSION.md) is that the decision factor through at most that many continuous population averages, in addition to the local criterion. The lower bound permits randomized questions that change every stage. The construction achieves uniform consistency.

[Feedback](SLT_FOLLOWUP.md) preserves this threshold even for varying list sizes when we count all possible questions. Counting only those used on a run gives a different result. Mean absolute deviation needs two successive questions but any preassignment needs a growing list.

The estimators may depend on the target, channel laws and schedule. These are existence theorems. They do not bound computation, the cost of specifying questions or the memory of a person processing their own actions. Different questions arise when [early informative actions are retained](SLT_ONE_BIT.md) or the population is known to come from a [countable list](SLT_POPULATION_LISTS.md).

Run `lake build RatiSLTExamples.PanelPooling` to check the examples and dependencies. `bash tools/check_slt.sh` includes these results in the combined axiom audit.
