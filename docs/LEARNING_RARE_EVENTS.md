# When the desired outcome can become rare

Suppose the next scientist wants a sample of independent yes-or-no readings. If the chance of a yes can approach zero, they can ask **whether a yes ever occurs**. This test can put a much higher price on the archive than a comparison of variances would suggest.

Here is the extreme example. An input has three possible symbols. Every pair of populations passes the quadratic comparison at rate 3. The actual price can be 100 inputs per requested output, or a million. In a closely related example every finite rate fails. We can tell these cases apart by comparing payoffs on just two populations at a time.

An important special case has a shorter answer. If each reading measures an independently drawn hidden bit using a fixed channel, and the target is a fresh stream of those bits, [two endpoint calculations](LEARNING_BINARY_RECOVERY.md) settle **all** sample schedules, including unbounded ratios.

## The full criterion

Use the [same notation and sampling rules](LEARNING_PAIR_CONVERSION.md#the-test). The paired rows $(P_x,U_x)$ are closed under common mixtures. Input alphabets are finite and the output is binary. Probabilities zero and one are allowed. We want the **joint** total variation error to go to zero uniformly over $x$. Suppose $N\to\infty$ and $r=\liminf M/N$ is finite, possibly zero.

For nonnegative stakes $a,b$, define

$$
G(P,Q;a,b)=\sum_i(aP_i-bQ_i)_+.
$$

If accepting earns $a$ in one population and loses $b$ in the other, including their prior weights in the stakes, this is the [maximum gain](../Rati/Learning/WeightedPairs.lean) over declining. Accept on each symbol with positive contribution.

[`pair_iff`](../Rati/Learning/WeightedPairs.lean) gives two tests. Together they are **necessary and sufficient**.

1. For all $x,y$, compare triangular discriminations
   $$
   \Delta(U_x,U_y)\le r\,\Delta(P_x,P_y),\qquad
   \Delta(P,Q)=\sum_{i:P_i+Q_i>0}\frac{(P_i-Q_i)^2}{P_i+Q_i}.
   $$
2. For each output $j$ with $\inf_x U_x(j)=0$, check all $x,y$ and all $a,b\ge0$
   $$
   aU_x(j)-bU_y(j)\le r\,G(P_x,P_y;a,b).
   $$

The second test compares the payoff of accepting exactly when $j$ appears with the best acceptance rule on an input. Equal stakes alone would discard some of the information.

There is a simpler [equivalent formulation](../Rati/Learning/BoundaryCriterion.lean) of the second test. Find a table $f_j$ with

$$
0\le f_j(i)\le r,\qquad \mathbb E_{P_x} f_j=U_x(j)\quad\text{for every }x.
$$

If the model is the convex hull of finitely many paired rows, these are linear constraints on the generating rows. Each outcome can use its own table.

* **Neither outcome can be arbitrarily rare.** Only the first test remains. The [adaptive construction](LEARNING_PAIR_CONVERSION.md) attains the quadratic bound even without one uniformly efficient table.
* **Both outcomes can be arbitrarily rare**, possibly in different populations. Only the second test is needed. In the [proof](../Rati/Learning/BothOutcomes.lean), the two optimal quadratic prediction scores have opposite signs. Combining the tables with these signs gives a nonpositive cross term. The quadratic bound follows even if the two tables do not add up to a constant.
* **At least one outcome can be arbitrarily rare and $M=N$.** Vanishing error is possible exactly when a single input can produce one output with **zero** error at all populations. The table for one rare outcome already assigns a probability of generating it to every input.

## Why a table is necessary

Consider any simulator with error $\epsilon$ using $m$ inputs to produce $n>0$ outputs. Set a test to one if the symbol $j$ appears at least once. Pick a background $z$ in which $j$ is very rare. Independently substitute a draw from population $x$ into each input with probability $s$. This population is in the family by the mixture assumption.

For each position, give that position input $i$ and fill all other positions from $z$. Compute the probability the test fires. Sum over the $m$ positions and divide by $n$ to get $f(i)\in[0,m/n]$. This table works simultaneously for every choice of $x$.

The [contribution of one substitution](../Rati/Learning/SingleArrival.lean) accounts for the test up to the probability of firing on the background and an error at most $(ms)^2$. The target probability of at least one occurrence at success rate $p$ is $1-(1-p)^n$, between $np-(np)^2$ and $np$. Together they give the [finite bound](../Rati/Learning/RareTest.lean)

$$
ns\,|\mathbb E_{P_x}f-U_x(j)|
\le 2(\epsilon+nU_z(j))+(ms)^2+(ns)^2.
$$

Take $s=w/n$. Along a subsequence approaching the lower limiting rate, make both $\epsilon$ and $nU_z(j)$ smaller than $w^2$. The error in the mean tends to zero with $w$. The input alphabet is finite, so [compactness](../Rati/Learning/BoundaryScore.lean) gives an exact table at rate $r$. The argument for each rare outcome holds for **any finite target alphabet**.

A bounded table immediately implies the payoff test. In the other direction, allow all nonnegative multiples of the paired rows $(P_x,U_x(j))$. Their differences form a linear space. The test bounds the label difference by $r$ times the sum of positive parts of the input difference. [Extend this linear functional](../Rati/Math/PositiveExtension.lean) with the same bound. Testing it on a coordinate vector and its negative forces each coefficient into $[0,r]$. This uses the same [extension argument](../Rati/Math/QuadraticExtension.lean) as the quadratic calculation, with a different bound on the functional.

## How to generate a rare outcome

Let $t=U_x(j)$ be small, and suppose $r>0$. Given a reading $i$, return a success with probability $f_j(i)/r$. This makes a coin of probability $t/r$. Choose an integer $b\ge r$. Use an independent mask with retention $r/b$ and fill skipped positions with failures. This [supplies](../Rati/Learning/RareSupply.lean) about $bn$ trials with success probability $t/b$ from about $rn$ inputs.

Keep the number of successes and put them uniformly into $n$ slots, using a default string on overflow. For $n$ divisible by four, the [error on the whole output](../Rati/Learning/RareCounts.lean) is at most $8t$. There is no $n$ in this bound. The proof compares one genuine trial with a group of $b$ small trials of the same total mean. Their first-order terms agree. Use one half of the sample to smooth tests on the other. Two independent binomial averages bound the [second finite difference](../Rati/Learning/CountDifferences.lean) by the reciprocal of a variance. This controls all replacements, even as $t$ approaches zero.

To cover every state, [a short pilot](../Rati/Learning/RegionPilot.lean) chooses between rare heads, rare tails and the interior. For tolerance $\epsilon$, fix a small $d>0$. The interior procedure covers probabilities from $d$ to $1-d$. Each rare procedure works up to $3d$. Switch at $2d$ and $1-2d$. An estimation error of at most $d$ always selects a valid procedure. For a cell bounded away from zero, choose $3d$ below its lower bound.

The pilot, thinning and rounding must all fit the budget, even at equality. To [extend an input sample](../Rati/Learning/SampleExtension.lean) of length $m$ by $k$ positions, keep the original sample and draw the suffix from its empirical histogram. The **joint** error is at most $\sqrt{k|A|/(2m)}$ on input alphabet $A$. This handles any missing fraction tending to zero without a minimum cell probability.

## How much the extra condition can cost

Take a real number $c$. Our three-symbol instrument and desired coin have laws

$$
P=(a,b,1-a-b),\qquad t=a+cb,\qquad
0\le b,\quad 2(1+c^2)b\le a\le1/4.
$$

The narrow range for $b$ ensures the score $(1,c,0)$ has second moment $a+c^2b$ at most both $2t$ and $1-t$. Its mean is $t$. The [quadratic test](../Rati/Learning/AbundantInput.lean) therefore passes at rate 3 for **every** $c$, by using this score for heads and reversing the difference for tails.

But heads can be impossible. The states $(0,0)$, $(1/4,0)$ and $(1/4,1/(8(1+c^2)))$ force the score to be exactly $(1,c,0)$. [RarePrice](../Rati/Learning/RarePrice.lean) proves the following.

* For $c\ge3$ the sharp rate is **$c$**. The tails probability stays bounded away from zero, and the displayed score is admissible for heads at that rate.
* For $c<0$ simulation is possible exactly when **$M/N\to\infty$**, however slowly. A negative coefficient rules out every bounded subsequence of input ratios.

Why does a diverging ratio suffice here? Whenever a finite quadratic ratio $R$ holds, fit an input row approximately minimizing discrimination from the empirical histogram, then draw the whole output from the corresponding target row. [The error bound](../Rati/Learning/AbundantInput.lean) is $\sqrt{NR(4|A|+2)/M}$. It works for any finite target alphabet and needs no mixture assumption. When no finite quadratic bound exists, even a diverging ratio can fail. For [the parity gate](PARITY_DISAGREEMENTS.md), making a sample of disagreement indicators requires and is possible exactly when $M/N^2\to\infty$. The general classification of superlinear requirements is open.

```sh
lake build Rati.Learning.BothOutcomes Rati.Learning.RarePrice
lake build examples.Condensation examples.CondensationAudit
```
