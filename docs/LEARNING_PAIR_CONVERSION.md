# When can one instrument stand in for another?

We have independent observations from a finite instrument. A new user wants the data they would have collected from a second instrument. Their statistical procedure may be unknown to us. Can we give them an entire sample, including the right amount of sampling noise?

For a binary target that stays away from certainty, **compare every pair of populations, one reading at a time**. This gives the exact number of input readings per requested output in the limit. The test covers arbitrary randomized procedures. In some examples it pays to use a pilot to learn which numerical score to assign each reading.

## The test

Write $P_x$ for the input law in state $x$ and $U_x$ for a coin with probability $t_x$ of heads. We require the paired rows to be closed under mixing. For every $x,y$ and $\lambda\in[0,1]$ there is a state with laws

$$
((1-\lambda)P_x+\lambda P_y,\ (1-\lambda)U_x+\lambda U_y).
$$

There is no topology on the nonempty set of states. The input alphabet is finite. An outcome may have probability zero in some states. Assume $t_x(1-t_x)\ge v>0$ uniformly. Put

$$
\Delta(P,Q)=\sum_j\frac{(P_j-Q_j)^2}{P_j+Q_j},
$$

taking $0/0=0$. Let $M$ be the number of inputs and $N$ the number of requested outputs, with $N\to\infty$. The error is total variation of the **whole ordered sample**, worst case over $x$. One randomized procedure works for all $x$ at each sample size.

If $M/N\to r$ for a finite $r\ge0$, [`coin_iff`](../Rati/Learning/CoinCriterion.lean) gives

$$
\text{vanishing simulation error}\quad\Longleftrightarrow\quad
\Delta(U_x,U_y)\le r\,\Delta(P_x,P_y)\qquad\text{for all }x,y.
$$

For irregular counts, [`exchange_iff`](../Rati/Learning/ConversionRange.lean) says exactly that **some finite** $r\ge0$ passes this test and $\liminf M/N\ge r$. This includes equality. A finite rate exists precisely when $P_x=P_y$ always implies $t_x=t_y$. If all means agree, generate the desired sample from scratch. Otherwise take the supremum of the ratios over pairs with different input laws, after checking the identical rows.

The [necessary inequality](PARITY_STREAM.md#a-test-that-works-on-other-instruments) holds for **any finite target** on a joint mixture family. The proof there moves both populations towards their midpoint. The sufficiency proof here uses the binary target and its lower variance bound.

**If a cell can become arbitrarily rare**, add [a second payoff test on pairs](LEARNING_RARE_EVENTS.md). This gives a complete criterion for any binary target at a finite lower limiting rate. With three input symbols the quadratic test alone can price the stream at 3 when the true cost is a million.

## A case where learning the score helps

Let $-1/4\le x\le1/4$. Half the readings are marked blanks. Conditional on a reading arriving, it is a coin with probability $1/2+x/2$. We want coins of probability $1/2+x$. This gives three input probabilities

$$
P_x=(1/2,\ 1/4+x/4,\ 1/4-x/4).
$$

For $x\ne y$ the ratio of the two discriminations is

$$
\frac{2(4-(x+y)^2)}{1-(x+y)^2}.
$$

It approaches **10** as both biases approach the same endpoint. Thus $10n$ readings suffice for $n$ outputs, while every strictly smaller limiting ratio fails.

Why is this hard to see with a fixed score? To get the right mean for every $x$, one must assign the three readings the values $(u,3-u,-1-u)$. The variance averaged over the two endpoints is

$$
\frac{31}{16}+(u-1/2)^2.
$$

The target variance there is $3/16$. The best uniform variance ratio for a single such score is therefore at least **$31/3$**. Taking $u=1/2$ attains it. The variance at $x$ is then $2-x^2$. For a particular $x$ we can do better by setting $u=1/2+x$, the mean on the blank. A short independent pilot can select a nearly optimal $u$. Whatever it selects, the table used on the remaining sample still has exactly the right mean.

[AdaptiveCoinExample](../Rati/Learning/AdaptiveCoinExample.lean) proves the two sharp numbers and [the checked example](../examples/Condensation.lean) compares them. The restriction on the second number matters. It prices a particular uniform variance certificate for one reading. The lower bound of 10 applies to all simulators.

## How to get a score without guessing one

1. **Compare nearby mixtures.** Choose a population $z$ giving positive mass to every possible input. Moving from $z$ a small distance in the directions of $x$ and $y$, then dividing by the square of that distance, gives the [local constraint](../Rati/Learning/LocalQuadratic.lean)
   $$
   (t_x-t_y)^2\le r\,t_z(1-t_z)\sum_j\frac{(P_x(j)-P_y(j))^2}{P_z(j)}.
   $$
2. **Find one table for that background.** The nonnegative multiples of differences of paired rows form a linear space by convexity. The inequality bounds the linear functional that reads off the mean difference. [Extend that functional](../Rati/Math/QuadraticExtension.lean) with the same weighted norm bound. Its coefficients form a score. [Add a constant](../Rati/Learning/CoinScore.lean) so its mean is $t_x$ in **every** state. Its variance at $z$ is at most $r\,t_z(1-t_z)$.
3. **Control rare inputs.** Mix a little of a fixed covering population into each possible background before doing that construction. Each score is then [uniformly bounded](../Rati/Learning/UniformCoinScores.lean), and the variance at the original background meets the bound with arbitrarily small additive slack.
4. **Select from data.** Use a [pilot](../Rati/Learning/PilotScore.lean) to approximately minimize empirical second moment over these scores. The total variation error of a finite histogram controls all those second moments at once. Every candidate has the same mean. Apply the chosen score to a fresh group of readings. With a sufficiently large group the [cost of the pilot per observation](../Rati/Learning/AdaptiveBlock.lean) becomes arbitrarily small.
5. **Manufacture the sample.** Use each such group as one input to the [count construction](LEARNING_COIN_CONVERSION.md). It can absorb a small variance excess. This is why a supply approaching the optimal rate from slightly below can still suffice. The proof works with finite randomized rules and uniform bounds on tests. It gives no practical sample size at which the limiting cost is already accurate.

## Choosing which record to store

For a known family of changes to the population, this turns a question about **all later tests on a growing sample** into inequalities on pairs of single-record laws. A designer can impose those inequalities while minimizing the original storage charge. The [two tied parity codes](PARITY_STREAM.md) show why this extra condition matters. If the original private files are unavailable, the more informative shared code can be worth hundreds of the other one to a scientist studying the noise.

The test covers independent copies of a fixed instrument. A group of observations encoded together can be one reading if the resulting paired laws obey the mixture condition. A mixture of whole groups and a group of independent draws from a mixture can have very different laws.

```sh
lake build Rati.Learning.ConversionRange Rati.Learning.AdaptiveCoinExample
lake build examples.Condensation examples.CondensationAudit
```
