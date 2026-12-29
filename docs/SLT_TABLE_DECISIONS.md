# Which decisions should we save a bit for?

One new person arrives each date. Ask one question about their two actions, keep the noiseless answer and its date, and discard both actions. The researcher will learn the task later.

Consider two possible tasks.

* **Predict a sign.** Predict $-1$ or $+1$ for the next person's trait $X$ under squared loss. An informed predictor uses the sign of $M_1=\mathbb E X$.
* **Avoid one bad choice.** There are $b\ge2$ options. Option $a\in\{0,\ldots,b-1\}$ incurs loss $\max(0,1-2|bM_2-a|)$ where $M_2=\mathbb E X^2$. At most one option has positive loss. Any other option is optimal. This task has ties even far from a decision boundary when $b\ge3$.

Each trait is drawn independently from the same unknown law on $[-1,1]$. Conditional on the trait the two signs are independent with mean $\tanh(d_i X)$. Set $d_i=(i+1)^{-\alpha}$ with $\alpha>0$. At **$\alpha=1/4$**, [TableDecisions](../RatiSLTExamples/TableDecisions.lean) proves the following table for every $b\ge2$. A yes means vanishing worst-case expected regret. Each task can use its own decoder.

| Question repeated every date | Predict a sign | Avoid one bad choice | Predict if a positive prediction costs 1% more |
| --- | --- | --- | --- |
| Was the first sign positive? | Yes | No | No |
| Did the signs agree? | No | Yes | No |
| Were both positive? | Yes | Yes | Yes |

If the receiver only sees today's replies, [the least number of questions](SLT_PRICE_QUESTIONS.md) increases from one to two as soon as two distinct prices are possible. In that setting a specified unequal price requires a common randomized question whose probabilities change with the mismatch, or multiple questions.

## Two jobs for the price of a small asymmetry

Multiply the squared loss of a positive prediction by a known $c>0$. The advantage of a positive prediction becomes

$$
 G_c=2(1+c)M_1-(c-1)(1+M_2).
$$

Even the smallest fixed change from $c=1$ introduces the second moment. For a [fixed randomized table](SLT_RETAINED_BITS.md#which-fixed-questions-work) write $A$ for its linear coefficient and $B$ for its quadratic coefficient.

| Task | Exact condition |
| --- | --- |
| Equal-cost sign prediction | $A\ne0$ and $\alpha\le1/2$ |
| Avoid one bad choice | $B\ne0$ and $\alpha\le1/4$ |
| Prediction at one fixed $c\ne1$ | $A B\ne0$ and $\alpha\le1/4$ |

This makes three requirements equivalent for this archive.

1. Be able to do both original tasks.
2. Be able to predict at one particular unequal cost.
3. Be able to predict at every fixed positive cost, given the cost at decoding time.

Precisely four deterministic tables meet them when $\alpha\le1/4$. Select the word $++$ or $--$, or take the complement of either test. The claim concerns each fixed cost. It gives no uniform finite-horizon guarantee across all prices. The [price of missing the second moment](SLT_PREDICTION.md) can be small even when it is positive.

For the exclusion claim, if $M_2$ is known the loss of every choice is known. Otherwise all available orders are odd. Take $b$ symmetric populations with $M_2=a/b$, one for each option $a$. They agree on all odd moments and each rules out its own option. Every smaller list of populations admits a safe option before seeing any data. For the full group, learning an optimal choice fails.

## How far does this extend?

Allow any numbers of new people and actions, any vanishing eventually positive mismatch and any known finite-output binary-input links. Count only the bit sent per person. Keep the replies. A local survey can use all earlier replies to design the next question. The [moment criterion](SLT_RETAINED_BITS.md#arbitrary-panel-sizes-record-lengths-and-links) specifies which orders these links make accessible.

Group populations by equality of the accessible moments. For a finite nonempty menu and continuous nonnegative loss the following are equivalent.

* Every group admits one choice with zero loss at every member.
* Some local survey, with full feedback, has expected loss tending to zero at every population.
* A deterministic schedule of common questions, one per date, has expected loss tending to zero uniformly.

The [same schedule](../RatiSLT/RetainedActions.lean) works for every menu, prior and loss for which the task is possible. Only the decoder changes. With noiseless channels this matches keeping every raw action. With exactly two actions, [one fixed gate](../RatiSLT/TwoReportActions.lean) works for all attainable tasks, even over noisy channels. For a different fixed table, use only the accessible orders its coefficients can see.

For a **specified prior** and bounded measurable loss, require a common zero-loss choice per group after removing one measurable null set. Failure implies a positive Bayes loss floor across **every horizon and every local policy**, even when the policy is tailored to the prior. When the global test fails for a continuous loss, there is both a witness prior supported on at most as many populations as options and a witness prior with no atoms.

For [affine expected payoffs](SLT_ACTIONS.md#expected-utility-has-a-stronger-criterion), use regret as loss. Call an action essential if somewhere it wins strictly after merging actions with identical payoffs everywhere. Exactly the payoff differences between essential actions must be estimable. For polynomial payoffs keep each positive degree whose coefficient differs across two such actions. The [polynomial criterion](../RatiSLT/PooledPolynomial.lean) applies to raw records, scheduled bits and arbitrary fixed two-action questions.

## Why ties require more than a pair test

Each pair in a group has some overlap in its observations at all horizons. That alone does little for three truths with different pairs of tied optimizers. The stronger statement is [uniform absolute continuity](../Rati/Learning/BinaryTransfer.lean). An event whose probability tends to zero at one member of a group must become rare at every other member, along any sequence of horizons and local feedback policies.

To see why, [implement the survey](../Rati/Learning/BinaryImplementation.lean) as one channel from the whole raw history. Splice two laws together at a fixed date. The finite initial part costs at most a constant likelihood ratio on the raw records, which the channel preserves as an upper bound. In the tail the link-weighted information series is summable, so moving the cutoff farther out makes the transcript error arbitrarily small. The received replies may have impossible words.

Consequently every action that incurs positive loss somewhere in a group must become rare everywhere in the group. A finite menu cannot lose all its actions. In the other direction compactness gives finitely many moments and an accuracy sufficient to choose a near-optimal action. [ArchiveActions](../RatiSLT/ArchiveActions.lean) packages both directions.

```sh
lake build RatiSLT.RetainedActions RatiSLT.TwoReportActions RatiSLTExamples.TableDecisions
```
