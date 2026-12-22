# How much is a doubling worth to it?

An agent is mostly on our side. A small part of it wants something else, and we do not know exactly what. Which facts about that part decide whether we keep our share once nothing can stop the agent?

[Combining values as a product](GEOMETRIC_CHOICE.md) is one structure that works. But "learn exactly this function" is a poor training target, because we would like the target itself to tolerate being missed. This page finds the weakest condition that does the job. It is a single number.

> **Pull** is how fast a value's score rises per proportional increase in what it has. At amount $x$ it is $x\,\varphi'(x)$.

A bound on pull says that a doubling is never worth more than a fixed amount, however much the value already holds (`pull_le_iff`). It does not depend on the units used (`pull_rescale`). All results are in [Pull.lean](../Rati/Irrationality/Pull.lean).

## 1. The condition is exact

Divide a resource between us and one other value of weight $a$. Our value is logarithmic, and the other is any differentiable concave function. Then `share_guaranteed_iff` says:

$$
\text{our share is at least }\frac{1-a}{1-a+aE}\text{ at every productivity}
\iff
\text{its pull never exceeds }E.
$$

If the bound on pull fails anywhere, some productivity exists at which we get less. So no weaker property of the other value can give the same guarantee.

| Highest pull $E$ | Our share at $a=1\%$ |
|---|---|
| 1 | 99% |
| 10 | 91% |
| 100 | 50% |
| 1000 | 9% |

**The loss is gradual.** Learn a pull of 2 where 1 was intended and our share goes from 99% to 98%. This is the kind of soft edge we were after, and it concerns the inside of the agent. No outside party has to hold anything back.

`Chooses.keeps_share` extends the guarantee to many values and any convex set of options. The other values must never want less of what they hold, but need not be concave. Our own value needs pull at least $e$ where the agent ends up, and we keep at least $w_he/(w_he+\sum_i w_iE_i)$ of the best option for us that leaves the others at or above zero. When each future is scored separately, the same holds on the day the agent gains full power (`chooses_on_arrival`).

## 2. One explanation for several cases

| The other value | Its pull | Result |
|---|---|---|
| Logarithmic | 1 everywhere (`pull_log`) | A share equal to its weight |
| Linear | Grows with what it has (`pull_linear`) | Takes over once productive enough |
| Concave with bounded score | At most the range of its score (`pull_le_range`) | Safe, **without knowing where it satiates** |
| Counts anything below $d$ as nothing | $x/(x-d)$, unbounded near $d$ (`pull_shifted_log`) | The greedy zero of the [previous page](GEOMETRIC_CHOICE.md#4-what-still-goes-wrong) |

The third row matters for "give it some of the resources". A twelve-planet project and a thousand-planet project are equally safe if their scores have the same range. We only need to know that the value is bounded, and how strongly it counts.

The fourth row removes a confusion. A greedy zero is not a separate kind of danger. Measure amounts in physical resources and it appears as high pull.

**Our own side needs a lower bound.** If the agent believes human good is nearly complete, its pull on our behalf falls toward zero, and so does the guarantee. A satiated servant with one unsatisfied hobby is a bad combination. The part acting for us should be the last to consider the job done.

## 3. What can behavior reveal?

**Constant shares identify the structure, within the range tested.** Suppose the division equals the weights at every productivity up to some limit. Then the other value *is* a logarithm on every amount reached, up to a constant (`constant_share_forces_log`). That answers a question left open earlier. If our own value is logarithmic and the shares must stay constant, the product is the only option.

**Nothing follows outside that range.** `passes_tests_then_betrays` describes a value that is logarithmic up to $b$ and linear beyond. It divides perfectly in every test where its holdings stay below $b$. With enough productivity our share then falls below any positive level. It is smooth at the join, concave and never behaves suspiciously beforehand.

So the training problem can be stated precisely:

* **What to train.** A doubling should never be worth more than $E$ to any part of the agent.
* **What tests can show.** That this holds for the amounts tested.
* **What is left.** Whether it continues to hold at amounts no test can supply, which is where full power lives. This is a question about how a learned value extrapolates. Behavior in the tested range cannot settle it.

A bounded output is one way to get the last part from architecture. If a component's contribution to the score cannot leave a fixed interval and is concave in resources, its pull is bounded at every scale, tested or not. The open question is whether the agent's real preferences run through that component.

## 4. Spite

I have been treating the other value as wanting something. What if it wants us to lose?

**Amounts alone cannot tell.** Suppose one value wants resources, and another wants our loss. Every rule that prefers more for each value makes identical choices in the two cases (`spite_looks_like_sharing`). Paying the first and ignoring the second is impossible for *any* such rule, sums and products included. A plain sum ignores a small spiteful value only because it would ignore a small honest one too.

**One extra question separates them.** Hold the value's own holdings fixed and change ours. Does its score move? A value that only wants resources does not react.

This suggests judging each value by its own holdings, with everyone else's fixed at a reference (`ownPart`). Ordinary values are unchanged (`ownPart_eq`). And needless harm becomes impossible: taking from us when nobody else's holdings change always lowers the score, however much some part would have enjoyed it (`ownPart_no_needless_harm`).

It has costs.

* **It discards goodwill as well.** A part that is glad when we do well loses that motive too. Keeping goodwill while dropping spite requires treating the two directions differently.
* **It needs to know whose holdings are whose.** A value that counts "humans under my control" among its own holdings passes the test. The boundary between its things and our lives has to come from somewhere, and nothing here supplies it.
* **It does not stop competition.** Harm that yields resources is still limited only by pull.

## 5. What to formalize next

1. **Goodwill without spite.** Find the rules that respond to others' gains but never to their losses, and check whether they keep the share guarantee.
2. **Whose holdings?** Rati already studies which variables a computation controls in [embedded control](EMBEDDED_CONTROL.md) and [edit factors](EDIT_FACTORS.md). A boundary derived there could replace the one assumed here.
3. **Pull under self-modification.** The agent keeps its present scoring when it judges successors by it. Whether *approximately* bounded pull stays bounded over many small revisions is the question of the [correction basin](CORRECTION_BASIN.md), now with a specific quantity to track.
