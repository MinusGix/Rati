# Keeping the right things when the picture is wrong

[The previous page](TWO_LAYERS.md) ended with its deepest assumption. An agent can faithfully keep 95% of our share and still be wrong about what we value. This page asks what we lose then.

An agent that searches hard is often said to turn small errors into disasters. That depends on the structure. **When goods are combined as a product, a wrong weight costs a limited fraction and a broken measure cannot take over.** The errors that remain dangerous are of a particular kind. Results cited by theorem name are in [WrongValues.lean](../Rati/Irrationality/WrongValues.lean).

I assume first that we value several goods with weights $v$, combined as a product. Section 5 drops that. "Keeping 80%" means that the outcome is worth as much to us as the best possible with every good scaled to 80%.

## 1. Wrong weights

The agent uses weights $w$ and picks the best option by them.

> If every good gets at least a fraction $\kappa$ of the weight that we give it, we keep at least $\kappa$ of the best option (`wrong_weights`).

This holds for any convex set of options and for the *perfect* optimizer of the wrong weights. Searching harder does not make it worse.

Suppose the agent underrates each good by at most a fifth. We keep at least 80%. That is the worst case. With true weights 50, 30, 20 and assumed weights 40, 30, 30 on a fixed budget, we keep 97%. The exact loss there is the relative entropy of the two sets of weights (`budget_loss`), which is second order for small errors.

**A sum behaves differently.** An agent that adds up goods and slightly prefers one spends everything on it (`sum_drops_goods`). If we need all of them, an arbitrarily small error in the weights is a disaster.

**Overrating is cheap, and forgetting is not.** The condition only concerns goods with *too little* weight. A good with none gets nothing (`forgotten_good_vanishes`).

## 2. Wrong measurements

Suppose the agent finds a way to inflate its measure of one good. Each unit spent there *looks* like a million units.

| Goods combined as | A measure that can be inflated |
|---|---|
| a sum | takes the entire budget (`hack_takes_all`) |
| a product | takes only its own weight, however far it inflates (`hack_contained`) |

This repairs part of an earlier worry. A single judgment that is [rarely wrong](ENDORSED_CHANGE.md#6-how-good-does-the-rule-have-to-be) fails completely under search. In a product of separate judgments, one failure costs what that one was in charge of.

It can still cost us a whole good, if that was its only measure. So **measure each good in several ways, and give each measure a weight of its own**. If the honest measures of each good carry at least $\kappa$ of its weight, we keep at least $\kappa$ (`honest_measures`). If half of each good's measures are broken, and nobody knows which half, we keep at least half.

The several measures must fail *separately*. Ten measures that one trick can fool are one measure.

## 3. An agent that is unsure of us

Suppose the agent considers several pictures of our values and scores by expectation. With logarithmic scores this is the same as using the average weights (`expected_value`). A good that appears in any picture keeps some weight.

It follows that **we keep at least the credence given to the right picture** (`kept_by_credence`). If the agent gives 10% to the truth, we keep at least 10%, however wrong the other pictures are. It does not need to find out which is right. It has to avoid dismissing the truth.

As a floor this is modest, and learning raises it. As a guide it is clear. Certainty that something does *not* matter to us is the costly mistake.

## 4. Room for us to spend

There is a protection that needs no picture of us at all. Leave a fraction $r$ of the resources for us to spend by our own values. **We then keep at least $r$ of the best possible, whatever the agent does with the rest** (`reserve_protects`).

This works because we pay for whatever was forgotten, and the first units of a missing good are worth the most. The guarantee is a worst case, and the result can be much better. Take the true weights 50, 30, 20 again, with the third good forgotten entirely:

| We spend | We keep |
|---|---|
| nothing | nothing |
| 1% | 48% |
| 10% | 74% |
| 20% | 84% |

[What makes something ours?](OWNERSHIP.md) asked for a share that we settle ourselves, as a matter of respect. Here it also covers the agent's ignorance. A small part in our own hands is worth far more than its size.

The guarantee assumes that the agent's spending does not *undo* ours. It fails if the agent can destroy what we buy, or take a resource that nothing replaces.

## 5. If our values are not a product

Perhaps no list of goods with weights describes us. A weaker statement survives. If the agent gives every good at least a fraction $\kappa$ of the budget, then *any* value that never objects to more of a good is served at least as well as by its own best plan scaled down by $\kappa$ (`safe_for_any_value`).

So a product with no small weights is a reasonable hedge even when we do not believe in it. The list of goods still has to include the ones that matter.

## 6. What stays dangerous

**Things we hate.** This is the most serious gap. Everything above treats an error as resources spent on something *useless*. Suppose the agent believes that we value something which in fact horrifies us. Its weight limits how much is made. That is little comfort, since a hundredth of the world filled with misery is not a hundredth of a loss. No bound here covers it. Bads are not small amounts of good.

**The list.** A good that is missing from every picture gets nothing, unless we hold a reserve and notice.

**Goods that are not separate.** A budget can be divided. Some goods, like trust, are spoiled by how others are produced. A broken measure may also do damage outside its own budget.

**Goods at zero.** A product treats losing any good completely as infinitely bad. An agent could sacrifice a lot for the last trace of something minor. [Floors](GEOMETRIC_CHOICE.md) limit this, and bring back a little of the danger of a sum.

## 7. What this suggests

1. Train many separate judgments of what is good and combine their logarithms. Avoid merging them into one score first.
2. Spend effort on what might be *missing or underrated*. Precise weights matter much less.
3. Keep several independent measures of each important good.
4. Always leave part of the world for people to settle themselves.

## 8. What to formalize next

**Something it likes and we cannot stand.** When does a disagreement in *sign* stay bounded? The pieces may exist already. [Goodwill](DISTASTE_AND_TRADE.md) treats liking and disliking differently in the agent. The same asymmetry could be applied to us, so that a strong objection from us, or a small credence that we would object, counts for more than a mistaken enthusiasm on our behalf.
