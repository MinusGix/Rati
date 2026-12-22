# The parts of a fair bargain

*Running page for the bargaining thread. Status: the opening bet.*

## One cake

Ann must hand a cake to Bea or to Cal. She does not care which. Money can change hands. Who ends up with what?

Ask for three things:

1. **No waste.** The payoffs add up to one cake.
2. **Security.** Nobody gets less than they can make sure of alone.
3. **Boundaries do not matter.** If two people act as one, the pair gets what the two got before, and the third person is unaffected.

These cannot all hold. Ann and Bea together can make sure of the cake, so by (2) and (3) they get at least 1 between them. The same goes for Ann and Cal. Bea and Cal together get the cake whatever Ann does, so they get at least 1 too. Add the three: everyone has been counted twice, so twice the total is at least 3. But the total is 1.

Nothing here depends on how much weight anyone was given beforehand. The same example sits inside every world where somebody has one real choice (`one_cake`). The failures of (2) and (3) add up to at least a third of the cake (`one_cake_error`).

**Boundaries matter because power does not add up.** A team can secure more than its members can separately. A rule that respects what people can enforce must therefore care who counts as one.

## The bet

Five parts:

| Part | Question | Exact form |
|---|---|---|
| **Boundary** | Who counts as one party? | Which mergers must leave payoffs unchanged |
| **Baseline** | What do we fall back on? | A lottery over outcomes, the same for everyone |
| **Shares** | Who gets the gain over it? | An amount that adds up when parties merge |
| **Guarantee** | What can nobody be pushed below? | The baseline, or what they can enforce alone |
| **Response** | How far do wants move the result? | Change in payoff per unit of cost of changing |

A threat is not a sixth part. It is a way of moving the baseline or the guarantee.

**Why cut here.** Boundary-freedom alone produces the next two parts. Suppose boundaries do not matter, and a party with no levers never falls below its worst outcome. Then for each total of wants and weights there is one public lottery, and every party receives (`common_baseline`)

> its expected utility under that lottery **+** a share that sees only its levers and weight.

We did not assume a baseline or shares. Rules of this form exist: start from a public outcome and divide the gain by weight (`baselineRule`). They waste nothing and leave nobody below the baseline.

**What would show the cut is wrong**

* A natural weakening of boundary-freedom, such as mergers only when both sides agree, that is compatible with security.
* No counterpart of `common_baseline` when utility cannot be paid across. Garrabrant's setting is of that kind, so the bet needs one.
* A useful rule whose behaviour the five parts do not describe.

## The hub's hypotheses

| Hypothesis | Verdict |
|---|---|
| 1. ROSE is strong on threats and weak on identity; geometric weights the reverse | **Right, and forced.** ROSE is secure, so it must fail on boundaries. |
| 2. The good properties conflict unless shares come from outside | **Outside shares are not enough.** Security has to go, or boundaries must be declared. |
| 3. ROSE with geometric weights on the orders gains invariance | **False for every weighting of the orders.** |
| 4. There is an exact trade-off for paying for change | **Plausible and simple**, below. |

**On 2.** With an outside baseline *and* outside shares, threats that do not raise the best total change nothing. Appetite still pays. Let a thing be worth 1 to me and 2 to you, with equal weights and a baseline of nothing. You get 1. Come to want it at 1.01 and you get the thing for about 0.5, which is worth 1.5 by your old values.

**On 3.** Every weighting of ROSE's orders is efficient and secure (`weightedRoseVal_pareto`, `weightedRoseVal_ge_maximin`), so the cake rules it out. In the existing example, splitting Alice into an active and a passive half moves Bob from 5 to 35/6. Drawing the order in proportion to weight gives him 15/2, and the reverse draw 25/6.

**On 4.** With one resource, let $s(\theta)$ be the share of someone with appetite $\theta$, and $c$ the cost of changing appetite. Changing never pays exactly when $s(\theta')-s(\theta)\le c(\theta,\theta')$ for all pairs. The response is limited by the cheapest *route*. If small steps are disproportionately cheap, nothing responsive survives, which is [drift is free](../SELF_CHANGE.md#2-small-tolerances-add-up-to-anything) again. Under Nash's rule, doubling an appetite gains at most $3-2\sqrt2\approx17\%$ of the resource.

## A correction to our own notes

Splitting was described as repaired by keeping a lineage together in ROSE's orders. **That works on the examples proved, not in general.** In the friction game, players 1 and 2 kept together get 8. Actually merged, they get 10. In 400 random three-player games with small integer payoffs, the two disagreed in 196.

The dependable repair is to merge first, bargain between lineages, and divide inside each afterwards.

## What the geometric rationality posts say about boundaries

The sequence makes two claims that pull apart.

* *[Tyranny of the Epistemic Majority](https://www.lesswrong.com/posts/o3RLHYviTE4zMb9T9)*: under proportional representation, "it does not matter where you draw the boundaries".
* *[Respecting your Local Preferences](https://www.lesswrong.com/posts/5KHz6AMvMbqq8bunq)*: replacing one part of weight 1/3 by five parts of weight 1/15 fixes the answer. So the boundary mattered.

Both are right about their own cases. Two Kelly bettors at even odds bet, on net, what one bettor with their pooled wealth and wealth-weighted belief would (−60 and −60 in the post's example). With square-root utility the figures are −59 and −110. There, what is divided is money, and money adds. In the second post what is divided is a *want*. Splitting a sum of wants into separate factors changes the problem: the time spent on the project goes from (0, 0, 1, 1, 1) to (0, 1/2, 2/3, 3/4, 4/5).

*[Geometric Exploration](https://www.lesswrong.com/posts/rc5ZKGjXTHs7wPjop)* names the missing part. An arithmetic cluster is a place where we say "There is one person there", and where to draw it "depends on context". The sequence also leaves the source of the zero points open, with the hint that "maybe we can use something like understanding boundaries" to find them. In the terms above, **it supplies shares, and leaves boundary and baseline to us.**

## Where each claim stands

**Proved** in [Splitting.lean](../../Rati/Bargaining/Splitting.lean), for payable utility: `one_cake`, `one_cake_error`, `common_baseline`, and the `baselineRule` results.

**Computed, not proved in Lean:** the order weightings, the lineage comparison, the betting and time-allocation figures. The [script](bargaining_parts.py) reproduces the values already proved for ROSE.

**Argued:** the verdicts on hypotheses 2 to 4. The step from the cake to ROSE uses proved facts, but the two files define games differently and the bridge is not formalized.

**Guessed:** that the five parts suffice, and that the additive result has a multiplicative twin.

**Not claimed as new.** Rules that survive regrouping are well studied for dividing a fixed amount by claims, for example by [Ju, Miyagawa and Sakai](https://kuwpaper.ku.edu/2003Papers/200307Ju-Miyagawa-Sakai.pdf). `common_baseline` belongs to that family. I have not yet searched for the version with actions and security.

## Next

1. **The multiplicative twin.** Which rules survive regrouping when utility cannot be paid across? This is the test for the geometric rationality milestone.
2. **Where a baseline can come from** without rewarding anyone for making things worse.
3. **Mergers by consent**, the most likely way for the bet to fail.

## What I now believe differently

* I expected ROSE's weakness on splitting to be a flaw to patch. It is the price of letting people keep what they can enforce.
* I expected outside weights to be the missing ingredient. A shared baseline matters at least as much.
