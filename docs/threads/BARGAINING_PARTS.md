# The parts of a fair bargain

*Running page for the bargaining thread. Status: the opening bet.*

## One cake: why teaming up pays

Ann must hand a cake to Bea or to Cal. She does not care which. Money can change hands. Ask two things of a rule for who ends up with what:

* **No waste.** The payoffs add up to one cake.
* **Security.** Nobody gets less than they can make sure of alone.

Ann and Bea acting as one can make sure of the cake. So can Ann and Cal. Bea and Cal get it whatever Ann does. If acting as one never paid, each pair would already have at least 1 between them, and twice the total would be at least 3. The total is 1. So **some pair gains by acting as one**, by a third of the cake or more (`one_cake_error`).

Rewarding teams is therefore no special defect of one rule. Every secure rule does it, because power does not add up: a team can secure more than its members can separately.

## One factory: why splitting up pays

A factory gains 1 by polluting. Its two neighbours lose 2 each. Add one more demand:

* **Harmony.** If the same outcome is best for everybody, everybody simply gets it. Nobody is paid for an option that all sides like less.

Treat the factory and one neighbour as one party. It has no wish to pollute (1 − 2 < 0), and the other neighbour does not want it either. By harmony nobody pays, and the pair gets 0. The same holds with the other neighbour. If splitting never paid, the factory and either neighbour would have at most 0 between them. The factory can secure 1, so each neighbour would be at −1 or lower, for a total of −1. A clean world has total 0.

So **a secure rule that does not pay for threats must sometimes pay a party for appearing as several** (`factory_error`). This is free riding. ROSE pays the factory 1 and charges each neighbour 1/2, so the factory and a neighbour have 1/2 as two parties and 0 as one.

Weights handed out beforehand change neither result. Both examples sit inside every world where somebody has one real choice.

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

**Why cut here.** Ask that boundaries never matter, in either direction. That alone produces the next two parts. Suppose boundaries do not matter, and a party with no levers never falls below its worst outcome. Then for each total of wants and weights there is one public lottery, and every party receives (`common_baseline`)

> its expected utility under that lottery **+** a share that sees only its levers and weight.

We did not assume a baseline or shares. Rules of this form exist: start from a public outcome and divide the gain by weight (`baselineRule`). They waste nothing and leave nobody below the baseline.

Add harmony and the shares vanish. Everybody gets their expected utility under the public lottery and **nobody is ever paid** (`no_payments`).

## What each rule gives up

| Rule | No waste | Secure | Splitting never pays | Teaming never pays | Ignores bad options |
|---|---|---|---|---|---|
| ROSE, any weighting of orders | yes | yes | **no** | **no** | yes |
| What you can secure, plus a weighted share of the rest | yes | yes | yes | **no** | **no** |
| Public baseline, plus a weighted share of the gain | yes | **no** | yes | yes | yes, see below |
| Best total, no payments | yes | **no** | yes | yes | yes |

The second rule came from the hub thread, another Claude session. It shows that security and "splitting never pays" are compatible once options that hurt everyone may count. Its price is threats. Let two people share an outcome worth (5, 5). Give the first an extra option worth (−1, −20), and the rule pays (17.5, −7.5).

The third rule breaks harmony in one way. It shares the gain over the baseline even when all agree where to go. But adding an option that does not raise the best total changes nothing. **It gives up only security, and replaces it by a promise not to fall below the baseline.** Everything then rests on where the baseline comes from.

## What would show the cut is wrong

* A natural weakening of security that keeps harmony and stops splitting, without a baseline from outside.
* No counterpart of `common_baseline` when utility cannot be paid across. Garrabrant's setting is of that kind, so the bet needs one.
* A useful rule whose behaviour the five parts do not describe.

## The hub's hypotheses

| Hypothesis | Verdict |
|---|---|
| 1. ROSE is strong on threats and weak on identity; geometric weights the reverse | **Right, and forced.** ROSE is secure and ignores threats, so it must sometimes reward splitting. |
| 2. The good properties conflict unless shares come from outside | **They conflict even with outside shares**, once security is on the list. Without threat resistance, outside shares do stop splitting. |
| 3. ROSE with geometric weights on the orders gains invariance | **False for every weighting of the orders.** |
| 4. There is an exact trade-off for paying for change | **Plausible and simple**, below. |

**On 2.** An outside baseline with outside shares stops threats and splitting, at the cost of security. Appetite still pays. Let a thing be worth 1 to me and 2 to you, with equal weights and a baseline of nothing. You get 1. Come to want it at 1.01 and you get the thing for about 0.5, which is worth 1.5 by your old values.

**On 3.** Every weighting of ROSE's orders is efficient and secure (`weightedRoseVal_pareto`, `weightedRoseVal_ge_maximin`), and none pays more than a party's best outcome (`weightedRoseVal_le_max`), which with efficiency gives harmony. So the factory rules it out. In random games with weight-ordered ROSE, splitting paid in 15 to 24% of cases for every shape tried (1,500 games each; the script runs 300). In the existing example, splitting Alice into an active and a passive half moves Bob from 5 to 35/6. Drawing the order in proportion to weight gives him 15/2, and the reverse draw 25/6.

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

**Proved** in [Splitting.lean](../../Rati/Bargaining/Splitting.lean), for payable utility: `one_cake`, `one_cake_error`, `factory_error`, `common_baseline`, `no_payments`, and the `baselineRule` results on waste, boundaries and the baseline.

**Computed, not proved in Lean:** the order weightings, the lineage comparison, the random games, the betting and time-allocation figures. The [script](bargaining_parts.py) reproduces the values already proved for ROSE.

**Argued:** the table of rules where it goes beyond those theorems, and the verdicts on hypotheses 2 to 4. The step from the factory to ROSE uses proved facts, but the two files define games differently and the bridge is not formalized.

**Guessed:** that the five parts suffice, and that the additive result has a multiplicative twin.

**Close to known results.** If boundaries never matter, security puts the payoffs in the core, and the cake has an empty core, like the classic three-player majority game. Empty cores with externalities are the subject of [Aivazian and Callen's reply to Coase](https://www.journals.uchicago.edu/doi/10.1086/466979). Rules that survive regrouping are well studied for dividing a fixed amount by claims, for example by [Ju, Miyagawa and Sakai](https://kuwpaper.ku.edu/2003Papers/200307Ju-Miyagawa-Sakai.pdf), and `common_baseline` belongs to that family. I have not found the factory result stated, but have only searched briefly.

## Next

1. **Where a baseline can come from** without rewarding anyone for making things worse. After the factory, this carries most of the weight.
2. **The multiplicative twin.** Which rules survive regrouping when utility cannot be paid across? This is the test for the geometric rationality milestone.

## What I now believe differently

* I expected ROSE's weakness on splitting to be a flaw to patch. It is the price of letting people keep what they can enforce while refusing to pay for threats.
* I first treated boundaries as one property. They are two. Teaming up pays under any secure rule. Splitting up pays only once threats are ignored as well.
* I expected outside weights to be the missing ingredient. A shared baseline matters more.
