# The parts of a fair bargain

*Running page for the bargaining thread. Status: the opening bet, revised twice: once for history, once for putting everything inside one world.*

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

So **a secure rule that does not pay for threats, and sees only the present, must sometimes pay a party for appearing as several** (`factory_error`). This is free riding. ROSE pays the factory 1 and charges each neighbour 1/2, so the factory and a neighbour have 1/2 as two parties and 0 as one. No weighting of ROSE's orders avoids this, even if the weights are chosen anew for each game (`weightedRose_rewards_splitting`).

Weights handed out beforehand change neither result. Both examples sit inside every world where somebody has one real choice.

## What history changes

"Sees only the present" carries the whole factory argument. The rule meets a factory and two neighbours. It cannot tell three strangers from an owner of both the factory and a house who has just split in two. Yet they should be treated differently. What if it can tell?

**Then the conflict disappears.** Take *any* rule that wastes nothing, is secure and has harmony. It can be given a memory of who was one party when the others were met (`add_memory`). The extended rule

* still wastes nothing, still gives every present party what it can secure alone, and still has harmony,
* is unchanged if nobody has split,
* gives a party that has split, all parts together, *exactly* what it would have got as one.

The construction bargains between the parties that met and then divides each one's part inside it. In the example, the split owner gets 0 in total. The factory half still gets at least the 1 it can secure, and the house half pays for it. The stranger next door pays nothing.

This is not a matter of taste about what the rule may look at. A rule that meets these demands **must** treat the same present differently, depending on the past (`past_matters`).

**Putting the choice inside the game is not enough.** Let the owner decide, as a move in a larger game, whether to split, and apply the rule to that larger game. If the bargain after the split is struck without a memory, one of the two possible owners gets at least 1/2 in the larger game, and 0 without the option (`embedded_factory`). The larger game faithfully passes on the mistake made later. Reasoning about the split helps only if the later bargain remembers it.

**Memory does not help with teaming up.** Suppose Ann and Bea were together before they met Cal, and a group is given what it could secure when it arrived. Then somebody's payoff must depend on who met whom first (`meeting_order_matters`).

So the two directions differ in kind:

> **Splitting changes the description. Teaming up changes what can be done.** The first can be undone by remembering. The second is a fact about the world.

A real split can also change what can be done, if the halves lose the ability to act together. The memory rule still gives them the undivided party's part, and that is always enough to cover what the halves can each secure (`sum_floor_le_merge`).

The unit of bargaining is whoever was already acting as one when the others were met.

## One world: splits, teams and threats as moves

Above, the past is handed to the rule from outside. In [Worlds.lean](../../Rati/Bargaining/Worlds.lean) nothing is outside. A world is a tree of moves. A move may lead to a world where different people act as one, where a different mark is found, or where somebody else must now choose. So splitting, teaming up, leaving or destroying a trace, and binding oneself are all ordinary options.

A rule sees the *present* world: the moves still open and the mark that is there. Three demands, none of which mentions a fallback:

* **No waste.**
* **Talk first.** The party whose move it is does not gain by acting before talking, given that the same rule is used afterwards.
* **No blackmail at the last move.** If one last option is best for every present party, everybody simply gets it.

**The fallback comes out.** Such rules exist (`fallback_rule`). If talks failed, the mover would take its favourite option and the rule would go on from there. Start from that point and divide what can still be gained. The rule is told only how to divide gains.

**History is information that is there, or it is not.**

* If a split leaves no mark, some split pays at least 1/2, under *every* rule that meets the three demands (`unmarked_split_pays`). Security is no longer assumed. The mark may be anything, as long as it is the same for both possible owners. So it does not help to know that *some* record was destroyed. One must know *whose*.
* If splits leave marks, one rule that reads them meets the demands, and having the option to split is worth exactly nothing (`marks_suffice`).

**This assumes that marks are true.** `marks_suffice` covers only worlds whose marks say correctly who was one party (`Marked`). Suppose instead that an owner can split and write the false mark "we were always three". If either possible owner can do this, both end in the very same world, and `unmarked_split_pays` applies: one of them gains at least 1/2. So **no rule that meets the demands can make a perfect forgery worthless**. The help has to come from the world: marks that the party who gains from them could not have written. The same goes for a mark that says where Bea started. (The hub thread raised this. The pattern physics thread studies what a trustworthy record costs.)

**Taking memory out and putting it back.** A rule with a memory in a world without records is the same thing as a rule without a memory in a world that keeps full records (`memory_is_marks`). With no records and no memory, exactly the rules that ignore the past are left (`blind_iff`). So nothing is lost by moving a memory between the rule and the world. What cannot be done is to have it in neither.

**Teams.** No memory makes it irrelevant who teamed up first (`first_team_matters`). If the one with the cake is with Bea, Cal gets nothing, and the other way round.

**Binding threats.** This is new, and it goes against the demands. Ann can bind herself: *pay me 1, or I burn something that costs me 1 and you 2.* Once she is bound, both prefer that Bea pays. By the third demand, that settles it. By the second, Ann must then get at least 1 at the start. So **every rule that meets the demands pays Ann for being able to threaten, whatever is recorded** (`binding_threat_pays`). The third demand looks harmless and is the culprit: it takes the present agreement at face value, even when a threat produced it.

If the third demand is dropped only in the world marked as made by that threat, the threat earns nothing and the rest can be kept (`marked_threat_earns_nothing`). In that world the rule hands the payment back. This shows that it is possible in one example. It is not yet a general rule for telling a threat from an honest commitment.

**Small changes in wants.** The hub thread found that `fallback` jumps, with no binding at all. Let Ann be able to burn something of Bea's worth 2, and let burning be worth $e$ to Ann. If $e\le 0$ Ann gets 0. If $e$ is slightly positive, Ann gets $1+e/2$. So it can pay Ann to come to enjoy the damage a little, and no threat is ever made.

This is not special to `fallback`, or to harm. *Not burning is selling*: the same world, with Bea's wants counted from another zero, is one where Ann holds a thing worth $e$ to Ann and 2 to Bea (`grudge_is_sale`). If Ann slightly dislikes the thing, both want it handed over and nobody pays. If Ann slightly likes it, it is a sale. So **any rule that yields to no blackmail and gives the holder a fixed part of the gain in every sale must jump**, however small the change in wants (`sharing_sales_jumps`).

**Knowing where Bea started does not remove the jump by itself**, contrary to what this page first said. The result holds whatever is recorded, and an ordinary sale jumps too. One of three things has to go:

* *Fixed shares.* The holder's part could shrink to nothing as their own stake does.
* *Smoothness.*
* *Never paying for what the holder would gladly give away.*

Dropping the third works in this two-outcome family, **if** the start is known. The hub thread's rule gives Ann her own stake, plus a fixed part of what is gained *above where Bea started* (`fromStart_spec`). It is smooth and shares ordinary sales in fixed parts. It pays a grudge only what the damage is worth to Ann. The price is that Ann is paid for a thing she would gladly have given away.

Bea is still not fully safe. If Ann really would gain $e$ by burning, Bea ends $e$ below her start. "Talk first" forces this on every rule that wastes nothing: Ann could simply have burned it.

Everything now rests on **who fixes the start**: when Bea never clearly owned the thing, when Ann has already lowered it, or when the two have always lived together. And the rule has not been extended from two outcomes to trees of moves.

**What was already in Rati.** [ContactTime](../../Rati/Bargaining/ContactTime.lean), [ExtensiveContact](../../Rati/Bargaining/ExtensiveContact.lean) and [TwoSidedCarried](../../Rati/Bargaining/TwoSidedCarried.lean) have two fixed players who make costly choices before they meet. There too, a rule that ignores the past fails, and one that sees past costs can succeed. [ProvenanceBond](../../Rati/Bargaining/ProvenanceBond.lean) treats a past that is seen only with some probability. The new part is that who the parties are can itself change by a move. The two have not been joined.

## Should someone be paid for what they would gladly give?

A nurse loves the job and would do it for nothing. Should the nurse be paid less for that? The user raised this, and doubted whether the usual answer survives without a wider economy around it. There are three separate arguments.

**1. The gladness may come with other options.** If another hospital would pay, holding back the work is worth something after all. This is a fact about the surroundings. It says the nurse is not really in the case at hand.

**2. Paying less for gladness rewards losing it.** This needs no wider economy. Let holding back be worth $e$ to the holder, let the thing be worth $v$ to the other, and let the price depend on both. Nobody is paid less than their stake, nobody pays more than it is worth to them, and the trade happens whenever it can. Judge changes of wants by the wants held at the start. Then under *every* such rule (`temptations_add_up`):

> what the holder can gain by wanting to give it less **+** what the other can gain by wanting it less **=** the whole gain from the trade.

The holder can gain exactly the part of the gain they are not given. So a rule that pays a glad giver nothing leaves them the largest possible reason to stop being glad. An equal split, and only that, makes the larger of the two temptations as small as it can be (`half_is_least`). The same numbers hold for *pretending* to want less.

This moves the temptation around and does not remove it. If a change of wants left a mark and the rule judged by the wants before it, real changes would earn nothing. Pretending still would.

**3. Money must be good for something.** Both arguments count a payment as worth as much to the one who gets it as to the one who pays. If the nurse can do nothing with money, paying is waste, and argument 2 has no grip. What remains is who gets their way on what, with nothing to pay with. That is the case Garrabrant's sequence is about.

The equal split has two versions. With "nobody pays to be rid of a thing" as the floor, a glad giver gets half of what it is worth to the other (`fromStart` with $s=1/2$). Without that floor the gladness itself is shared, and a nurse who loves the job enough would pay to do it. Which one is right depends on who may refuse what, so on the start again.

## Without payments

Suppose nobody can pay anybody. A plan is chosen, with mixtures allowed (a share of the time, or a chance), and everybody gets what the plan gives them.

### The one condition behind geometric rationality

Garrabrant's sequence maximizes a weighted product in Nash bargaining, Kelly betting and Thompson sampling. What they share is one condition on the chosen point $u$ (`Balanced`):

> No available $v$ is better **on average, in ratio**: $\;\sum_i w_i\,v_i/u_i\le 1$.

Over a convex set this marks exactly the points with the largest weighted product (`balanced_iff_best`). What changes from case to case is what $i$ ranges over: people, horses that may win, or hypotheses that may be true. Dividing one unit among bets, votes, arms or money gives each option the total weight of the cases it serves, whatever the odds or units of satisfaction (`proportional`). The fixed shares of the money rules above are this rule applied to money.

**Where the likeness stops.**

* *The zero.* A bettor's zero is ruin, and in sampling it is no chance at all. Between people the zero is where each started, and the condition does not supply it.
* *The weights.* For bets and hypotheses they are beliefs, and evidence can correct them. Between people nothing in the world makes a weight right or wrong.
* *Mixing.* The condition needs a convex set. A single choice that cannot be mixed is outside it.

### The same questions again

| Question | With money | Without |
|---|---|---|
| **Does teaming up pay?** | Yes, for some team, under any secure efficient rule (`one_cake`) | Not under the geometric rule, if a team's power is its share of the time (`no_team_objects`) |
| **Is there a reason to want something else?** | Yes. The two temptations add up to the whole gain (`temptations_add_up`) | Yes, up to everything the other would put up with (`temptation`). As parts of what each could hope for, they add up to **at most** the whole (`temptations_at_most_whole`) |
| **Does splitting pay?** | Yes without a memory, no with one (`add_memory`) | **Yes, even with a memory**, if the parts may each refuse (`split_pays_without_payments`) |

**Teams.** The money result concerned teams that hold particular levers. Here a team decides alone for a part of the time equal to its weight. So this is a different kind of power as well as a world without payments. In the cake example itself, Ann does not care who gets the cake. Without a payment she gains nothing by teaming up.

**Temptations.** Money makes this one as bad as it can be: every unit one side gets, the other loses. If a compromise can be nearly best for both, there is less to gain by wanting something else. The geometric rule limits it for any number of people. What somebody is missing is at most the part $1-w_i$ of what they could have hoped for (`geometric_temptation`). Here people may come to want *any* ranking of the plans. If only some changes of wants are possible, the temptation may be smaller.

**Splitting.** This is where money was helping. Two parties each prefer a different project. The first splits into two, one of whom is slightly harmed by the project the first party likes less. That half refuses, and the plan moves the party's way. The second party could do the same. No plan for the unsplit parties is safe from both, so one of them gains at least 1/4. Knowing the past does not help as long as each half may refuse. With money the other half would pay for that, which is what the memory rule does.

The harm need not have existed before. The party as a whole gained from *both* projects. **Any** party can be cut so that one half would refuse whatever the party likes less (`cut_refuses`). An AI could do it with subagents.

So one of these has to go: each part's right to refuse, or the rule that splitting never pays. If only the *original* party may refuse, splitting changes nothing, but a half can be left worse off than with no deal at all. A party that splits would have to settle that between its halves beforehand.

**Without payments, everything is in the seats.** The hub thread pointed this out. Two things follow from the rules above:

* A hair of interest is worth a full share. How strongly somebody wants things does not count, only what they prefer (`units`).
* A hair of dislike is a full veto (`hair_veto`).

Between people this may be right, as equal standing. It is dangerous if seats can be made at will. A split should then *divide* a seat and never create one. `copies` does that for the weight. For the right to refuse it would mean one refusal held jointly, with the terms between the halves settled when they split. Whether to accept that is a choice about who gets a seat. The mathematics does not settle it.

**What money did.** It let a loss be made good, which cured splitting. It also put a price on everything, which made teams unstable and temptations as large as possible. The grudge shows both sides. Without money nobody can be paid for not burning something, and nobody can be paid *to stop*.

## Is there a baseline?

A fallback supplied from outside is needed only by rules without a memory. `add_memory` takes none. Two things play its part, and neither is stipulated:

* **In the first bargain, the environment.** It fixes what each party can make sure of by its own actions.
* **In every later bargain, the earlier one.** When the halves of a split owner divide their part, that part is what the bargaining rule gave the owner.

So "baseline" is better read as a derived quantity than as one of the parts. In one world the two become a single thing: what would follow if the mover acted now, with the same rule used afterwards. That also softens the counterfactual. "Can make sure of" imagined others choosing against you even at a cost to themselves. "Talk first" asks only what the rule itself would give next.

## The bet

The parts, as they now stand:

| Part | Question | Exact form |
|---|---|---|
| **Boundary** | Who counts as one party? | Which mergers must leave payoffs unchanged |
| **Fallback** | What if we do not agree? | First, what the environment lets each secure; later, the earlier bargain |
| **Memory** | What may the rule know of the past? | Marks in the present world: who was one party, and which threats were made |
| **Shares** | Who gets the gain over it? | An amount that adds up when parties merge |
| **Guarantee** | What can nobody be pushed below? | The baseline, or what they can enforce alone |
| **Response** | How far do wants move the result? | Change in payoff per unit of cost of changing |

A threat is not a further part. It is a way of moving the fallback or the guarantee.

**What happens without a memory.** Ask that boundaries never matter, in either direction. That alone produces a common fallback and shares. Suppose boundaries do not matter, and a party with no levers never falls below its worst outcome. Then for each total of wants and weights there is one public lottery, and every party receives (`common_baseline`)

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
| Any sound rule, **with a memory** | yes | yes | yes | **no** | as the rule without it |

The second rule came from the hub thread, another Claude session. It shows that security and "splitting never pays" are compatible once options that hurt everyone may count. Its price is threats. Let two people share an outcome worth (5, 5). Give the first an extra option worth (−1, −20), and the rule pays (17.5, −7.5).

The third rule breaks harmony in one way. It shares the gain over the baseline even when all agree where to go. But adding an option that does not raise the best total changes nothing. It gives up only security, and replaces it by a promise not to fall below the baseline.

The last rule is the first one here to lose nothing except neutrality about teams. "Sound" means no waste, security and harmony. ROSE meets all three in its own setting. Harmony is the weakest form of threat resistance, and the example rule used to show that sound rules exist (`evenRule`) is not claimed to resist threats beyond it.

## What would show the cut is wrong

* **Hidden or forged history.** If a past split cannot be seen, or a false mark can be written, the factory argument returns in full (`unmarked_split_pays`).
* **No general way to tell a threat from an honest commitment.** Then the repair for binding threats stays a list of exceptions.
* **Agreements that do not bind.** The rules here say what everybody ends up with. They do not check that people keep to it.
* No counterpart of `common_baseline` when utility cannot be paid across. Garrabrant's setting is of that kind, so the bet needs one.
* A useful rule whose behaviour these parts do not describe.

## The hub's hypotheses

| Hypothesis | Verdict |
|---|---|
| 1. ROSE is strong on threats and weak on identity; geometric weights the reverse | **Right, and forced for rules without a memory.** With one, the weakness on splitting goes. |
| 2. The good properties conflict unless shares come from outside | **They conflict even with outside shares, if the rule sees only the present.** A memory resolves it, with no outside shares. |
| 3. ROSE with geometric weights on the orders gains invariance | **False for every weighting of the orders.** |
| 4. There is an exact trade-off for paying for change | **Plausible and simple**, below. |

**On 2.** An outside baseline with outside shares stops threats and splitting, at the cost of security. Appetite still pays. Let a thing be worth 1 to me and 2 to you, with equal weights and a baseline of nothing. You get 1. Come to want it at 1.01 and you get the thing for about 0.5, which is worth 1.5 by your old values.

**On 3.** Every weighting of ROSE's orders is efficient and secure (`weightedRoseVal_pareto`, `weightedRoseVal_ge_maximin`), and none pays more than a party's best outcome (`weightedRoseVal_le_max`), which with efficiency gives harmony. So the factory rules it out, and this is now proved directly for ROSE. In random games with weight-ordered ROSE, splitting paid in 15 to 24% of cases for every shape tried (1,500 games each; the script runs 300). In the existing example, splitting Alice into an active and a passive half moves Bob from 5 to 35/6. Drawing the order in proportion to weight gives him 15/2, and the reverse draw 25/6.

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

**Proved**, for payable utility and finitely many outcomes where `floor` is used:

* [Splitting.lean](../../Rati/Bargaining/Splitting.lean): `one_cake`, `one_cake_error`, `factory_error`, `common_baseline`, `no_payments`, and the `baselineRule` results on waste, boundaries and the baseline.
* [History.lean](../../Rati/Bargaining/History.lean): `add_memory`, `evenRule_sound`, `past_matters`, `embedded_factory`, `meeting_order_matters`.
* [Worlds.lean](../../Rati/Bargaining/Worlds.lean): `fallback_rule`, `unmarked_split_pays`, `marks_suffice`, `memory_is_marks`, `blind_iff`, `binding_threat_pays`, `marked_threat_earns_nothing`, `first_team_matters`. One party moves at a time, and there is no chance.
* [SmallChanges.lean](../../Rati/Bargaining/SmallChanges.lean): `grudge_is_sale` (for rules that do not care where wants are counted from), `sharing_sales_jumps`, `fromStart_spec` (two outcomes only).
* [Gladness.lean](../../Rati/Bargaining/Gladness.lean): `temptations_add_up`, `half_is_least` (one thing, one holder, one other).
* [Geometric.lean](../../Rati/Bargaining/Geometric.lean): `balanced_iff_best`, `proportional`, `no_team_objects`, `copies`, `units`. For one person and a soft floor, Rati already had [`keeps_fraction` and `split_best`](../GEOMETRIC_CHOICE.md).
* [NoPayments.lean](../../Rati/Bargaining/NoPayments.lean): `temptation`, `temptations_at_most_whole`, `geometric_temptation`, `split_pays_without_payments`, `acceptable_exists`, `hair_veto`, `cut_refuses`.
* [ROSESplitting.lean](../../Rati/Bargaining/ROSESplitting.lean): `weightedRose_rewards_splitting`.

**Computed, not proved in Lean:** the order weightings, the lineage comparison, the random games, the betting and time-allocation figures. The [script](bargaining_parts.py) reproduces the values already proved for ROSE.

**Argued:** where the likeness between Nash, Kelly and Thompson stops, what happens to the cake and the grudge without money, the table of rules where it goes beyond those theorems, and the verdicts on hypotheses 2 to 4. Applying `add_memory` to ROSE itself needs ROSE stated for parties that own several levers, which is not yet done.

**Guessed:** that these parts suffice, and that `common_baseline` has a multiplicative twin.

**Close to known results.** The ratio condition is standard: it is the optimality condition for growth-optimal portfolios, and appears as proportional fairness in network sharing. The team result is the usual argument that proportionally fair outcomes lie in a core. This is from memory, not from a new search. If boundaries never matter, security puts the payoffs in the core, and the cake has an empty core, like the classic three-player majority game. Empty cores with externalities are the subject of [Aivazian and Callen's reply to Coase](https://www.journals.uchicago.edu/doi/10.1086/466979). Rules that survive regrouping are well studied for dividing a fixed amount by claims, for example by [Ju, Miyagawa and Sakai](https://kuwpaper.ku.edu/2003Papers/200307Ju-Miyagawa-Sakai.pdf), and `common_baseline` belongs to that family. I have not found the factory result stated, but have only searched briefly.

## Next

1. **Many small issues instead of money.** If parties share many decisions, giving way on one can stand in for a payment on another. How many are needed before splitting is cured again? Giving way on one issue also shows how much another matters. So this may give a family of rules between the two cases: with money, strength of want counts fully and extortion grows with it; without, it counts for nothing.
2. **Who fixes the start?** Ask where each would be if the other had never been there. Then extend `fromStart` to trees of moves. (Asking what the mover would have done had nobody been able to give in is *not* good enough: someone who slightly enjoys the damage passes, and someone who commits to a costly punishment only to deter theft fails.) Check also what changes if the victim can bind themselves first.
3. **Agreements that people keep only if they want to**, as moves in the same world.
4. **Marks that the one who gains cannot write.** Which worlds have them, and are they enough?
5. **Partly visible history.** How much does splitting pay when a past split is noticed with probability $p$?

## What I now believe differently

* I said a secure rule that ignores threats *must* reward some splits. That holds only for a rule that sees nothing but the present. I had made splitting something done to the game from outside.
* I expected outside weights, and then an outside baseline, to be the missing ingredient. Memory does the work of both.
* I treated boundaries as one property. They are two, and only one of them is about the world.
* I expected that once everything was inside the world, memory and fallback would both come out. The fallback did. The memory did not: it is a fact about the world whether the past left marks, and no rule can make up for missing ones.
* I took "if all agree, just do it" for the mildest demand of all. With binding threats inside the world, it is what makes blackmail work.
* I looked for the difference between a threat and a sale in the moves. In the simplest case the moves and gains are identical. The difference is where the other person started.
* I called paying a glad giver a price to be accepted. It also has a reason in its favor: whatever they are not paid is what they could gain by becoming less glad.
* I expected payments to be the source of most of the trouble. They are for teams and temptations. For splitting they were the cure.
