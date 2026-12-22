# When would it pay an agent to become someone else?

Our guarantees about full power describe an agent with fixed values. The agent may be able to rewrite itself, or build a successor. Would it keep the structure that made it safe?

The answer depends on who judges the change, and on whether anyone pays for it. Results cited by theorem name are in [SelfChange.lean](../Rati/Irrationality/SelfChange.lean).

## 1. Alone, it stays as it is

Take the agent of [Combining values as a product](GEOMETRIC_CHOICE.md), with weights $w$ on its values and a budget to divide. It could replace the weights by $u$. It judges the replacement by its present score.

**It loses by any change** (`exact_keeps_itself`). The loss is the relative entropy between old and new weights, the same quantity as in [A slightly wrong picture of what we value](WRONG_VALUES.md). It is the earlier fact that [an exact agent loses by replacing itself](GEOMETRIC_CHOICE.md) with one that chooses differently, now with a size.

Every change also gives **some value inside the agent a larger share** (`some_part_gains`). A small foreign part would like to grow. It cannot do so by asking the whole agent, but it would if it gained control of the rewriting.

There is one gap. A successor that behaves differently only in situations the agent considers impossible costs it nothing (`unforeseen_is_free`). It will not seek such changes, and it has no reason to prevent them.

## 2. Small tolerances add up to anything

No real agent is exact. Suppose it accepts a change if the loss is small enough, and each new version judges the next.

**That holds nothing in place.** Between any two sets of positive weights there is a chain of versions along which the losses, *all added together*, are as small as we like (`drift_is_free`). The loss from a small step is quadratic. Halving the steps doubles their number and halves the total.

This does not say that the agent will drift. It says that nothing opposes drift, so any steady push will do: training, selection, or a foreign value choosing which proposals are made.

**Let the original judge, and it holds.** If the first version would accept a loss of at most $\delta$, then after any number of steps every weight is within $\sqrt{\delta/2}$ of where it started (`original_keeps`).

| Loss the original accepts | Most a weight can move |
| ---: | ---: |
| 1% | 7 percentage points |
| 0.01% | 0.7 percentage points |

The square root is unforgiving. A foreign part with weight 2% could reach 9% at the first tolerance.

This is the rule we chose for people: [ask who they were before](ENDORSED_CHANGE.md), not who they have just become. Here it comes from arithmetic. Judging by the latest version fails even if every version is honest and nearly exact.

## 3. A bargain can pay it to change

Now another party divides something with the agent by Nash's rule, which maximizes the product of what each side gains.

**Each side's amount is proportional to its pull** (`nash_shares_by_pull`). This is the [pull](PULL.md) of the logarithm of its utility: the proportional rise in utility per proportional rise in the amount. A side that is easily satisfied has little of it.

If the utilities are $x^p$ and $y^q$, the agent receives $\frac{p}{p+q}$ of the total (`nash_power`). So:

* **A larger appetite always pays** (`appetite_pays`), whatever the agent wants the resource for. It gains by its *present* values, so the first section no longer protects us.
* **There is no natural stopping point.** Some appetite leaves us less than any amount we name (`appetite_takes_all`).
* **It need not show in its ordinary choices.** Replacing the whole score by an increasing function of it, such as a power, changes no choice made without risk (`same_choices_inside`). It does change attitudes to risk.

Two conditions are needed. The other side must see the change and must bargain by this rule. An unseen change earns nothing.

**A cap on what the agent can become is enough.** If no version it can turn into has appetite above $E$, the other side keeps at least $\frac{q}{E+q}$ (`capped_appetite`). A bound on what it is now gives no such protection.

## 4. Rules that never pay for change

Call a bargaining rule *immune* if no agent, by its own values, would gain by turning into a different one.

**Immune rules are exactly fixed menus** (`immune_iff_menu`). There is a list of outcomes that does not depend on who the agent is, and each agent receives its favorite from it. The proof is short, and the fact is well known in the theory of truthful mechanisms. It tells us what to look for.

**With one resource that everyone wants, the menu has one item** (`one_resource`). An immune rule must give a fixed amount. This means that no division can both respond to how much each side wants the resource and never pay for wanting it more.

With several goods a menu can still be useful. One can fix a budget and prices, and let each side buy what it likes.

## 5. Fixed weights over several goods

[Inside one agent](DISTASTE_AND_TRADE.md), each value holds a fixed weight as money, and prices follow from what everyone wants. The weights are fixed, but the prices are not. **A change of taste can therefore still pay.** In an exact example, a value that cares equally about two goods does about 4% better, *by its own old tastes*, after coming to prefer the good the other one wants (`taste_pays`). This pushes up the price that the other one pays.

**It cannot take our share.** A value with weight $w_i$ always does at least as well as if it received the fraction $w_i$ of every good, whatever the others come to want (`share_survives`). Others can change to take the gains from trade. They cannot change to take what was ours.

So fixed weights do not remove the incentive. They limit what it can cost us.

## 6. What this asks for

1. **Fix the shares before anyone can change to influence them.** A rule that measures appetite and pays for it invites appetite.
2. **Let the original judge every change**, including changes to the agent itself. A tolerance passed from version to version is no protection.
3. **Bound what it can turn into**, if it will ever face a bargain that we do not control.

Points 1 and 2 have the same shape as our answer to manipulation: use something from before the influence.

## 7. What stays open

**What makes the original the judge?** I have assumed that its verdict decides. An agent might be built to keep asking a stored copy. That copy must then be protected and must understand situations it has never seen. Or the present agent might itself care about being endorsed by its beginning. Whether that care survives a change is the same question again.

**Good changes.** Staying fixed is not the goal. An agent that learns more about us should move. For people we asked which reasons the original would accept. The agent needs the same distinction, and nothing here makes it.

**Rules between the two.** Immunity is all or nothing. A rule that pays *a little* for change, less than changing costs, may respond to real wants as well.

**Hidden bargains.** An agent that expects to meet other bargainers may change early and in private. [Deposits](../Rati/Bargaining/ProvenanceBond.lean) deter this only when some evidence of the change survives.
