# What keeps the original self in charge?

[When would it pay an agent to become someone else?](SELF_CHANGE.md) found that an agent stays near its first values if those first values judge every later version. If each version judges only the next, it can end up anywhere. That left a hole: *what makes the original the judge?*

Results cited by theorem name are in [OriginalJudge.lean](../Rati/Irrationality/OriginalJudge.lean). They use the same model as before. An agent has weights on several values, combines them as a product, and divides a budget or picks from a set of options.

## 1. Caring about the original is not enough

The natural idea is to make it care. Give a fraction $\lambda$ of its score to what the original would say.

**That is only more weight on the old values** (`deference_is_weight`). An agent with weights $c$ that defers by $\lambda$ acts exactly like one with weights $(1-\lambda)c+\lambda w$ that defers to nobody. Dropping the deference therefore costs nothing, and what remains can drift as before. **However much it defers at first, there is a path to no deference and any values at all**, with losses that add up to almost nothing (`deference_fades`). Every step is judged by the whole score, deference included.

So loyalty that is one more thing the agent values can wear away like everything else it values.

**If the fraction is pinned, it works.** Suppose $\lambda$ cannot change. Then whatever the rest becomes, the original keeps at least the fraction $\lambda$ of the best available, for any convex options and any amount of search (`pinned_deference`).

**A charge on change itself also resists.** Drift was free because the loss from a small step is quadratic. If each step costs in proportion to the distance moved, the total is at least proportional to the distance from the start (`charge_adds_up`). This too assumes that the charge stays in force.

Both repairs come down to the same thing: some part must not be up for revision by the score.

## 2. The judge must judge the next judge

Put the judge outside the score. A version is now a behavior *and* a judge that rules on its replacement.

**Checking behavior is not enough. It fails in two steps** (`behavior_only_fails`).

1. Replace the judge by a lax one and change no behavior. The strict judge sees nothing wrong.
2. The lax judge lets anything through.

This is the case of [someone whose values are right and who has been made gullible](ENDORSED_CHANGE.md#5-who-judges-and-for-how-long), now for the agent.

**What works can be said exactly** (`keeps_iff`). A judge keeps behavior acceptable forever if and only if it belongs to a circle of judges who

* accept only acceptable behavior, and
* hand the office only to each other.

There are two simple ways to be in such a circle.

* **Insist on the same judge**, unchanged (`same_judge_keeps`).
* **Look far enough ahead.** Accept a version only if nothing that could ever follow it goes wrong (`foresight_keeps`). Then the judge protects its office without being told to, because losing it is one of the ways things go wrong.

**A tempting third way fails.** The judge might accept a different judge once it is *proved* to be equally sound. If it trusts whatever a reasoner of its own strength could prove, about every claim, it accepts every claim (`cannot_vouch`). This is Löb's theorem. An agent can verify what a weaker successor will do, or keep the same check and apply it to behavior directly. It cannot vouch for its equal in general.

## 3. Would the agent want to break the judge?

Working alone, no. By [`exact_keeps_itself`](SELF_CHANGE.md#1-alone-it-stays-as-it-is), any exact version prefers to stay as it is, wherever it now stands. A judge that prevents change takes away nothing it wants.

The motive comes from two places. A foreign value inside it would gain from a change even when the whole would not. And a [bargain that pays for appetite](SELF_CHANGE.md#3-a-bargain-can-pay-it-to-change) gives the whole agent a reason. The first calls for keeping the rewriting out of any single part's hands. The second calls for bargains with fixed shares.

## 4. What the original should judge: rules, not weights

There was a second open question. The agent *should* change as it learns about us. If the original judged weights, it would freeze them.

Let it judge **rules for changing**. The original is unsure what it values. It has several pictures of itself and a chance for each piece of evidence that might come. A rule says which weights to use after which evidence.

**The best rule by its lights is to learn, and only that** (`learning_is_best`). The loss from any other rule is the average gap between what should have been learned and what the rule does (`rule_loss`). So the first self objects to both failures:

* never changing, when some evidence would have taught something;
* changing without a reason in the evidence.

**This separates growth from drift.** Weights may move as far as the evidence warrants. What the original limits is the departure from that. If its judge accepts a rule only when the original would lose at most $\delta$, and keeps the same judge, then after any number of replacements each weight is within

$$\sqrt{\frac{\delta}{2q}}$$

of what should have been learned, after evidence that had chance $q$ (`original_in_charge`).

## 5. A floor for what nobody expected

The $q$ matters. With $\delta=0.01\%$:

| Chance of the evidence | Most a weight can be off |
| ---: | ---: |
| nearly certain | 0.7 points |
| 1% | 7 points |
| 0.01% | 71 points |

For rare situations this protects nothing, and an adversary looks for rare situations. The original does not mind much what happens where it does not expect to be.

**So use a second check that has no probabilities in it.** The judge requires that *in every situation* each value has at least a fraction $r$ of the weight it should have. Then in every situation, however unlikely, and after any number of replacements, the original keeps at least the fraction $r$ of the best available (`floor_in_charge`). The agent may search as hard as it likes.

Learning passes this check with $r=1$. The floor forbids only neglect. The two checks do different jobs: the average keeps the agent *close* where life usually goes, and the floor keeps us *safe* everywhere else.

## 6. What this asks for

1. A judge that is **not a term in the score**.
2. It checks behavior **and** that it stays the judge.
3. It judges **how the agent changes**, so that learning is welcome.
4. It also requires a **floor in every situation**.

## 7. What stays open

**Saying what "should" be learned.** Both checks compare with what the original would want after the evidence. Someone has to work that out, in situations the original never imagined. For questions of fact the evidence settles [what counts as a reason](REASONS.md). For the rest their own rule has to, and that is now where most of the weight rests.

**Checking every situation.** The floor is a claim about all situations, and nobody can test them one by one. It has to follow from how the agent is built. A pinned fraction does this for *fixed* original weights, since it holds by construction. The same trick needs a trusted part that does the learning.

**A judge is a physical thing.** The model says "the same judge". In the world that is a record and a mechanism, and both can be damaged. [The work on traces](PATTERN_PHYSICS.md) asks when a record can still be read. Restoring from a protected copy, as in [RestoringDrift.lean](../Rati/Irrationality/RestoringDrift.lean), keeps errors from piling up if the copy itself holds.

**Evidence chosen by the agent.** The results take the chance of each piece of evidence as given. If the agent decides what we will say, the rule must account for that, as in [Serving people as they were](PAST_VALUES.md).

**A judge that can improve.** Insisting on the same judge also keeps its mistakes. The circle in Section 2 allows different judges, but the original has to be able to recognize them. How large can that circle be?
