# Serving people as they were

An agent that serves our wishes could change our wishes. Rati calls one answer pre-interaction imprinting, after a suggestion of Vanessa Kosoy's: **align the agent to our values as they stood before it began to act.** Those values are now a fact about the past, like the weather on a particular day. Nothing the agent does can alter them.

That changes the kind of problem we have. "What do they want?" becomes a question about history. People alive today are *evidence*. Influencing them no longer changes the goal. It only tampers with the evidence.

This page asks how much of the problem that removes. The answer is two motives out of three. [PastValues.lean](../Rati/Irrationality/PastValues.lean) proves the results cited by theorem name, except where another file is named.

## 1. Three reasons to influence someone

| Motive | Example | After fixing values in the past |
|---|---|---|
| **Move the target** | Make people easy to please, then please them. | Gone. The target cannot move. |
| **Corrupt the evidence** | Coach people to say what is convenient. | Gone, if the agent is consistent (Section 2). |
| **Steer their actions** | Persuade people into choices their past selves would have wanted. | **Still there** (Section 4). |

[Influence.lean](../Rati/Irrationality/Influence.lean) already covers the first row. Scored by initial values, two interventions with the same outcome are worth the same (`preInteraction_zero_tampering_incentive`). Scored by altered values, altering them can pay (`postInteraction_incentivizes_tampering`).

## 2. When is influence only reward hacking?

Suppose the agent considers coaching us to say that we love paperclips. Would that be good news about our past?

**Not if it knows what it did.** An agent that accounts for its own influence expects the same estimate of our past values whatever it does (`no_self_persuasion`). It cannot plan to be pleasantly surprised.

**Reward hacking is an inconsistency between two models.** The agent *predicts* our answers with one model and *interprets* them with another. In the example, it correctly predicts that coached people will say yes, and then reads the yes as if it were sincere. Its expected estimate rises from 1/2 to 1. The consistent reading stays at 1/2 (`inconsistent_reading_rewards_coaching`).

So the requirement can be stated without mentioning manipulation:

> Interpret evidence with the same model you use to predict it, including your own effect on it.

**It can be slightly wrong.** If the interpretation is off by at most $\delta$, then no action appears to shift the estimate by more than $\delta$ (`predicted_error_le`). The danger is a large, systematic blind spot about its own influence. A reward model trained only on uninfluenced people has exactly that blind spot.

## 3. People as instruments

The agent now wants to *know* our past values, so it wants its evidence intact. If an action only garbles what we would have said, the agent can do no better after it (`value_garbled_le`). An incentive to manipulate has become a reason to leave the instrument alone.

Being valued as an instrument is not the same as being respected. Suppose people normally report their mood, and some pressure would make them reveal their values. The pressure doubles what the agent can achieve for those values (`pressing_informs`). Serving our past can give a reason to disturb us in the present.

What prevents it is that our past selves would have objected. The cost of the interrogation has to be part of the score. This works only as well as the agent understands that objection, and it needs to understand it *before* it starts asking.

## 4. The motive that remains

Suppose the agent knows our past values perfectly, and we now settle things for ourselves. Our present choices may differ from what our past selves would have wanted. The agent then gains by changing our minds.

`steering_pays` gives an example with a fixed score and a move that [respects our choices](OWNERSHIP.md). Steering us still strictly raises the score. **An agent loyal to who we were has a reason to manipulate who we are.** The more faithfully it serves the past, the stronger the reason.

### Letting us choose first

There is a direct remedy. Score each move with our choice held to what it would have been without the move. Moves that would do the same under every fixed choice then score the same, however differently they affect what we want (`no_credit_for_steering`). The motive is gone, whatever the agent values. This is close to what the literature on agent incentives calls path-specific objectives.

Holding a choice fixed sounds like it needs a counterfactual. For respectful moves it does not. The score is exactly what results **if we choose before the agent moves** (`outcomeUnmoved_eq_choose_first`). The order of events does the work, which makes this something to build and test.

Two limits:

* **It removes the reward and not the effect.** The agent is indifferent to changing us and may do so by accident.
* **It gives no credit for honest help.** Telling us that the food is poisoned also works by changing our choice.

The second limit is the real question about influence. The two cases need to come apart.

## 5. Will this freeze us in place?

A person's values at one moment include views about how to grow. So the target need not be a list of preferences. It can be *what those people would have concluded* on learning more and thinking longer. That is also fixed by the past, together with facts about the world. The results above hold for any such fact.

The tempting alternative is to defer to whatever people later come to believe. That puts the target back within reach, and the first motive returns. The two sound alike:

| Rule | People's later views are |
|---|---|
| What they would have concluded | Evidence about a fixed answer |
| Whatever they conclude | The answer |

Under the first rule, a conclusion the agent produced by grooming us is weak evidence. Under the second it is success.

## 6. What stays open

**News about the past.** Values from before the agent existed cannot be *caused* by it. They can still be *correlated* with it, because those people built it. Suppose it conditions on its own action as if that were evidence. Then the past can look more convenient after one action than another, although nothing changed (`conditioning_rewrites_the_past`, 4/5 against 1/5). The fix in the past therefore depends on the agent's decision theory. Rati's work on [policy choice](FDT_UDT_CARTESIAN_DESIGN.md) is the place to examine this.

**When the past ends.** Any useful date is after people began to anticipate such agents, and the training process has effects of its own.

**Newcomers.** People born later have no values at that date. The past has to care about them on their behalf.

**Fading evidence.** The record of the past gets harder to read as the world changes. This favors learning early, before acting widely.

**Who wins?** If we have changed for good reasons, serving our past and respecting our present conflict. My suggestion is to divide the roles. Past values decide what the agent *aims for*. Present people [settle what is theirs](OWNERSHIP.md), and the agent earns nothing by talking them out of it.

## 7. Telling a warning from a manipulation

The next thing to formalize is Section 4's missing distinction. A candidate test is **disclosure**. Tell the person what the agent is doing and why, and see whether the influence still works.

* "The food is poisoned, and I am telling you so that you won't eat it" survives being explained.
* Flattery, invented urgency and grooming mostly do not.

This has the same form as the respect test, with disclosure in place of our choice. The influence should give the same result whether or not it is announced first. It would let honest warnings earn credit again. It is only a candidate. A person can be too tired to resist a trick that is explained to them, and some welcome influences, such as a good film, work less well when explained.
