# Letting people change on their own terms

[Serving people as they were](PAST_VALUES.md) aligns an agent to our values before it began to act. Read as a list of preferences, that would freeze us. But people also have views about **how** their values should change. I may hope to be moved by good arguments and by friendship, and not by exhaustion or flattery.

So let the agent be aligned to that view too. It asks what the earlier person would have us value now, *given everything that has happened*. If the agent has pushed us somewhere, the earlier person can answer: "that it pushed me is not a reason to go there." The agent then wants its own push undone.

This page asks how far that answer carries. Results cited by theorem name are in [EndorsedChange.lean](../Rati/Irrationality/EndorsedChange.lean). Applying them to real people is argument, not proof.

## 1. A fixed rule with a moving verdict

Write $E(h)$ for the values the earlier person would endorse after history $h$. The **rule** $E$ is fixed in the past. Its **verdict** changes as life goes on. Compare it with what people actually come to value, $A(h)$.

| Rule | What it means | Result |
|---|---|---|
| $E(h)$ never changes | Keep the old values forever. | Safe from influence, and frozen. |
| $E(h)=A(h)$ | Trust whatever they later value. | Free to grow, and any influence counts. |
| In between | Some changes are growth and some are not. | The case we want. |

Full deference has a telling property. It **never** finds anything to correct, whatever was done to people (`deference_never_corrects`).

The earlier person judges the **actual history**, including parts that people today do not know. Nobody has to be told anything for the judgment to apply. That matters when telling is itself the wrong move, as with dangerous information.

## 2. The agent undoes its own influence

Say the rule *discounts* an event if the event makes no difference to its verdict. This holds for any number of such events in any arrangement exactly when the verdict depends only on the other events (`discounts_iff`). This is the first use of an idea with [a page of its own](REASONS.md): what counts as a reason.

Now suppose the agent influences us by a discounted event, on purpose or by accident, and we choose differently as a result. The target has not moved. If the endorsed choice is the unique best, **the agent does strictly better once we are back where we had reason to be** (`self_correction`).

Self-correction is a consequence here. Nothing had to be added to the agent to obtain it.

## 3. The motive to steer shrinks to the right size

The previous page left one motive standing. An agent loyal to our past could gain by talking us back into it. Here that motive depends on **how we changed**.

* **We changed in ways our earlier selves endorse.** No steering improves on what we choose (`no_motive_if_endorsed`).
* **We are roughly there.** Say endorsed and present values rate every outcome within $\eta$ of each other. Steering then gains at most $2\eta$ (`steering_gain_le`), and that is the best possible bound (`steering_gain_sharp`).
* **We mind being steered.** If the earlier person counts being steered as costing at least $2\eta$, no steering pays (`steering_deterred`).

A modest dislike of being managed therefore protects all the small disagreements. Large, unendorsed changes can still be worth correcting.

Correcting us is also influence. The rule has to judge the repair as well as the damage. Most people would accept an apology and a plain correction, and would refuse a second secret push in the opposite direction.

## 4. Discounting the push is not enough

Suppose the rule ignores every nudge from the agent and weighs only the books we read. The agent nudges us toward books on one side. The nudge gets no weight. Each book is a real reason. The verdict still moves, from 0 to 2 in the example (`discounting_misses_selection`).

So "the agent influenced me" must also reach **what the influence led to**. A better rule asks how these reasons came to be the ones I met. If it treats evidence as evidence and accounts for how it was selected, then `no_self_persuasion` from the [previous page](PAST_VALUES.md#2-when-is-influence-only-reward-hacking) applies. No plan of selection can be expected to move it.

That covers learning facts. Some changes are formative instead, such as becoming a parent or coming to love a kind of music. They are not estimates of anything, and no averaging result protects them. There the rule itself has to say which ways of being formed are welcome.

## 5. Who judges, and for how long?

**Ask the original, not a chain of successors.** It is tempting to let each self approve the next. Suppose each accepts any successor within $\varepsilon$. After $n$ steps we can be $n\varepsilon$ from the start, with every single step approved (`approval_chain_drifts`). Judged by the first self over the whole history, the total is visible.

**Authority can still pass on.** Suppose every event leaves us with the rule our previous self would have applied to it. Then the present person gives the same verdicts as the original about everything still to come (`standsIn_of_faithful`). Asking either is the same. People who have grown on their own terms can speak for themselves.

**Matching values are not enough for that.** An influence can leave every present value as it should be and still make us gullible (`same_values_different_rule`). The harm appears at the next event. An agent that checks only what we want today would miss it. Changes to *how we change* deserve the closest attention.

## 6. How good does the rule have to be?

This is where I am less sure that a reasonably wise person is enough.

**A rule that is nowhere far wrong is safe.** If its ratings are always within $\varepsilon$ of the right ones, the history an agent likes most is within $2\varepsilon$ of the best (`robust_under_search`).

**A rule that is rarely wrong is not.** With one bad case among $n+1$, the average error is only $1/(n+1)$. An agent that searches for the highest-rated history finds exactly that case (`one_hole_is_enough`). Ordinary human wisdom is of the second kind. It works for the situations people meet, and nobody was searching for the exceptions.

Two things help.

1. **Judge the search.** The earlier person can object to being searched for weak points, whatever was found. "You went looking for an argument that would convince me" is a fact about the history, and the rule can discount it like any other push. A person needs only this one insight, and not an answer to every possible argument.
2. **Limit the search.** The results on [pull](PULL.md) and [ownership](OWNERSHIP.md) do not depend on this rule. They bound what a mistake in it can cost.

## 7. What stays open

**The judge can be hacked too.** What the earlier person *would endorse* is not the same as what they *would say* if shown the history. A history can contain an argument that overwhelms anyone who reads it. The rule has to be understood as their principles applied to the case. That leaves an agent to interpret principles, which is the evidence problem again.

**Silence.** The earlier person never thought about most of what will happen. The rule must sometimes say "undecided". The natural response is to act so that the question stays open. [Reflection](REFLECTION.md) studies commitments that settle some changes and leave others free.

**Records.** Judging a history needs the history. If only today's values survive, nobody can tell growth from damage. Keeping the evidence of how we came to change is part of the job.

**Mixed causes.** Any lasting contact with an agent influences us, and much of it will be welcome. "The agent did it" should therefore carry no weight *as a reason*. It should not count against the reasons that came with it.

**Whose earlier self?** Some people begin with a rule that endorses obedience, or that never lets them reconsider. This page serves the rule they have.

## 8. What about disclosure?

I had suggested testing an influence by announcing it. As a definition, that is wrong. Disclosure is one more piece of information, chosen by the agent, and it is influence too. It can also do harm, as when it points to something dangerous.

It keeps a smaller role. For most ordinary actions, being announced changes nothing, and seeing that is reassuring. It is a cheap warning sign, to be used where the earlier person would want it. The standard is what they would endorse.

## 9. The judge who knows it is being searched

Section 6 says that one insight could replace endless vigilance. Rejecting every search would also discard good arguments that an agent looked for on our behalf. [When someone searches for your weak points](AIMED_SEARCH.md) separates the two by asking whom the search was meant to convince.
