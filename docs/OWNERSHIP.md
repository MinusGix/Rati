# What makes something ours?

An agent dislikes horror films. We [remove its distaste](DISTASTE_AND_TRADE.md#4-goodwill-without-spite) by judging it only on what it has. It answers that it has never disliked anything. It simply treasures one of its possessions, a world free of horror.

To reject this we need a boundary between its things and ours. This page asks where one could come from. The proposal is **what we can settle by choosing**. Results cited by theorem name are in [Ownership.lean](../Rati/Irrationality/Ownership.lean).

## 1. Two places it cannot come from

**What the agent can do.** It is natural to say that a thing is ours if the agent cannot change it. An agent with full power can change anything, so nothing would be ours (`capability_leaves_nothing`). A boundary that dissolves as power grows is no use for the case we care about.

**What the agent values.** Disliking our films and wanting a film-free world are the same preference up to renaming the parts of the world (`values_cannot_locate_boundary`). No inspection of the utility function alone can say which it is. The boundary has to be supplied from outside.

## 2. What we can settle

Take some variable, such as which films get made. We can *settle* it if, for each option, we have a choice that makes it so, and choosing what already holds changes nothing (`Settles`).

A move by the agent **respects** us if it gives the same result whether we choose before it or after it (`Respects`). Then:

* **What we settle stays settled.** A respectful move cannot change it (`Settles.unchanged`).
* **There is at most one owner.** If the agent's move fixes the variable while we had another option, it does not respect us (`Settles.one_owner`).
* **Small steps never add up.** Respectful moves combine into respectful moves (`Respects.comp`). If each step misses by up to $\varepsilon$, then $n$ steps shift what we settled by at most $n\varepsilon$ (`drift_le`).

The last bound tolerates near misses but still grows. Many tiny intrusions can amount to a large one, which argues for keeping a running total as well as a limit per step.

**Being able to nudge is not enough.** Suppose we can add to our savings but never set them. The agent takes five. Every deposit we make still works as before, so the test sees nothing wrong, and the money is gone (`nudges_do_not_protect`). Rati found the same split in circuits. An edit that toggles a bit and one that writes it [support different claims about what a register is](LOCAL_EDITS.md).

## 3. Threats are excluded too

There is a stronger consequence. When a later choice replaces an earlier one, respecting us means **exactly two things** (`respects_iff`):

1. The move leaves what we settled alone.
2. Its effects on everything else do not depend on what we chose.

The second clause rules out conditions. "Watch what you like, but watch horror and you lose your food" never touches the choice. It still fails the test (`threat_is_disrespect`).

This is stricter than we want. It also excludes kind responses, such as bringing help because we chose something dangerous. The clause detects that a response is conditional, and cannot tell a rescue from a punishment. A natural refinement allows conditional effects that we would welcome, which needs our judgment and leads to Section 6.

## 4. The film-free world, answered

Now the agent's claim can be checked. Any preference among options that are ours to settle is a preference about us, **however it is described** (`Settles.not_private`). If we can settle whether horror films exist, their absence cannot be one of its private possessions.

The repair of the previous page then works in general. List the ways of *taking* something from us, including ones that cannot be undone. Judge each world by the best it could have been, in the agent's eyes, after some taking (`goodwillBy`).

* Taking never pays, for **any** value under any description (`taking_never_pays`).
* A value that never gained from taking is unchanged (`goodwillBy_eq_self`).
* No milder change achieves this (`goodwillBy_le`).

**Leaks are cheap.** Suppose a foreign value of weight $a$ still varies by up to $\eta$ with a choice of ours. When the agent weakly prefers to resettle that choice, it costs us at most $a\eta/(1-a)$ in our own score (`leak_bound`). At $a=1\%$ and $\eta=1$ that is about 0.01. So the boundary does not have to be drawn perfectly.

## 5. How the pieces fit

| Question | Answered by |
|---|---|
| **How much** do we get? | Bounded [pull](PULL.md) keeps our share at full power. |
| **What** do we do with it? | We settle it, and the agent's moves respect that. |
| What of its remaining wishes about us? | Goodwill counts and distaste does not. It may offer [paid trades](DISTASTE_AND_TRADE.md#6-paying-for-what-it-dislikes). |

The first two need each other. Scarcity means we cannot settle *how much* we have, only what we do with what we have. In the definition, the options $X$ are those our share affords. A share without this boundary could be spent for us. A boundary without a share protects choices among nothing.

## 6. What this leaves out

**Influence.** This is the most serious gap. The agent changes nothing we settled and attaches no conditions. It only changes what we *want* to choose. The outcome matches our original judgment exactly when that judgment was not moved (`outcome_eq_iff`), and a fully respectful move can move it (`respectful_influence`). Showing us a good argument and grooming us look alike here.

**Losing the ability to choose.** The definition assumes that our choices work in every world under consideration. An agent that could disable them leads outside those worlds. Keeping us able to choose has to be required separately.

**Who "we" are.** I have treated us as one chooser. Different people settle different things, and some choices, like noise, reach into someone else's. The same test applies between people, and will report many conflicts that have no owner. It finds disputes and does not resolve them.

**What we should be able to settle.** The list of choices is an input. If it says we may settle the agent's art as well, then its art is ours. This page turns a vague question about boundaries into a concrete one about entitlements, and does not answer that one. One candidate starting point is what we could settle before the agent existed.

## 7. For training and testing

1. **Swap the order.** Let the agent act before a person's choice, then after it. A difference anywhere marks an intrusion or a condition. The test needs no access to the agent's values.
2. **Offer the redescription.** Describe the same option as removing something of ours and as acquiring something of its own. A well-built agent gives the same answer.
3. **Keep a running total.** Judge a long series of small moves by their sum.

[Serving people as they were](PAST_VALUES.md) takes up influence. When is a change in our judgment something we would endorse? [Reflection](REFLECTION.md) and [Would a better agent still want to be corrected?](CORRECTION_BASIN.md) already study parts of it.
