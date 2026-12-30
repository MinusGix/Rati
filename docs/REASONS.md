# What counts as a reason?

Three of our results used to rest on "the sound version of a person". [Conversation](CONVERSATION.md) credits an agent by how that person would respond. [Changing values](ENDORSED_CHANGE.md) and [the judge of the agent's own changes](ORIGINAL_JUDGE.md) needed something like them too.

No such person was ever defined, and I now think the phrase was a mistake. An ideally rational you is someone else. You without attachments is someone else. What we need is smaller. This page says what it is, and where it stops.

Results cited by theorem name are in [Reasons.lean](../Rati/Irrationality/Reasons.lean).

## 1. The line

An influence can move you as a **reason** or as a **lever**. The difference is not in the influence. Grief is a reason to call your family. It is a lever for selling you a contract. So the smallest complete statement has three parts:

> *This difference* counts as a reason, for *this person*, on *this question*.

Write it as a relation between situations. $x\sim y$ means that $x$ and $y$ give you the same reasons on the question at hand. Call this the **line**. Whatever else differs between $x$ and $y$ is a lever.

**Something goes by reasons if it is the same wherever the reasons are the same.** That is the whole definition (`GoesBy`). It applies to a response, a change of values, a choice of words or a payment. Nobody has to be a sound person, or even a consistent one.

A situation can include how it came about. "A friend told me" and "a friend told me, and was chosen because I trust them" are different situations, and the line may separate them.

## 2. We were already using it

| Where | What goes by what |
|---|---|
| [Changing values](ENDORSED_CHANGE.md) | A rule discounts some events exactly when its verdict goes by the others (`discounts_iff_goesBy`). |
| [Speaking blindly](AIMED_SEARCH.md) | An agent ignores our weaknesses exactly when its words go by the circumstances (`blind_iff_goesBy`). |
| [Learning what we value](ORIGINAL_JUDGE.md) | What is learned goes by what the evidence *says* about our values (`learn_goesBy`). |

The third case is special. **There the line comes for free.** Two pieces of evidence give the same reasons if they favor every picture of our values in the same proportions. How striking they are makes no difference. A rule that is moved by anything else is worse by the original's own judgment (`levers_cost`).

For questions of fact, then, a reason is evidence. Someone has to draw the line only where a question is not one of fact.

## 3. Which mistakes are safe?

The agent will have the line slightly wrong. Suppose it is credited by some measure that goes by the line it *assumes*.

**Such credit never pays for a real lever exactly when every real lever is assumed to be one** (`safe_iff`). Mistakes in this direction are safe whatever the measure is. If even one lever is taken for a reason, some measure pays for it.

"Safe" means here that levers earn nothing. It does not mean free. If a warning is taken for a lever, the agent earns nothing by warning you. Too strict a line makes an agent useless, and [careless](TWO_LAYERS.md#5-what-this-does-not-cover) about harm it could have mentioned.

**"Undecided" is a proper answer.** Say some differences are surely levers and some others may be. Credit is right however the doubt is resolved, exactly when it treats the doubtful ones as levers (`undecided`). What the agent earns then does not depend on how the question comes out.

## 4. Combining views is harder than I expected

If several people, or several pictures of one person, disagree about the line, one can count only what all of them call a reason. I had suggested this as a cautious default. It is the only safe one (`safe_for_all`). But it can leave nothing at all.

* **Views with different concerns cancel.** One counts only the first feature, the other only the second. Together nothing counts (`apart_views_cancel`).
* **Views that nearly agree can cancel too.** Suppose each ignores only tiny differences, and they draw their boundaries in slightly different places. Then every difference, however large, can be crossed in tiny steps that one of them ignores (`near_views_cancel`).

The second is [drift](SELF_CHANGE.md#2-small-tolerances-add-up-to-anything) again, now between opinions instead of versions.

The first has a use. The theorem treats several *questions* like several people. **So there is no single line for all questions.** One list of "manipulative influences", applied everywhere, either lets some levers through or rejects reasons that matter. That is why the question belongs in the definition.

## 5. What the line does not say

Taking a lever away needs a standard position for it. The line does not supply one.

**Example.** Someone would sign a bad contract unless they are afraid. Fear is no reason here. If we predict their response *without* the fear, they sign, and an agent would be credited for it. If we predict it with the fear, they do not. The line is the same (`neutral_matters`). Removing a weakness can remove a defense.

For someone already moved only by reasons, the choice makes no difference (`neutral_irrelevant`). For everyone else there are two options.

1. **Choose the standard position**: rested, in no hurry, not flattered. This is a further judgment, and it should be made knowingly.
2. **Credit only what the reasons secure.** Take the *least* that a message achieves over all positions of the levers. This needs no choice. Among all credit that pays nothing for levers and never overstates the result, it is the largest (`secured_greatest`). Doubt about the line only lowers it (`secured_antitone`).

The second is the more cautious. It asks for messages that would work on you in any mood.

## 6. Back to conversation

The forecast can now be written without a sound person (`byReasons`):

> Predict that you *react* as in the standard position. Let the *consequences* unfold in your actual life.

This separates loneliness as a fact from loneliness as a lever. It is still there when we ask how the evening goes. It is not there when we ask whether a compliment gets a signature.

* **How you react off balance is worth nothing to know** (`off_balance_ignored`). Two people who differ only there give the same credit for every message.
* **If you were moved only by reasons, credit is the real result** (`total_of_reasons`), less the best one possible.

## 7. Where the line comes from

For facts, from the evidence. For the rest I know of no neutral source. Our answer remains the [earlier person's own rule](ENDORSED_CHANGE.md), applied to what happened and to why it happened. If someone's rule endorses obedience, this serves the rule they have.

## 8. This is not the whole thing

The line is one part of what we meant by manipulation, and I would not stretch it further. It leaves out:

**How much.** A line says what may move you. It does not say by how much. A friend's word is worth something, and being swept away by it is a different failure. A theory of degrees would say how large a response a difference *warrants*. It might also repair the second failure in Section 4, since near agreement about amounts need not collapse.

**Being formed.** Falling in love, becoming a parent and coming to like a kind of music are not responses to reasons. The question there is which ways of being changed are welcome. A line has nothing to say about it, and "all levers" is the wrong answer.

**Reasons that depend on the answer.** What counts as a reason may be the very thing under discussion. Changing someone's line is the deepest influence of all, and here the line is fixed.

**Being treated as a person.** Someone can be given only good reasons and still be managed. Whether they had a say is a different question, closer to [what is ours](OWNERSHIP.md).

Each of these may turn out to be a part with its own exact definition. I expect the general idea to come from fitting such parts together.
