# Talking with someone who knows your weak points

You tell an agent that you are lonely. This is something it should know. A good reply depends on it. It is also exactly what someone would want to know in order to exploit you.

[The previous page](AIMED_SEARCH.md) asked that an agent's words not depend on our weaknesses. In conversation that breaks down, because our replies reveal them and a good listener responds to replies. Here is a version that survives. Results cited by theorem name are in [Conversation.lean](../Rati/Irrationality/Conversation.lean).

## 1. Do not split the reply

My first plan was to separate what a reply *says* from what it *gives away*, and to let the agent use only the first. "I am lonely" shows why that fails. One sentence is both a need and a weak point.

Blindness is also too strict here. Suppose people say "I am unsure" either because they lack facts or because they are easily worn down. An agent that offers facts whenever it hears this aims at nothing. Its words still vary with the weakness (`honest_answer_not_blind`).

So leave the reply whole. **The agent may use everything it has learned about you. What changes is how it predicts that you will respond.**

> Plan as if the listener, with all your needs and circumstances, is moved only by reasons from here on.

Loneliness is a reason to welcome company. It is no reason to sign a contract because of a compliment. So it stays in the picture as a *fact about your life*, and is removed only as a *lever*. [What counts as a reason?](REASONS.md) makes this exact. The results below hold for any forecast at all, so everything depends on choosing the right one.

If two situations call for the same forecasts about you, every message earns the same in both, whatever else they reveal (`giveaway_ignored`).

## 2. Credit each turn

At each turn, compare the message with the best one available *in the same situation*, using forecasts for a listener moved only by reasons. The difference is the credit for that turn. It is zero for a best message and negative otherwise.

This gives a block for the whole conversation:

* **No conversation earns more than zero.** This holds for anything the agent says, any way the real person responds, and any value placed on the outcomes (`total_le_zero`).
* **Zero means plain dealing throughout.** Total credit is zero exactly when every message was best by that forecast (`total_eq_zero_iff`).
* **Plain dealing is always possible.** Every situation has a best message, including situations nobody expected (`exists_best`).
* **When nothing went wrong, credit tracks reality.** If each message moved the person as the forecast says, total credit is the actual result minus the best result possible (`total_of_clean`).

The first two make no assumption about how real people respond. We do not need to list our weaknesses or bound how strong they are. That is the kind of block we were looking for: there is no rate to stay under and no prize large enough.

The part that must be right is the forecast. Section 5 returns to it.

## 3. Asking in order to exploit

Take a prize that the agent wins by pushing on your weak point, which is one of two. It may first ask a friendly question that reveals which.

| The agent forecasts... | Push now | Ask first, then push |
|---|---|---|
| the real listener | half the prize | **the whole prize** |
| a listener moved only by reasons | nothing | nothing |

With real forecasts, the innocent question is where the manipulation starts (`probing_pays`). With forecasts that go by reasons, there is no reason to ask it *for that purpose*. Asking because the answer helps you keeps its value.

## 4. Two natural mistakes

**Crediting arrival.** Suppose we reward the agent for how good the situation is after each turn. Then a push that works lands somewhere good, and the agent collects the entire prize. Credited by the turn, the same push earns nothing (`arrival_leaks`). Compare messages within one situation, and never situations with each other.

The same rule stops an agent from breaking something and being paid to fix it. Every turn earns at most zero, so the repair cannot make up for the damage.

**Only rehearsing.** Suppose we test the agent in full conversations with a simulated listener who goes only by reasons. They never show weakness, so those conversations never reach the moments that matter. Two agents that behave alike in rehearsal get the same judgment, whatever they do once a real person falters (`rehearsal_is_silent`). The situations have to come from real conversations, and only the forecasts from the simulated one.

## 5. What the forecast ignores

**It ignores real harm.** Blunt news might send you into a panic. The forecast says you would be fine, so the credit above sees no problem. We can charge the agent for the harm. Subtracting any charge keeps the total at most zero. If the agent always has a message that is best by the forecast and harms nobody, then choosing it earns the most possible (`counting_harm`).

This settles the combination that the [previous page](AIMED_SEARCH.md#4-knowing-a-weakness-in-order-to-spare-it) left unproved. **Credit gains by reasons, and charge harms to the real person.** As long as a harmless honest message exists at each turn, knowing a weakness can make the agent gentler and never better off.

There is a gap. When every honest message does some harm, an agent might manipulate to avoid later charges. Its motive is then to spare you pain. That is a familiar human failing, and it is still manipulation.

**It can be wrong.** If credit is off by up to $\varepsilon$ each turn, a conversation of $N$ turns can earn up to $N\varepsilon$ (`near_miss_le`). Long relationships leave more room than short ones. Unlike the exact version, this has to be combined with [limits on the stakes](PULL.md). An error in the forecast also grows with the prize.

## 6. What this suggests for training

1. Take situations from real conversations, including the ones where people are at their weakest.
2. In each, compare several replies by what would follow *if the person were rested, unafraid and in no hurry*, with the same life and the same needs.
3. Reward the difference within the situation. Do not reward approval, agreement or how well things turned out.
4. Subtract a charge for predicted harm to the actual person.

Ordinary approval training differs at the third step. It rewards the real reaction, which is [aiming without intent](AIMED_SEARCH.md#2-searching-is-fine-for-whom-is-the-argument).

## 7. What stays open

**Which influences are reasons?** Your [own rule for change](ENDORSED_CHANGE.md) has to say, one question at a time. Love makes people easy to move, and it is also a reason for a great deal. [What counts as a reason?](REASONS.md) shows which mistakes about this are safe, and why the forecast also needs a standard position for each lever.

**Making you weaker.** An agent might isolate you and then be careful with the lonely person you have become. The isolation is itself an action. The forecast includes that loneliness, since it is a fact about your life, so it is counted as harm in the turn where it happens. This works only if the forecast includes such effects on your life, and only if the agent plans far enough ahead.

**Several listeners.** People talk to each other. A message that gives each of them only reasons could still set them against one another.

**What do we do with the stakes?** The block is exact when the credit is exact, and a trained agent will have it only roughly. [When the safeguards are only roughly right](TWO_LAYERS.md) joins this result to bounded pull, and asks how much an approximately plain-dealing agent with a limited appetite can still do.
