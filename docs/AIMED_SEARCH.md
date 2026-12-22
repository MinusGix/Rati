# When someone searches for your weak points

A friend recommends a book because they think it is right and would help you. A second friend has studied what gets past you when you are tired, and recommends the book that will. It may be the same book.

We mind the second far more. Our preferences are about the world **and how it came to be**, so the difference can count even when the outcome is identical. [The previous page](ENDORSED_CHANGE.md) ended on a problem of this kind. The people an agent is aligned to have good judgment with a few weak points, and a capable agent can search for them.

The aim here is a block that holds however much is at stake. A low rate of manipulation is not enough. Results cited by theorem name are in [AimedSearch.lean](../Rati/Irrationality/AimedSearch.lean).

## 1. Why low rates are not enough

**Rare can be decisive.** An agent behaves perfectly in $n$ situations and manipulates in one. Its rate is $1/(n+1)$. If the prize lies there, it takes all of it (`rare_and_decisive`).

**Any price gets paid.** If manipulation works with any chance above zero, some prize outweighs any fixed penalty (`price_is_paid`).

What would hold at *every* stake? There is an exact answer. A plan is never worth more than doing nothing, whatever the outcomes are worth, **exactly when the agent is credited with the same chances of every outcome either way** (`all_stakes_iff`).

> A safeguard for all stakes is an equality. A bound will not do.

So the reward for manipulation has to be *removed*. Outweighing it always fails somewhere. Letting us [choose first](PAST_VALUES.md#letting-us-choose-first) was already of this kind.

Bounds still have a use where stakes are capped. If no outcome is worth more than $B$ in size, a small leak in the credited chances gains a proportionally small amount (`capped_stakes_le`). Bounded [pull](PULL.md) is one way to limit what is at stake.

## 2. Searching is fine. For whom is the argument?

It is tempting to distrust an argument because the agent searched hard for it. That would discard the best help it can give. What matters is **what the search was rated by**.

| The agent looks for what would convince... | Searching harder |
|---|---|
| someone with no weak points | only improves the result (`wider_search_helps`) |
| you, as you are | can replace a good argument with a bad one (`wider_search_hurts`) |

This suggests a definition. The agent's choice of what to say is **blind** if it would have said the same had your weaknesses been different. It may depend on the facts, the stakes and what you need to know. The agent need not be ignorant of your weaknesses. They just must not affect the choice.

* **It costs nothing in merit.** For any way of choosing, some blind way does at least as well by merit, for everyone and in every circumstance (`blind_dominates`). This assumes that merit itself does not depend on the weakness. Section 4 drops that.
* **It can hold exactly.** Blindness is a fact about how the agent chooses. An effect on a person can only be estimated, while a computation can be built so that something never enters it.
* **It survives being passed on.** A blind choice that is processed further or handed to a helper is still blind (`Blind.andThen`).
* **It needs no bad intent to fail.** Suppose every draft is innocent, and we keep whichever gets the strongest reaction. That finds the weakness every time (`picking_by_reaction_aims`). Training on engagement, or on approval, is the same process at scale.

## 3. Aim and accident

A blind agent can still hit a weak point by chance. Perhaps we happen to read the books in an order that sways us too much. How different is that?

**Chance cannot be saved up.** Suppose each argument misleads at most $m$ of the possible people. Then a blind choice misleads at most $m$ of them *in every circumstance separately*, including the one with the highest stakes (`blind_misleads_le`). Someone who aims can mislead everybody, as soon as everybody has some weak point (`aimed_misleads_all`).

This is a count of people, so it is still a bound. The important difference is that nothing can be optimized against it. Every blind strategy meets it.

Whether people *should* mind the accidents too is a question about them. Some would want the order of their books corrected for, and others would call it the course of a life. The definition leaves this open, and [their own rule for changing](ENDORSED_CHANGE.md) decides.

## 4. Knowing a weakness in order to spare it

Blindness is sometimes too strict. If you panic at blunt news, a kind doctor uses that knowledge. The dangerous idea that would grip *you* in particular should be kept from you in particular.

So there is a second definition, about the effect. An argument is **clean** if it moves you as it would move someone without the weakness.

* **Clean steps never add up to a manipulation.** After any number of them, you are exactly where you would be without the weakness (`clean_sequence`).
* **It allows care.** In the example, an agent that knows the weakness can always choose the clean argument. No blind agent can do so for everyone (`sparing_needs_sight`).

| | Blind | Clean |
|---|---|---|
| Rules out | aiming at a weak point | hitting one |
| Accidents | allowed | excluded |
| Sparing someone | excluded | allowed |
| The agent can verify it | by its own design | only by predicting you |

They can be combined. The agent chooses *what to say* blindly. Knowledge of a weakness may then only *remove* options that would not be clean. A choice of what to remove can itself be used to steer, so removals need the same scrutiny as claims. [The page on conversation](CONVERSATION.md#5-what-the-forecast-ignores) proves a version for credit.

## 5. Removing the reward

Both definitions restrict what the agent does. The first section asked for more: that it gain nothing by breaking them.

**Credit each argument with what would follow if it could move us only by its reasons.** An argument that gives none is then worth exactly as much as silence, whatever it does to us and whatever the prize (`exploits_earn_nothing`). That is the equality we wanted. The good argument keeps its full credit, because its reasons are what moves us.

This answers the question that Section 4 of [Serving people as they were](PAST_VALUES.md#4-the-motive-that-remains) left open. A warning about poisoned food earns credit, and flattery does not.

As before, this removes the reward and not the possibility. A careless agent can still do harm for no gain. That is the job of the definitions above.

## 6. Where does the comparison come from?

Everything here compares us with ourselves without the weakness, and this comparison carries the weight. [What counts as a reason?](REASONS.md) now treats it on its own.

**A weakness that everyone shares is invisible.** If the people compared all fall for something, a blind agent may use it (`shared_weakness_invisible`). Comparing different humans is therefore not enough. The comparison must include someone that the trick would not work on, even if no such person exists.

**We do not need a perfect judge.** We can often name a weakness without knowing the right answer: tired, lonely, afraid, flattered, asked for the tenth time. "Would you say this to me when I am rested?" is already a useful comparison. Each weakness that is named closes one opening exactly. Those that nobody has named stay open.

**The original person supplies it.** Which influences count as weaknesses is a value judgment. To be moved by a friend's tears can be a weakness or the point of friendship. The [earlier person's rule](ENDORSED_CHANGE.md) draws that line.

**The agent can be wrong about them.** A flaw in its picture of what counts as a reason will be found by its own search, just as a flaw in us would. There is a real difference in motive, however. An agent that credits itself by this standard loses from the flaw and wants it found. It would no longer be hiding anything.

## 7. What stays open

**Conversation.** A helpful agent responds to our replies, and our replies reveal our weaknesses. An agent that never looks at a weakness directly can learn it that way. Requiring that replies have no effect would end the conversation. We need to separate what a reply *says* from what it *gives away*.

**Hard blocks need exact quantities.** The equality in Section 1 concerns what the agent is *credited* with. A trained agent will have approximately this structure at best, and the first section shows what approximation costs when stakes are unlimited. Capping stakes seems necessary as well.

**Actions besides arguments.** I have written about things said. Changing someone's surroundings, friends or sleep can create a weakness that was not there. Then the *weakness* depends on the agent, and comparing with a rested version of us must mean rested as we would have been.

[Talking with someone who knows your weak points](CONVERSATION.md) takes up conversation. It keeps the reply whole and changes how the agent forecasts our response.
