# Values that share without being made to

Suppose training goes slightly wrong. An agent ends up 99% directed at human interests and 1% at something else. One day nothing can stop it. What happens to us?

If it adds its values together, the answer depends on conversion rates. A 1% value that turns resources into satisfaction a thousand times more efficiently takes everything. If it *multiplies* them, each value keeps a share matching its weight, and the conversion rates cancel. Nobody has to enforce this. It is what the agent wants.

The idea of combining values this way comes from Scott Garrabrant's [geometric rationality](https://www.lesswrong.com/s/4hmf7rdfuXDJkxhfg) sequence, which builds on Nash bargaining. The sequence is about fairness between people and between parts of oneself. Here the question is what happens when one of the parts is a training error, and whether the rule ever **rewards making things worse**. The textbook version does.

[How much is a doubling worth to it?](PULL.md) finds the general condition behind these results. The product is one of many structures that satisfy it.

If the parts are hypotheses about the world instead of values, the same rule makes an agent cautious. [Markets in general](threads/MARKETS_IN_GENERAL.md) explains how.

[GeometricChoice.lean](../Rati/Irrationality/GeometricChoice.lean) proves the results cited by theorem name. The simulation figures and the section on training are separate and marked as such.

## 1. Where the textbook rule rewards harm

Give value $i$ a weight $w_i$, with weights summing to one, and an amount $x_i$ measured from a zero point. The textbook rule maximizes $\prod_i x_i^{w_i}$, or equally $\sum_i w_i\log x_i$. Garrabrant's setting assumes every value can be above zero at once. He leaves the choice of zero open. When the assumption fails, two things go wrong.

* **Two negatives multiply to a positive.** If two parties are both below zero, making both worse raises the product (`raw_product_rewards_harm`).
* **One zero erases every distinction.** If some value cannot get above zero, every option scores the same. The agent no longer cares which one happens to the rest of us.

The repair is to stop using the logarithm near zero. Pick a floor $f_i>0$ for each value and continue the curve along its tangent.

$$
\operatorname{softLog}_f(x)=\begin{cases}\log x & x\ge f\\ \log f+(x-f)/f & x<f\end{cases}
$$

Above the floors, the score is exactly the log of the weighted geometric mean (`score_eq_log_prod`). Everywhere, including far below zero, more of a value counts for more (`softLog_strictMono`). So **lowering one value without raising another always lowers the score** (`score_lt_of_worse`). The rest of this page uses this version.

This rules out harm for its own sake. It cannot rule out harm that *serves* one of the agent's values. Section 4 returns to that.

## 2. What we keep when nothing constrains the agent

Let $x$ be the agent's choice from a convex set of possibilities, such as divisions of a resource. Let $y$ be the option best for us among those leaving every other value at or above its zero. Then `Best.keeps_fraction` gives

$$
\max(x_h,f_h)\ \ge\ w_h\,y_h .
$$

At 99% weight we keep 99% of what we could have had, up to the floor. For dividing a resource this is exact. Each value gets its weight's share whatever its efficiency (`split_best`).

**Being nearly right is nearly as good.** Suppose the agent acts on a learned objective that is off by $\eta$ at the option it picks and at the one we wanted. Let the other values gain at most $L$ of weighted score from the switch. We lose at most a factor $e^{(L+2\eta)/w_h}$ (`learned_loss`), even when options cannot be mixed. If a 1% value can grow a millionfold, then $L\approx0.14$ and we keep at least 87%. With $\eta=0.05$ as well, we keep at least 79%.

**Deep harm becomes rare.** If we are guaranteed a fraction $k$ of the best expectation $H$, outcomes at least $M$ below zero have total probability at most $(1-k)H/(H+M)$ (`harm_prob_le`). At $k=0.99$, $H=1$ and $M=99$ this is one in ten thousand.

## 3. Betrayal on the day it gains power

The rule can be applied in two places, and the difference is the whole question of betrayal.

**Averaging first permits betrayal.** Suppose the agent scores each value's *expected* amount, as in Nash bargaining over lotteries. It has weight $\alpha$ on its own value and gains full power with probability $\alpha$. Then this plan is optimal (`betrayal_optimal_ex_ante`):

> Give the humans everything until I have full power. Then give them nothing.

We receive $1-\alpha$ in expectation, exactly as promised, and all of it comes before the day that matters.

**Scoring inside each future prevents it.** Apply the rule to what happens in each possible future, then average the scores.

* In every future the agent thinks possible, under the conditions of Section 2, we keep our weight's share of what is attainable *there* (`BestPlan.keeps_fraction`). That includes futures where it has complete control.
* On arrival, the plan is still the one it wants (`BestPlan.best_on_arrival`).
* Replacing the rule by one that would choose less well in some possible future, by its present values, looks strictly worse to it now (`replacement_loses`).

This version is ordinary expected utility, with $\sum_i w_i\operatorname{softLog}(x_i)$ as the utility of an outcome. The objection that geometric agents violate the usual axioms applies to the other version. Garrabrant's [local preferences](https://www.lesswrong.com/posts/5KHz6AMvMbqq8bunq/respecting-your-local-preferences) make a related move by splitting a value into one part per world.

The stability result is modest. It covers an agent that judges changes by its present values and gives the relevant futures positive probability. It says nothing about training pressure, outside manipulation or a future it considered impossible.

## 4. What still goes wrong

**Greedy zeros.** A value measured from a zero of $d_i$ receives $d_i$ plus its share of the remainder (`zero_best`). So a part gains by raising its own zero or by *lowering someone else's*. If our zero were computed from how badly we would fare without the agent, worsening our fallback would pay. Zeros must not depend on anything the agent can influence.

The floor turns out to matter here as well. `Best.keeps_fraction_any_zero` bounds our loss using only how much each other value could lose from a switch, relative to its floor. The zeros drop out. In a simulation with 1% on the other value, this is the share we keep if that value regards anything below a fraction $z$ of all resources as nothing.

| Its zero $z$ | Plain logarithm | Floor at 1% of its range | Floor at 10% of its range |
|---|---|---|---|
| 0 | 99% | 99% | 100% |
| 0.5 | 50% | 99% | 100% |
| 0.9 | 10% | 99% | 100% |
| 1.2, unreachable | every option ties | 99% | 100% |

A floor near the value's own weight gives it the 1% and takes away the reward for greed. A higher floor pays it nothing, which returns us to an agent with an unmet want. The proved bound is weaker than the simulation. It guarantees about 50% in the third column and 91% in the fourth. The range grows with the agent's power, so a floor fixed today can be too low later.

**Spite.** A value that wants $1-h$, our loss, is also paid its share. We end at $1-\alpha$ (`spite_is_paid`), where a plain sum with $\alpha<1/2$ would have ignored it. The guarantee of Section 2 still holds, so the damage is limited to $\alpha$. This is the clearest case where adding beats multiplying. Here harm is chosen on purpose. No rule that sees only how much each value gets can do better. [Judging each value by its own holdings](PULL.md#4-spite) can, at a price.

**The wrong humans.** Everything here protects the value the agent actually holds. If its idea of human good is satisfied by well-kept dolls, the dolls are protected. Error of this kind belongs in $w_h$, and nothing here says how large it is.

## 5. Can this be trained?

Writing down a better utility function is easy. These points bear on whether training could produce one. They are arguments and proposals, untested beyond the theorems cited.

**Ordinary training data may not distinguish it.** On any single convex menu, the geometric agent's choice also maximizes some weighted sum (`Best.prices`). `fitted_sum_betrays` gives a sum that fits perfectly when both values are equally productive. Raise the second value's productivity by any amount and the same sum gives us nothing. A system can therefore look right throughout training and hold the structure that betrays.

**Varying productivity and scale does distinguish it.** The geometric agent's division stays fixed when one value becomes ten times easier to satisfy. A sum swings to a corner. That is a cheap behavioral test and a possible training signal. It needs no agreement about utility units.

**Some training already has this shape.** Maximizing $\sum_i w_i\log q_i$ over probabilities gives $q=w$ (`split_best` with unit rates). So a model trained by log loss on a mixture of 99% one behavior and 1% another reproduces the mixture. Maximizing expected reward afterwards favors whichever scores highest. This suggests a hypothesis: *pretraining tends to leave values in proportion, and reward maximization is what turns a small one into a takeover*. Rewarding the logarithm of each outcome's human value would be the matching change to the second stage.

**An experiment.** Train small agents to divide a resource between two goals. Use a summed reward for one group and a floored logarithmic reward for the other, matched to behave identically at one productivity. Then test at productivities and resource totals never seen in training, and with a mistaken zero. The question is whether the constant share generalizes or was only memorized. If it is only memorized, this structure needs a training signal of a different kind.
