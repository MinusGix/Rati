# Markets in General, Exploitation and Caution

Many constructions here let predictors bet against each other: logical inductors, multiplicative weights, Bayesian mixtures, defensive forecasting, and lately the trackers that follow changing values. This note collects what they share, what it protects against, and what it does not.

Theorem names refer to `Rati/Market/` if no other place is given. Questions are marked as such.

## 1. One idea

A market **clears** if no round creates wealth: whatever happens, the gains of some traders are paid by the losses of others (`Basic.lean`, `Clears`). This is the only demand on the prices. It does not matter what is traded or how the prices are found.

- Nobody then ever holds more than all held at the start (`Clears.wealth_le`), so nobody beats the prices by more than the inverse of its share (`Clears.growth_le`). With a small tax that is handed out again, this holds from every moment on (`Clears.growth_from_le`).
- To show that prices have some good property, find a trader who would get rich if they did not have it, and give this trader a share. The property then holds up to the logarithm of the share.
- This always works (`every_property_has_a_trader`). Whatever is true on average of somebody who knows the true chances and says them, in every world, *is* a trader of this kind, and not only follows from one. Section 10 asks what this says about the people who make such forecasts.

There are two ways to make prices clear.

| Way | Examples | Theorem |
|---|---|---|
| Take the average, weighted by wealth | Bayes' rule, multiplicative weights, trackers, `Values/BayesianTeam.lean` | `weighing_clears`, `trackerRun_wealth` |
| Search for prices at which demand cannot win | logical induction, defensive forecasting | `exists_clearing_price` for one claim, `exists_unbeatable` for any number |

## 2. Averages can hide something very bad

A forecaster that is good on average can be wrong again and again in one place, and somebody who knows the place can use it. Three kinds of harm behave differently.

| Harm | Protection | Theorem |
|---|---|---|
| It repeats in an area we watch | Cheap: a logarithm of the area's share. The bound depends on the size of this area only | `guarded_profit_le`, `exists_unbiased_in_every_area` |
| It repeats in an area nobody watches | None. For every forecaster there is an exploiter that wins in every round | `unwatched_wins`, `contrarian_wins` |
| Once is too often | None from any record of good forecasts | `first_time` |

The list of areas may have no end (`EveryArea.lean`). If an area whose description has `l` bits gets the share `2 ^ (-l)`, its protection costs `l * log 2`, so harm is prevented in proportion to how simply its area can be described. The list may also be written on the way. If any procedure proposes an area in round `j`, the area is protected from then on, and the delay costs `log ((j + 1) * (j + 2))` (`discovered_profit_le`). What is lost before is not bounded.

For the third kind an agent has to be **cautious**: act only if every hypothesis that has not been refuted approves (`Caution.lean`).

- With probability at least `1 - δ` it then never does anything bad, in any round, including the first (`never_very_bad`).
- This costs only about `log (1 / δ)` rounds of holding back, if the danger shows in what can be seen meanwhile (`price_of_caution`).
- If it does not show, the agent can be held back for ever (`hidden_danger`). So it matters most whether there are safe ways to look.

## 3. What goes beyond Bayes' rule

In [Radical Probabilism](https://www.lesswrong.com/posts/xJyY5QkQvNJpZLJRo/radical-probabilism-1) Abram Demski argues that a rational change of belief need not follow Bayes' rule, since beliefs also change by thinking. What remains is that nobody can predict the changes, and that they come to an end. The post also says that every update is a Bayesian update for the right virtual evidence. In a market both statements become precise.

- **Wealth always follows Bayes' rule.** If traders make fair bets and no outcome creates wealth, then prices are the average belief and wealth changes by Bayes' rule (`clearing_is_bayes`). Here `p o * F o` is the belief of a trader whose bet multiplies its wealth by `F o`. But the belief may depend on the prices, and no belief needs to be fixed in advance.
- **Hypotheses may be silent.** Whoever has nothing to say believes the prices (`silent_belief`). A market follows each hypothesis where it speaks (`area_loss_le`). A Bayesian whose hypotheses all have to be complete can sacrifice an area for ever: in `mixture_sacrifices` the forecast for every third round gets worse and worse although one hypothesis is right there. If each of the two speaks only where it is good, all rounds are fine (`silence_protects`).
- **Beliefs may change by thinking.** A bet can pay the market's own price of the next day. Prices that clear are safe against every payoff, so also against this one (`Thinking.lean`). With some wealth that leans against the price, all squared changes add up to at most `1 / 2` for each question plus a constant (`exists_steady_pricer`). So nobody gains more from us if we think for longer. The price of a question that is never answered converges (`exists_thinking_pricer`).

Bayes' rule by itself excludes no change of mind (`any_change_is_bayes`). What excludes some changes is that others can bet on them.

## 4. Many open questions at once

With one question open, a price is safe because of the intermediate value theorem. Several questions that have to do with each other need prices that are found together (`ManyQuestions.lean`). All prices of a day are one point. What is still possible on day `t` is a set of such points: the averages over the worlds that have not been ruled out. The prices are chosen from this set so that the traders gain nothing together, whatever point of the set comes next (`Math/Unbeatable.lean`, from Sperner's lemma). They are chosen without knowing what will be learned (`openPrices_congr`).

- **Observing and proving are the same thing here.** Either way worlds are ruled out and the set shrinks. A linear relation between claims that holds in all worlds that are left holds for the prices from that day on (`price_eq_of_worlds`).
- **The number of open questions does not matter much.** All squared changes of the price of claim `i` add up to at most a constant that depends on its place `i` on the list. It does not depend on the number of days, or on what else is open (`many_questions`). All prices converge together, and their limit fits the worlds left on any day (`exists_final_prices`).
- **A logical inductor can be coherent on every day.** For every efficiency class some market meets the logical induction criterion, and its prices are averages over the plausible worlds on each day (`exists_coherent_inductor` in `LogicalInduction/CoherentInductor.lean`).

## 5. Surprising evidence

If `B` is observed, Bayes' rule asks that the new price of `A` is the old price of `A ∧ B` over the old price of `B`. For evidence with the price `0` this says nothing. So the market quotes a price for every claim given every other claim (`Quotes.lean`). Where the condition has the price `0`, this is a limit of ordinary conditional probabilities. Whoever buys `A` given `B` gets the money back if `B` turns out false. The stake need not shrink with the price of `B`, so the traders keep the quotes honest for unlikely evidence, too.

- **Learning follows Bayes' rule on average** (`learning_from_surprises` in `Surprises.lean`). When `B` is observed, compare the new price of `A` with the price that was quoted for `A` given `B`. In the direction of any signal on a list the differences add up to at most a constant plus a small part of the number of observations. How likely the evidence seemed does not appear in the bound.
- **Every day may bring a surprise** (`surprises_teach`). The observed evidence may have a price of at most `2 ^ (-t)` on every day `t`, and all this still holds.
- **One surprise allows any answer** (`any_answer_fits`). If a claim has the price `0` but is still possible, the prices of that day do not say what to believe given this claim. Everything is allowed that fits the worlds in which it is true. `law_only_is_ignorant` in `Math/NullSites.lean` says something similar about probability laws.
- **What one would believe settles, too.** Given any claim that is never ruled out, the price of `A` changes a bounded amount in total and converges, even if the claim has the price `0` all the time.

This is a form of what Demski says about foreseeable updates: "if you know how you're going to update, then your update had better be Bayesian". A signal is somebody who knows. The freedom that is left after a surprise is of the same kind as the freedom before any evidence: a constant for each signal, and nothing that lasts.

## 6. Shocks

What if something like this happens only once or twice? `Ladder.lean` is about what to believe then, and `Shocks.lean` about why it happened.

**What to believe.** For finitely many worlds, a plan for every surprise is always a *ladder*: the ordinary beliefs, behind them a second belief that counts only if the first fails entirely, then a third, and so on (`plan_iff_ladder`). So a shock hands over to beliefs that were there before.

- **Shocks are rare and final.** A certainty falls only to something that had the price `0` (`certain_stays`). Each time a whole level falls for good, so this happens fewer times than there are worlds (`shocks_lt`).
- **Only a shock shows the second belief.** People with the same ordinary beliefs agree about everything until then, whatever their plans are (`same_until_shock`).
- **Small prices work in the same way.** Keep a share `ε` for other beliefs. Evidence with an ordinary price well above `ε` does not wake them. Evidence whose ordinary price is far below `ε` times the price they give it hands over to them (`small_reserve`). A ladder is the limit of such reserves, each infinitely smaller than the one before.
- **Only what is to blame has to go.** Let worlds differ in which assumptions they break, and never break more than necessary. Then exactly those claims are safe, whatever else the plan says, that are true in every least explanation of the shock (`blame`). An assumption that no least explanation breaks stays certain. Everything else may still change completely, because a world that breaks a single assumption can be different in every other way.

**Why it happened.** Let each idea on a list have a share and give chances to events. The surprise at an event is the logarithm of one over its price.

- **It has two parts** (`surprise_split`): how far one changes one's mind, and how surprising the event remains for the ideas that one holds afterwards. With ideas that settle every question, as with proofs, the second part is zero. Telling ideas apart more finely moves surprise from the second part to the first (`finer_explains_more`).
- **Sudden insight needs a shock** (`price_le_of_insight`). One event can raise an idea from the share `s` to one half only if its price is at most `2 s`. Otherwise the idea has to climb through many smaller surprises. So beliefs that can never be shocked can never change suddenly, either.
- **The second part is bad luck plus what all the ideas miss** (`three_causes`). Bad luck is the surprise that also the true chances give.

| cause | who foretold it | what follows |
| --- | --- | --- |
| bad luck | nobody, not even the truth | nothing has to change |
| a false belief | an idea on the list with a small share | one changes one's mind |
| a missing idea | nothing on the list, but something that is not on it | shocks go on |

- **If the truth is on the list**, all surprises of a whole life that are not bad luck add up to at most its description length `log (1 / s)` (`avoidable_le`). **If it is not**, and everything on the list always differs from it by a margin, they grow in proportion to time (`unlisted_truth`).

One does not know the true chances, so one shock does not say which row one is in. Two tests need only one's own prices and a list.

- **Being converted again and again** (`conversions_refute`). If the truth is on the list, the chance that the share of an idea rises `n` times from `a` to `b` is at most `(a / b) ^ n / s`. So whoever goes back and forth should doubt the whole list.
- **Somebody foretold it** (`luck_has_no_author`). After the event one can always invent an idea that predicted it. It counts only as far as it explains the past better than its own description length. If the prices are right, no idea on any list written down beforehand does so by more than `log (1 / δ)`, except with the chance `δ`.

**Which idea is missing** (`MissingIdea.lean`). Somebody who keeps winning bets against us has an idea. Their bets define complete chances for what happens next, and their capital is exactly how much better these explain the past than our prices do (`winner_is_idea`). Every idea can bet in this way, and the bets define the same idea again (`idea_is_winner`). So an alarm is itself a missing idea, and one only has to read it. It is better than our prices, though it need not be the truth.

- **What repeated conversions say** (`revival_wins`). The winner is the trader who buys an old idea when it is out of favour and sells it when it is back. Their idea is: *once this idea has fallen out of favour, it is right until it is back in favour*. At each moment it says what an old idea or the old prices say. So what was missing is not a new prediction but a condition, *when* to believe which. Each conversion makes it better by the factor `b / a`, and after enough of them one is almost sure of it (`insight_of_conversions`).
- **Or both at once** (`both_wins`). Conversions have a second explanation. The missing idea can also be the *average* of the two ideas between which one goes back and forth. On every history it gains from each of their disagreements: if their log odds change by `Δ` in a round, it gains `log cosh (Δ / 2)` compared with the mean of the two. So whenever the two are level again, the average has beaten them both by the sum of these. After `n` conversions within `t` rounds this is at least in proportion to `n ^ 2 / t` (`conversions_speak_for_both`). So the faster one goes back and forth, the more speaks for believing both.
- **What they cannot say** (`blind_spot`). Suppose all ideas on the list see only some feature of what happens, and one of them is right about this feature. Then conversions are as rare as if it were entirely true. In `silent_and_wrong` both ideas are about the first entry of a pair and take the second for a fair coin. It is almost always the same, the avoidable surprise grows for ever, and no alarm rings.
- **Searching on purpose** (`search_ends`, `discoveries_le`). So somebody has to look elsewhere. Let watchers look at the prices and propose ideas, and adopt a proposal if it explains the past better by more than twice its description length plus `g`. This ends after finitely many discoveries. They are real: if only `x` is missing, `n` discoveries happen with a chance of at most `exp (x - g n)`, although one searches in hindsight.
- **What is reached** (`nothing_left`, `conversions_stop`). In the end no watcher explains the past much better. If revivals are among the proposals, the final prices go through only a bounded number of conversions, however long the past is.

So one's own changes of mind show one kind of missing idea, a new condition on old ideas. They do not show that all ideas overlook something, or that all are wrong in the same steady way. For that one needs a watcher who looks there.

**A posterior that never settles** (`RatiSLT/Analytic/MissingMix.lean`). Singular learning theory has its own picture of repeated conversions. Two regions of a model are equally good and predict differently. Then on almost every stream of data, each of them loses almost all of its share again and again (`never_settles`), however complicated the two regions are.

- **What is missing.** Here it is the average. That of the two best predictions is better than both, and better than every other region if the two are the best ones (`both_loss`, `worth_pos_iff`). If `Δ` is the difference of the two log likelihoods, it is better by the mean of `log cosh (Δ / 2)` per observation.
- **What it is worth.** This is at most an eighth of the variance of `Δ` (`worth_le`), and the same variance drives the swings. So small swings say that the average would help only little.
- **What the posterior loses.** On almost every stream the average beats the whole posterior at exactly this rate (`falls_behind`). A posterior bets that one of its regions is right for the whole stream. It does not combine them.

So going back and forth can have two reasons. Either the old ideas are right at different times, and the missing idea says when (`revival`). Or each of them always misses something that the other one sees, and the missing idea says both at once (`both`).

**When, or both at once?** (`WhenOrBoth.lean`, `UnseenCondition.lean`). How soon can one tell which of the two it is? Let the `gap` `q` say how much the two ideas disagree in a round. It is the average of `((p - e) / (p + e)) ^ 2`, between `0` and `1`.

- **What to compare** (`rule_vs_both`, `revival_vs_both`). On every history, a rule that says when to believe which idea beats the average by exactly half of the movement of the odds that it has caught, minus the gain of the average. So after `n` conversions from `a` to `b`, compare `n log (b / a)` with about an eighth of the squares of all moves. Long straight swings speak for "when", and jagged ones for "both".
- **A given rule is settled soon** (`soon_clear`, `too_soon_for_rules`). After about `1 / q` rounds, whichever of the two is right explains the past better, and no test can do it much sooner.
- **Both at once is a "when" that shows nowhere** (`unseen_coin`). Let an unseen fair coin decide afresh in each round which of the two ideas is right. Then everything that happens has *exactly* the chances that the average gives. No test can tell the two apart. Yet whoever finds a way to see the coin still gains between `q / 2` nats and `q` bits per round (`sight_mem`, `seeing_pays`). So that the average explains everything one has seen does not mean that no condition is missing.
- **A condition that lasts can be found** (`rounds_needed`). If the unseen condition changes only with the chance `s` from one round to the next, then it shows in how the outcomes of successive rounds go together. The number of rounds that one needs is in proportion to `(q + 4 s (1 - s)) / (q ^ 2 (1 - 2 s) ^ 2)`. This is about `1 / q` if the condition lasts at least that long, it grows with `s` if the condition changes faster, and it has no limit near `s = 1 / 2`.
- **Hindsight always finds a "when"** (`hindsight`). On every history some course of the condition explains the past at least as well as the average. So one has to charge for changes, about `log T` for each of them within `T` rounds (`description_le`). With this charge the right explanation wins, and nobody has to know the course (`switching_refuted`, `when_wins`).

So the two reasons are the ends of one scale: how fast the missing condition changes, compared with how fast the evidence for it comes in.

**What a shock destroys** (`WhatShocksDestroy.lean`). So far a shock was bad news for somebody who remembers everything. A limited mind remembers its past in the terms of its present ideas, and lets go of the rest as noise. Then a better idea comes and asks about the noise. What should one have kept? The obvious guess is: the anomalies, for they are what the next idea will explain. This is not safe, and no other fixed rule is.

- **Anomalies find ideas and cannot test them** (`anomalies_cannot_test`). Keep all cases in which the old idea was wrong, and even its own summary of all the others. A new idea that explains all anomalies may then be right always, or wrong in every ordinary case, and the memory is the same. To *find* the cause of a surprise one needs the anomaly and an ordinary case that looked alike (`surprise_finds_cause`). To *test* an idea one needs ordinary cases that nobody chose.
- **No fixed rule for what to keep is safe** (`fixed_rule_keeps_everything`). Let a mind answer from memory how often a later idea was right about its past, up to `ε`, whatever the past and the idea are. Then any fixed rule has to keep nearly everything. For 10,000 days with 1024 possibilities each and `ε` = 5 %, this is 85,000 of 100,000 bits. For a million yes/no days it is 531,000 of a million. This is about the worst case: some idea and some past fool the rule, and it is not said that the next idea will.
- **Keep some things for no reason** (`few_cases_are_enough`). If the cases are drawn by chance and kept whole, then 1060 of them are enough for the same 5 %, with 99 % certainty for each idea that does not depend on what was drawn. For the 10,000 days they take about 25,000 bits with their dates, and for the million yes/no days 22,000. (For a short past with little in it, it is cheaper to keep everything.) A mind can draw like this all its life without knowing how long it will live (`slot_eq`).
- **They also hold on to what one meant** (`what_you_meant`). Two meanings of a word may agree in all that one remembers, and yet have come apart in the past that one has forgotten. With 1150 cases that were drawn by chance, it is unlikely (1 %) that any of 1000 possible meanings fits all of them and is off in more than 1 % of what one has lived through. Meanings that agree in everything that has ever happened stay open for every memory.
- **A change of values costs its size** (`change_of_values`, `what_did_not_matter`). One may keep cases by how much they matter. If later some cases matter `l` times as much, one needs about `l` times as many cases to judge by the new lights, and fewer are not enough. What did not matter at all is gone. If one keeps half of the cases for what matters and half for no reason, one pays at most a factor of two for either (`two_reasons`).
- **Several minds keep more than one, if they differ** (`together_they_keep`, `together_sharp`). One mind that keeps a yes/no answer keeps at most one bit, summed over all unrelated later questions. `n` such minds can keep `2 ^ n - 1` bits if their answers are independent, and no more. Minds with the same ideas let go of the same things.
- **Chance is for ignorance, and it needs to be private** (`chance_is_for_ignorance`, `made_to_fit`). Whoever knew how likely each later idea is could do without chance. And whoever sees what one has kept can make up an idea that fits all of it and is right about nothing else. The same happens if one makes up an idea oneself, after looking, unless it comes from a list that was made before (`ideas_from_a_list`).
- **So keep two memories, and keep them apart.** One holds anomalies, to find ideas. The other holds cases that were drawn by chance, to test them. An idea that one made up from all anomalies depends on the past and not on the draw, so `few_cases_are_enough` applies to it. If one also uses the drawn cases to make up the idea, they are spent.

So a shock destroys two things: what happened on a given day, and whatever did not matter to us at all. It need not destroy the power to judge a new idea by one's whole past. But this power is not safe if one keeps only what one's present ideas pick out, be it what fits them or what does not.

The tools here are known: Hoeffding's inequality, Occam's razor in the sense of Blumer and others, importance sampling and reservoir sampling. What is new to this thread is the question that they answer. One limit matters most. The cases have to be kept *whole*, in words that do not depend on the old idea. If the old idea already decides what counts as a case, chance cannot help. In machine learning the evidence on this is mixed. Memories that are drawn by chance are a strong baseline, and some papers report that chosen ones forget less (Brignac and others, [paper](https://arxiv.org/abs/2308.01895); GCR, [paper](https://arxiv.org/abs/2111.11210)). (We have read summaries only.)

## 7. Where to look

What all ideas overlook has to be looked for. `WhereToLook.lean` asks whether there is a good order in which to try the features of a situation. A look at some of them is worth as much as it takes away from the average surprise at what happens.

- **Before the first discovery there is no good order** (`no_good_order`). One may choose where to look by any rule that uses all that one has seen. As long as one looks in the wrong places, one sees only noise, and noise does not say where to look. So on average over `n` possible truths, the chance to have found the actual one after `T` looks is at most `T m / n` if each look covers `m` of them.
- **Some truths are hidden together** (`leftover_together`). If an outcome says whether an odd number of `k` coins show heads, then a look at any `k - 1` of them shows nothing at all, and a look at all `k` shows everything. No partial success announces it. One has to try the groups, and there are `N choose k` of them (`search_together`).
- **Others have stairs** (`stairs`). Whatever one has found so far, a few further features together take away at least `g` of what is left. Then a search that always takes a step that pays arrives after at most `log (number of outcomes) / g` steps. Here each discovery does show where to look next: at what pays *now*, even if it did not pay before.
- **The highest step decides the cost.** With `N` features, a step of height `l` takes at most `(N + 1) ^ l` looks (`card_looks_le`). Many low steps are cheap, and one high step is expensive. For what is hidden together, the only step has the height of the whole group (`together_stairs`).
- **Conditions come second** (`conditions_come_second`). Let an idea be right only under some condition that is independent of what the idea looks at and does not change what happens *on average*. Then a look at the condition alone shows nothing (`condition_hidden`). In the smallest example the idea alone shows something, and after it has been found, the condition shows, too. So a natural place to look after a discovery is what decides when it is right.

This limits how much one can *look at*. Evidence is cheap by comparison. Whoever watches all `n` possibilities at once, each with the share `1 / n`, pays only about `2 log n` of surprise (`nothing_left`). So one can overlook something for very long although the evidence for it would be plentiful, because one would have to look at several things at once to see any of it.

The height of the highest step is close to the *leap complexity* of Abbe, Boix-Adserà and Misiakiewicz ([paper](https://arxiv.org/abs/2302.11055)). They conjecture that it also governs how long neural networks need to learn a function by gradient descent.

**Learning by descent, and learning by belief** (`Descent.lean`, `RatiSLTExamples/ProductCoin.lean`). Here are two learners that look at all features in every example. One follows the slope of its error. The other keeps track of all possible weights at once.

- **There is no slope before the last feature** (`agreement_le`, `slope_le`). If `k` features decide the truth together, a neuron agrees with it at most by the *product* of its `k` weights for them. So while the weights are small, nothing pulls. Features that have been found no longer count (`agreement_le_pow`), and so the height of the *next* step decides.
- **Descent waits** (`descent_waits`, `descent_arrives`). For `k ≥ 3`, starting from weights of size `ε`, it takes between `ε ^ (2 - k) / (2 ^ (k - 1) η)` and about `4 ε ^ (2 - k) / η` steps, where `η` is the step size. Nothing seems to happen for a long time, and then the insight comes suddenly.
- **Belief does not wait** (`belief_small`). From the same examples, somebody who keeps track of all weights is almost sure after about `11 k log (8 k)` of them, if their belief starts spread out.
- **The learning coefficient does not see the step** (`chain_exponents`). It is `1 / 2` for every `k`. So by Watanabe's formula this truth costs a posterior `1 / 2 log n`, whether two features have to come together or twenty.

So a sudden insight need not mean that the evidence has just arrived. Here it was there nearly all the time, and what took long was the search. Chen et al. ([paper](https://arxiv.org/abs/2310.06301)) suggest that behind each jump in training there is a jump of the posterior. This example agrees with that, but here the posterior's jump does not say *when* the learner will jump. That depends on the height of the step and on where the descent starts.

**Where features come from** (`Concepts.lean`). Since the highest step decides, it would help to have a feature that turns it into several low ones. Can one invent such features before one knows what they are good for?

- **Not out of nothing** (`one_look_tells_little`). Take any questions whose answers are fair coins before one looks, and let `R` say how much they are related: for each of them, its correlations with all of them add up to at most `R`. So `R = 1` if they have nothing to do with each other. Then a look that can show `m` different things tells at most `R (m - 1)` bits about all of them *together*, however clever the look is. This is sharp: a look at `l` coins answers exactly `2 ^ l - 1` unrelated questions completely (`looks_sharp`).
- **So inventing blindly does not help** (`looks_find`, `no_list_for_everything`). `T` looks answer at most about `T (m - 1)` of any unrelated questions, whichever features one invents first. A longer list makes the steps lower, and for the same reason there are more looks to try at each step. `blocks_suffice` gives a list for all sums of coins that reaches this limit up to a factor of about `2 l`, if one looks at `l` features at a time.
- **A concept can be good for many questions in two ways.** It can be a *summary* of related questions. What the answer to one question tells about another one depends only on their correlation `ρ`, and is between `ρ ^ 2 / 2` nats and `ρ ^ 2` bits (`answer_tells`). Or it can be a *building block*. Then it can serve questions that have nothing to do with each other, but at most about as many as there are ways to combine it with other features (`feature_opens`).
- **Good features are answers to easier questions** (`answers_become_features`, `step_by_step`). Somebody who keeps every answer as a new feature answers a question about `k` of `N` coins after `k` questions, with at most `k (N + k) ^ 2` looks at two features. Without the easier questions, `T` looks answer at most `T (m - 1)` of the `N choose k` questions of this kind, and no invention changes this (`all_at_once`). For `N = 100` and `k = 10` this is 121,000 looks against more than 16 billion looks at ten coins, if one wants to answer them all, and half of this for a fair chance to answer a given one.
- **One answer helps all relatives** (`relatives_help`). If two questions share a part, the first one may be very hard, and then the second one needs only the features in which they differ. Nobody has to find the shared part itself. So discoveries do come in families.
- **Descent profits, too** (`descent_arrives_two`). Two features at a time need only about `7 / (3 η) log (1 / (2 ε))` steps, instead of `ε ^ (2 - k)` for `k` features at once.

So what is the help that one gets from easier questions? Exercises that one invents for oneself, without a hint of what is coming, cannot replace them, because these are features out of nothing. What helps is that somebody *asks* the easier questions. Which questions they ask says where to look. This also says where to expect sudden insights: where a step is missing from the ladder, because nobody has asked the questions in between.

Two limits. The bounds count how many different things one looks at, and not how long one thinks. Whoever records everything and knows that the answer is a sum can solve equations instead. And the ladder here was built by somebody who knows the last question. The bound on a single look is a version of the *statistical query dimension* of Blum et al. ([paper](https://www.cis.upenn.edu/~mkearns/papers/sq-dnf.pdf)). That a curriculum helps networks to learn such sums was proved by Cornacchia and Mossel ([paper](https://arxiv.org/abs/2301.13833)) and by Abbe, Cornacchia and Lotfi ([paper](https://arxiv.org/abs/2306.16921)). They make the examples easier, and here the questions are easier.

**Who asks the easier questions?** (`WhoAsks.lean`). Often nobody has to. A world asks them itself wherever it shows its intermediate steps, and somebody who tries to predict everything they see, and not only what matters to them, gets the ladder for free.

- **Memory makes up for a missing concept** (`memory_makes_up`). Take any world, with any noise, and anything hidden in it, `z`. Questions come in any order, as many as one likes. Whoever remembers all answers is in total at most `unclear z` more surprised than somebody who sees `z` from the start. Here `unclear z` is what there is to learn about `z`, at most the logarithm of the number of its values. So a concept with 1024 values makes a difference of at most 10 bits in a whole lifetime.
- **A few answers stand in for the concept** (`few_answers_stand_in`). Of any list of questions, at most `unclear z / g` answers serve as well as `z` itself, up to `g` for each of the others. So one can *have* a concept as a few examples that one remembers, without ever having named it.
- **Count your mysteries** (`count_your_mysteries`, `few_hard_questions`). For the same reason at most `unclear z / g` questions are hard, in the sense that `z` would tell at least `g` about them that no earlier answer tells. For sums of coins: if all questions share `d` hidden concepts of any size, at most `d` of them are ever hard. Read backwards, the number of hard questions says how much is still hidden. If it grows without end, no single concept of bounded size is missing.
- **How one notices a missing step** (`linked_mysteries`). Suppose that one can answer neither of two questions, but that either would be easy if one knew the answer to the other. Then both lack the same thing. One can see this before one has solved either of them, and it says that one discovery will settle both.
- **How high a step is** (`hidden_steps`, `hidden_steps_sharp`). Let a world make each thing from at most `l` others, and let it hide `h` steps in a row. Then the next visible thing may need `l ^ (h + 1)` visible things at once, and there are worlds where it does. If it shows all steps, `l` are enough, and there are at most `n ^ (l + 1)` candidates to check for the first `n` things (`curiosity`). So sudden insights are to be expected exactly behind long hidden stretches.
- **It matters how often one looks, and more often is not always better** (`time_scales`). Take a row of cells in which each becomes the sum of itself and its right neighbour. Somebody who sees every `h`-th frame needs `2 ^ s` cells to predict one, where `s` is the number of ones of `h` in binary. Every eighth frame is as easy as every frame, namely two cells (`good_times`), while every seventh takes eight cells at once (`bad_times`). With every 1024th frame it is two cells, and with every 1023rd it is 1024. So hidden steps are harmless at the right scale, and at the wrong one the same world looks like noise.

Three limits. The first three points are about information and not about search: the surprise is that of somebody who knows how everything hangs together and draws all conclusions from what they remember. What they say is that no concept has to be *found* for this, only used. `linked_mysteries` and `few_hard_questions` are about sums of coins. And hidden steps and time scales are treated without noise.

The first point is the chain rule for entropy, and `card_origins` is a classical count by Glaisher. Others have seen the same pattern in learning. Wies, Levine and Shashua ([paper](https://arxiv.org/abs/2204.02892)) prove that showing the partial results makes a sum of coins learnable that is not learnable otherwise. Prystawski, Li and Goodman ([paper](https://arxiv.org/abs/2304.03843)) find that reasoning in steps helps where experience comes in overlapping local pieces. Israeli and Goldenfeld ([paper](https://arxiv.org/abs/nlin/0309047)) show that cellular automata that are hard to predict in detail can be easy to predict at a coarser scale.

**Finding the right scale** (`RightScale.lean`). If a simple world looks like noise at the wrong scale, what shows that one gets closer to the right one? There is no hint that always works. There are four kinds, and each needs something from the world.

- **Common parts** (`wrong_scale`, `right_scale_best`). Let a world repeat itself every `p` steps, with any noise, and let somebody believe in a beat of `h` steps. In the long run they learn *exactly* as much as from the greatest common divisor of `h` and `p`. So a wrong scale shows what it shares with the right one, and nothing else. It does not count how close the two numbers are.
- **So some scales can be found piece by piece, and others cannot.** If every prime factor of `p` shows something, one finds them one by one (`hint_divides`, `piece_by_piece`). For a bell that rings every 2310 steps it is enough to try 2, 3, 5, 7 and 11 (`bell_piece_by_piece`). But 2311 is a prime number. With this beat all wrong scales together show nothing, whatever the pattern is (`all_wrong_scales`), and 2310 is no better than 17.
- **Look briefly first** (`short_looks_forgive`, `sharpen_close`, `ladder_of_scales`). If what one sees changes smoothly, like a wave or the hand of a dial, closeness does count, but only for short looks. Over a short time all nearly right speeds look alike, and so a few guesses are enough. For a dial whose hand one can read, such a guess says how to count the turns over a longer time, and no search is needed for this. If each reading is right up to less than a sixth of a turn, and one waits twice as long each time, then each reading doubles the precision (`doubling_clock`). After 20 readings the speed is known up to about 3 parts in 10 million. The last of these readings alone would leave hundreds of thousands of possible counts.
- **Do not wait too long** (`how_long_to_wait`, `gap_hides`). If two speeds count as equal when they agree up to `η` of a turn, the next reading may come up to `1 / η - 1` times as late as the last one, and not later. For readings that are right up to 5 % of a turn this is 9 times. After a longer gap some wrong counts fit all data, however often one looks before and after the gap.
- **Rather too long than too short** (`bit_too_long`, `above_and_below`). In any world of cells, whoever looks `k` steps too far ahead pays at most a factor `m ^ k`, if a single step takes `m` cells. For this is a good step followed by `k` small ones. One step too short can be as bad as it gets: in the world of `time_scales` 1024 steps take two cells, 1025 take four, and 1023 take 1024. So one notices a good time from above, and not from below.
- **The same rule at another scale** (`twice_the_scale`). In that world somebody who sees only every second cell in every second frame sees a world with the same rule. Then whoever has found one good scale knows all its doubles.

So the surprising advice is to begin with *less* data, or with a *coarser* question. More data makes the right answer sharper, and for the same reason harder to hit. Somebody who begins with all data at once sees noise everywhere except at the right place, and this is the picture of a sudden insight: nothing was wrong with their beliefs, and no idea was missing, but there was no slope that led there. Shamir ([paper](https://arxiv.org/abs/1609.01037)) proves something like this for descent: for periodic functions the gradient says nearly nothing about the target unless one is already close to it.

Astronomers know the third and the fourth point well. Within one observation of a pulsar they can count its turns, and between two of them they often cannot, so they search over the possible counts for each gap (Freire and Ridolfi, [paper](https://arxiv.org/abs/1802.07211)). In quantum computing, phase estimation climbs the same ladder (Kimmel, Low and Yoder, [paper](https://arxiv.org/abs/1502.02677)).

Three limits. A scale alone is one number, and so a blind search for it is not long: with `N` scales it takes `N` looks. It becomes long if one has to find the scale and the right features together, since in the world of cells the right features at the wrong scale look like noise, too. The first point needs a long look, over a common multiple of both beats, and the surprise is that of somebody who knows the law. And the dial can be read directly, with errors that are bounded and not random. For a general wave it is only proved that few guesses fit a short look, and not that a guess that fits is close.

**Choosing what to ask** (`Asking.lean`). So far the learner only watches. Now let them set up a situation themselves and see what happens in it. This takes away most of what made insights sudden, but it needs a surprise to begin with.

- **A surprise leads to its cause** (`surprise_finds_cause`). Take two situations that go differently, in any world. Change half of the features in which they differ. If this makes the difference, the cause is among them, and otherwise it is in the other half. If they differ in `d` features, `log₂ d` such questions, rounded up, find a feature that matters. Nobody can do it with fewer (`halving_is_best`). This is how `git bisect` finds the change that broke a program.
- **Few surprises** (`few_surprises`, `few_questions`). Look at no feature at first. Expect what happened in an earlier situation that looked the same, and ask for the cause whenever this fails. If `k` of `N` features matter, *in any way*, then one is surprised at most `k` times, whatever comes and for ever, and asks at most `k log₂ N` questions in total. Besides, at most `1 + a + … + a ^ k` situations are new, if each feature has `a` values (`few_new_cases`). One never looks at a feature that does not matter (`learnt_relevant`).
- **Asking turns height into length.** It does not matter how many features have to come together. For a sum of 10 of 100 coins there are at most 10 surprises and 70 questions, while watchers need more than 16 billion looks to cover all such sums (`all_at_once`). Nobody can name the 10 coins with fewer than 44 questions (`sum_needs`).
- **Why it helps** (`watching_and_asking`). Watching a part of the coins tells nothing about the sum, since one averages over all the others. Turning over one coin and nothing else changes the sum each time. Asking holds fixed what watching averages over.
- **Watching is as good if the world changes one thing at a time** (`one_thing_changed`). Then each surprise names its cause without a question. So a slow world makes the experiments itself, and a jumpy one leaves them to us.
- **Before the first surprise, asking does not help** (`needles_stay_hidden`). If nothing ever happens except in one situation among `M`, then `T` questions notice this in at most `T` of the `M` cases, however one chooses them. So a surprise is not only bad news. It is the ticket that one needs to ask well.
- **A prime beat** (`returns_iff`, `leaps_find_beat`). By `all_wrong_scales` watchers get no hint of it. Now let somebody leap ahead and ask whether the world is as before. If they leap by the product of half of the candidates, one question halves the list. For the 1229 primes below 10,000 this takes 11 questions. The leaps are very long, though.

What does this say about shocks? For somebody who can ask, the number of shocks is at most the number of things that matter, and each shock pays with a discovery. Shocks without end mean that the same situation does not always go the same way, that something matters that one cannot set, or not alone, or that there is no end to what matters.

Limits. The same situation has to lead to the same outcome. With noise, errors add up at most (`noisy_answers`), and so one has to repeat each question until errors are rare, also those two that were the surprise. One has to be able to set each feature alone, and asking is free and changes nothing else. That `k log₂ N` questions find the features that matter is known from learning with many irrelevant attributes (Blum, Hellerstein and Littlestone 1995; Blais [describes](https://cs.uwaterloo.ca/~eblais/publication/blais-16/blais-16.pdf) how it is used). That passive learners profit if the world changes one thing at a time was shown by Bshouty, Mossel, O'Donnell and Servedio ([paper](https://www.cs.columbia.edu/%7Erocco/Public/dnfrw_final.pdf)). Zeller and Hildebrandt ([paper](https://www.st.cs.uni-saarland.de/papers/tse2002/tse2002.pdf)) isolate the causes of program failures in this way.

## 8. Multiplying instead of adding

Scott Garrabrant's [geometric rationality](https://www.lesswrong.com/s/4hmf7rdfuXDJkxhfg) takes expectations of logarithms. For beliefs this is what the market already does: the bet with the highest expected logarithm is one's own belief, and no other (`best_bet`). For acts it adds something (`Veto.lean`).

Let each hypothesis say which part of what matters is left after an act. On arithmetic average a hypothesis with a small weight is outvoted, even if it warns of ruin (`average_accepts_ruin`). On geometric average it has a veto, as strong as its weight times the logarithm of the loss. With weights that follow Bayes' rule:

- In every round, including the first, the expected logarithmic loss under the truth is at most that of a safe act divided by the starting weight of the truth (`expected_harm_le`).
- A false warning of a disaster of logarithmic size `M` holds the agent back for a number of rounds of the order of `log M`, if the outcomes tell it from the truth (`price_of_veto`). A threat that is exaggerated twice as much gains only a constant.

This is the cautious rule of Section 2 without a fixed level `δ`: the worse the disaster, the longer a hypothesis is listened to.

## 9. What this says about concepts

An area can be watched only if it can be named. When a learner splits a concept (`Values/AsymmetricSharedOntologies.lean`), the parts become areas that can be protected. Before the split, a loss in one part can be hidden by a gain in another, since only the average over the concept is kept.

Naming is cheap and learning is not. Watching `k` parts costs a term `log k`, while learning the values of all of them takes `k` times as many questions (`Values/SplitCost.lean`). The first keeps the errors in a part from adding up in one direction, and the second finds out what the part is worth.

Relations between concepts cost nothing once they are known. If every world that is left gives a concept the average value of its parts, so do the prices, on the same day. What is learned about one part then moves the price of the whole, without a trader who sees to it. A part that was thought to be empty still has prices given that something falls into it, and these were kept honest all along.

## 10. What a record can show

Somebody says every day what the chances are for tomorrow, and the record looks good. What does it show? `EveryProperty.lean` and `WhatRecordsShow.lean` answer this for all ways of looking at a record at once.

**Every good property is a trader.** Take any bounded number that can be computed from what was said and what happened in `T` rounds, for example how far off the forecasts were on rainy days. Call somebody *honest and informed* if they know the true chances and say them.

- **It is a trader, and nothing else** (`every_property_has_a_trader`). The number is at most `c` on average for the honest and informed in every possible world, if and only if some trader starts with `c`, makes only bets that are fair at the forecasts, and has at least this number in the end on *every* history. The trader is easy to describe: they always insure against how much worse the worst case gets.
- **An alarm is a trader, too** (`every_alarm_is_a_trader`). A test that wrongly accuses the honest and informed with a chance of at most `α` is a trader who never goes into debt and turns `α` into `1` whenever it accuses. So the recipe of Section 1 is complete: if no trader of this kind can be found, then the property is not one that honest beliefs have.
- **What is true on average can be promised** (`can_be_promised`). If the number varies continuously with the forecasts, there is a rule that keeps it below `c` on every history, for certain, without knowing anything. The reason is a small fact about a single round (`exists_safe_forecast`): some forecast is such that no outcome is worse than it expects itself. Many such promises can be made together, each at the price of its share (`many_at_once`, `nobody_wins_much`).
- **A jump needs a lot** (`jump_cannot_be_promised`, `any_record_can_be_faked`). If a test asks on which side of one half a forecast lies, then a rule without chance can be caught in every round. Whoever draws by lot what to say passes this test as well, and every other one that the honest and informed pass: on average, as closely as one likes, and whatever happens.

So good calibration, in whatever sense, shows no knowledge. It shows that somebody knows how to keep a record.

**When does a record show something?** Only if one knows something about the world beforehand. Let there be a list of possible worlds, finite or not, and let somebody claim to know which of them is real. A test is *fair* if those who know lose nothing on average. One unit is at stake. A *blend* is what one believes if the world was drawn by lot and one has not seen which.

- **Not to know the world is to know the worst blend** (`promise_iff`). Whatever can be promised for each blend by somebody who knows the blend, can be promised for all worlds by somebody who knows nothing but the list. So a test can make use of one thing only: that a blend is not itself one of the worlds.
- **The exact margin** (`margin_iff`). The most that a fair test can take from everybody who does not know the world is how far blends can be from all worlds. Here the distance of two worlds is the largest difference between the chances that they give to any event.
- **The best test** (`challenge`) is a bet again. Take the blend that is farthest from all worlds and let it bet against whatever is claimed. In words: *to show that you know this, win against somebody who knows only what such cases are like in general.*

| What one knows beforehand | What a record can show | Theorem |
|---|---|---|
| nothing, the chances may depend on the past in any way | nothing | `any_record_can_be_faked` |
| every blend of worlds is a world | nothing, and only then, if the list is closed | `shows_nothing_iff` |
| there are `k` worlds | at most `1 - 1 / k`, since one can guess | `guessing` |
| the same law holds in all rounds, `k` candidates | close to `1 - 1 / k` after enough rounds | `repetition_shows` |
| the same law holds in all rounds, endless candidates | close to everything after enough rounds | `knowledge_shows_in_the_end` |

For example, let a coin have one of 20 biases that are 5 % apart. After 19,200 throws some test takes at least 0.9 units on average, in some world, from everybody who does not know the bias, and nothing from those who do. This is what the bound gives, and fewer throws may be enough. If instead the bias may be anything and may depend in any way on the throws before, no number of throws shows anything. (An earlier version of this page said that this is so whenever the bias may be different in each throw. That was wrong, as Section 11 shows.)

What does this say?

- **Length alone is not what counts.** One also has to know something about the world. This knowledge cannot come from the same record, since among all worlds whatever no record shows anything. So every time a record convinces us, something else did part of the work.
- **Only definite claims can be tested** (`blends_show_nothing`). Whoever may say "the bias was drawn by lot, and I have not seen it" passes every fair test. This is no loophole. Somebody who knows only the blend and says so is right, and then there is nothing to catch. What a test catches is a definite claim that somebody has no reason for.
- **For helpers.** Somebody may foretell very well what a person will say, and the record shows that they know *this* person only as far as it beats the best forecasts for people like them in general. It shows nothing if anything at all counts as a possible person. If the questions change the person (`Values/MadeOrFound.lean`), the law does not stay the same, and the last two rows of the table do not apply. Section 11 says what is left then.

Three limits. A record here has an end. For records without an end Sandroni and Shmaya ([paper](https://arxiv.org/abs/1305.4421)) give a test that catches everybody who does not know, for all worlds in which the order of the outcomes does not matter, although every blend of such worlds is again one of them. So the step from long to endless changes the answer. Second, whoever fakes a record knows the test and has unlimited time. Nothing is said about how hard it is to compute what to say, and if this is hard, a record may show more. Third, the margin is an average in the worst world, and not a statement about the world one is in.

What was known: the trader behind each inequality comes from mathematical finance (Beiglböck and Nutz, [paper](https://arxiv.org/abs/1401.4698)). That every test which the truth passes can be passed without knowledge is due to Sandroni ([2003](https://link.springer.com/article/10.1007/s001820300153)). Olszewski and Sandroni ([paper](https://economics.sas.upenn.edu/sites/default/files/filevault/working-papers/08-015.pdf)) have it for closed lists of worlds that contain their blends, and note that two worlds that are far apart leave only a guess. Foster and Hart ([paper](https://arxiv.org/abs/2210.07169)) tell the cases that need chance from those that do not. The distance of blends from all worlds as the measure of what can be tested, and the likelihood test against a blend, are due to Pomatto ([paper](https://econtheory.org/ojs/index.php/te/article/viewFile/20210129/29620/850)), whom an earlier version of this page did not credit. New here is at most that this distance is the exact margin also where it is not near one. (We have read the theorems of Olszewski and Sandroni, of Sandroni and Shmaya and of Pomatto, and only summaries of the others.)

## 11. Worlds that change

Section 10 has two extremes. If one unknown law holds for ever, a long record shows everything. If the chances may depend on the past in any way, it shows nothing. Most things are in between: the weather, a market, a person. What does a record show if the law changes? This is worked out in `ChangingWorlds.lean`, `SlowWorlds.lean`, `ShortMemory.lean` and `RoundByRound.lean`.

**Change does not hide ignorance. Response does.** Somebody who does not know the world still learns, and their beliefs move with what happens. So a belief that learns looks exactly like a world whose chances respond to the past (`exists_learner`). Where every such world is possible, ignorance has a place to hide. Where the law changes only for reasons of its own, it has none.

| How the chances may move | What a record shows in the end | Theorem |
|---|---|---|
| not at all | everything | `unchanging_shows` |
| in any way, but not in response to what happens | everything | `not_responding_shows`, `drift_shows` |
| in response, by at most `ε < 1` per round | everything, for every such `ε` | `slow_shows` |
| in response to the last `k` outcomes only, in any way | nothing up to `k + 1` rounds, everything in the end | `nothing_within_memory`, `forgetful_shows` |
| in response, within a closed set of laws that does not contain its blends, such as 20 biases | everything | `responding_iff` |
| in response, within a set of laws that contains its blends | nothing | `responding_shows_nothing` |

- **Nothing or everything** (`nothing_or_everything`). If a world can start afresh at any time, there is no third case. Either no record shows anything, however long, or everything shows in the end. The reason is that small differences multiply: if some blend can be told from all worlds just a little, one repeats it (`blocks_show`).
- **Every speed limit is enough.** One might expect that worlds begin to hide ignorance at some speed. They do so only without any limit. For beliefs must sometimes jump: what one held for nearly impossible happens, and now one is nearly certain of it. A limit, however generous, forbids just that.
- **But it takes time.** With a limit `ε`, `n + 1` rounds show at most `1 - ε ^ n` (`canShow_slow_le`). So what counts is the number of rounds times the room `1 - ε` that the limit leaves. With three outcomes or more, a fixed multiple of `1 / (1 - ε)` rounds is enough (`slow_rate_three`).
- **Yes and no hide better.** With two outcomes it takes about `1 / (1 - ε)²` rounds, and no test gets by with much fewer (`canShow_slow_bool_le`, `slow_rate_two`). If only yes and no can happen, then only an outcome that one thought unlikely can move the belief in it by more than the world itself may move. With a third outcome, something quite ordinary can be a sign of what one thought nearly impossible. If at most 1 % is left (`ε = 0.99`), it takes at least 36,000 yes/no rounds to show 0.9 of a unit.
- **Records have to be longer than memory.** Let the chances depend in any way on the last `k` outcomes, and otherwise change as they like. Then `k + 1` rounds show nothing at all (`nothing_within_memory`). One round more, and it begins: `j * (k + 2)` rounds show at least `1 - √½ ^ j` (`forgetful_rate`). For whoever learns still counts what the world has long forgotten. One shows them a sign, waits until it is forgotten, and asks again.
- **Change even helps** (`change_helps`, `canShow_unchanging_le`). A coin with one unknown bias for ever shows at most `1 - 1 / (n + 1)` after `n` throws, since whoever does not know the bias can learn it, and then knows it nearly as well. A coin whose bias may change by a half or more in each throw, without responding, shows at least `1 - √½ ^ k` after `4 k` throws (`drift_rate`). That is 0.9 after 28 throws. Who does not know a law that keeps changing is never done.

**Day by day.** So far somebody says at the start how the world goes on after every possible past. Real forecasters only say what they expect for tomorrow, and may use what has happened since. Is this enough?

- **Yes, if the record shows by itself when a claim is impossible** (`round_by_round`). Then two questions are enough. Could a possible world have had these chances? And did what happened surprise the forecaster much more than somebody who knows only what such worlds are like? With a speed limit one can see whether the forecasts kept to it, so this covers all slow worlds (`slow_shows_round_by_round`). It also covers chances that respond within few laws (`responding_shows_round_by_round`).
- **Otherwise the usual test fails.** If the chances may change but not respond, nothing in a record shows that a forecast made use of the past. Whoever says each day what the blend believes is never more surprised than the blend, and passes every comparison of likelihoods with it (`claimed_told`).
- **But another test works** (`change_shows_round_by_round`). Let the outcomes come in pairs of equals, and nobody knows before which. Whoever knew the chances expected this pair. Whoever learns from the first half is surprised by the first half. A test that weighs both catches them: after 86 daily forecasts it accuses those who know in at most 5 % of the cases, and in some world those who do not in at least 95 %.

What does this say?

- **Ask whether the world listens.** The question for a track record is not whether things were stable. It is whether the chances may have reacted to what happened, and how strongly. An expert on something that changes for outside reasons can be tested. An expert on something that reacts can say after every outcome that the situation is now a different one, and no record refutes this if any reaction is possible.
- **Forecasts about people are of the hard kind.** People respond to what happens, and to forecasts. So a record about a person shows only as much as one is willing to say beforehand about how fast this person can change, within which range, or how far back things still matter to them. This is a place to look for such limits, and not for longer records.
- **The limit itself has to be known.** It does not help to know only that there is some limit, or that the world forgets at some time. Then no record shows anything, however long it is (`unknown_limit_shows_nothing`, `unknown_memory_shows_nothing`). As before, this knowledge cannot come from the record.

Limits. All this is about the worst possible world, with finitely many outcomes, and nothing is said about computing. The constants are far from best, and for small `ε` the bounds are weak, although this is the most common case. A limit per round is also only one notion of steadiness. Changes that are rare but large are not covered: they have no speed limit.

What was known: that closeness measured by square roots multiplies over rounds, also for blends, is an old tool of Le Cam and Birgé. Families of worlds that one may leave for one another at any time are called rectangular (Epstein and Schneider) or fork-convex (Ramdas, Ruf, Larsson and Koolen, [paper](https://arxiv.org/abs/2102.00630)), if they contain their blends. For records without an end Pomatto shows that Markov processes with a fixed rule can be tested, and also worlds in which the past matters less and less. The second nearly contains `not_responding_shows`. So part of the main point was known: what counts is how long the past matters. Olszewski and Sandroni ([paper](https://economics.sas.upenn.edu/sites/default/files/filevault/working-papers/08-014.pdf)) show that daily forecasts never suffice if nothing is known about the world. Pomatto remarks that the likelihood test needs only daily forecasts, which is so if the forecaster is bound to have a possible world in mind. What we have not found in the literature are tests for slowly changing laws, the bounds for speed and memory, the difference between two and three outcomes, and the alternative of `nothing_or_everything`. We did not search it completely. (Of Le Cam, Birgé, Epstein and Schneider we know only what others write about them. Of the papers by Ramdas and others and by Olszewski and Sandroni on daily forecasts we have read only parts.)

## 12. Questions

What is missing from nearly all of the above, as a check on new questions:

- **The picture never changes.** The situations are fixed beforehand, and every new idea can be expressed in them. Some shocks show that a question made no sense.
- **The learner has no size.** It remembers everything, and often knows the law. In this thread only `WhatShocksDestroy.lean` limits what it keeps, and nothing limits how long it thinks.
- **Nothing is at stake.** Shocks are measured in bits, except in `Caution.lean` and `Veto.lean`.
- **Nobody else is there.** The world does not respond, and nobody teaches, hides or changes along.
- **The learner is not in its own picture.** It never finds out anything about itself.


1. **Computing the prices.** The prices for infinite lists exist by the intermediate value theorem. Only finitely many traders are present in each round, so a rational search with small errors should do. For many claims at once, such a search has to stay among the averages over the worlds that are left, and knowing that set is itself hard.
2. **Who proposes new areas?** Any procedure may, and its proposals are then protected. Which procedure finds an area soon after somebody starts to win in it? For areas in a language one can list them all. For a new concept one cannot.
3. **Caution inside the prices.** A gap between buying and selling prices could widen where little evidence has been staked. Is acting on the worse price then the same as acting on unrefuted hypotheses?
4. **Exploiters that influence the payoffs.** Here payoffs do not react to prices, except for the market's own next price. `PerformativeOmniprediction.lean` treats such reactions for calibration.
5. **Where assumptions come from.** `Ladder.lean` is given a list of assumptions and finitely many worlds. Is there a good list for a market over sentences, and can its quotes be made to follow a ladder? With infinitely many worlds there may be no first level and no end of shocks.
6. **What counts as a case.** By `WhatShocksDestroy.lean` a few whole cases save most of the past for later ideas. But what if the old idea has decided what a case is, or which parts of it are written down? How raw can a memory be, and what does a shock destroy if it changes the cases themselves?
7. **Asking at a price.** In `Asking.lean` questions are free, answers are reliable, and one can set each feature alone. When is a question worth its price, if the answers are noisy, if some causes are likelier than others, or if one can only pull levers that change several things at once? And where should one look for the first surprise?
8. **Conditions that depend on what happens.** In `UnseenCondition.lean` an unseen condition changes by chance, and one knows how often. What if it reacts to the outcomes, or to what one predicts? And which feature is worth looking at to see a condition that does not show in the outcomes?
9. **Acts that change what is observed.** In `Caution.lean` and `Veto.lean` outcomes do not depend on the act. If refusing means seeing less, a veto can protect itself from being refuted.
10. **Records that are hard to fake.** By `any_record_can_be_faked` a good record shows nothing if anything may happen. But the rule that fakes it may take very long to compute. Which tests can somebody with limited time not pass without knowledge? This is the question that logical induction asks about traders, seen from the other side.
11. **Two who disagree.** In `WhatRecordsShow.lean` one person is tested alone. If two make forecasts for the same events and one of them knows, how much sooner does it show who?
12. **Worlds that change very slowly.** For small `ε` the bounds of `SlowWorlds.lean` are weak. Learners of a slowly changing law cannot know it better than up to about the third root of `ε`. Does a record then show who knows after about as many rounds as it takes to see such a difference, and with which constant?
13. **Rare jumps.** A world that changes seldom, but then by any amount, has no speed limit. If it may jump once in a hundred rounds in response to what happened, what does a record show? And if it is only known that jumps are rare on average?
14. **When are daily forecasts enough?** `round_by_round` needs rules that can be seen in the record, and `change_shows_round_by_round` manages without them if the chances do not respond. Does it also work for worlds that forget after `k` rounds? Is there a family of worlds for which claims made at the start show everything in the end, and daily forecasts nothing?
