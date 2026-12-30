# What to believe about what you will never do

**Status: the bet has been tested twice and failed twice, usefully.** The first version was false (section 8). The repaired version fails at Newcomb (section 9), and shows what kind of question the missing datum is. Section 10 answers why the hand and the code come apart, and section 11 proposes a rule for updating inside null regions. **Section 12 shows that this rule fails for some of them**, and what has to be added. Claims A and B are proved on paper only. The two theorems of section 9 are in Lean. Section 6 separates what is proved on paper from what is argued and what is guessed.

## 1. The example

An agent may take \$5 or \$10. It has settled on the \$5, with certainty. It asks what would happen if it took the \$10. The answer it needs is $P(\text{get } 10 \mid \text{take } 10)$, which is $0/0$.

In [Decision.lean](../../Rati/LogicalInduction/Decision.lean) the blank is filled with $0$. The agent then takes \$5 forever, and no trader can profit from its mistake (`obstacle1_greedy_spurious_trap`). A bet about the \$10 is called off every day.

Call the missing answer the *belief at zero*. Where could it come from?

## 2. It cannot come from the probabilities

Suppose the belief at zero uses only the probability law. Two descriptions of the world that differ only by splitting an impossible outcome into finer impossible outcomes then look alike. The answer should not depend on which one we wrote down.

**Claim A.** *Take a rule that assigns to each finite law and each null event a nonempty closed convex set of laws on that event. If it respects every merging of null outcomes, it always answers "any law at all".*

*Proof.* Split the $k$ outcomes of the event into $N$ in total. The rule gives some law $p$ on those $N$. Pick a target outcome. Send the $k-1$ least likely pieces to the other $k-1$ outcomes, one each, and everything else to the target. The merged law puts at least $1-(k-1)/N$ on the target, and it must be an allowed answer. Let $N$ grow. The set is closed, so it contains certainty of the target. The target was arbitrary and the set is convex, so it contains every law. ∎

So no rule gives a *single* answer, unless the null event has only one outcome. Something other than the law has to be supplied, or the honest belief is total ignorance. This is where imprecision could come from, instead of being assumed.

## 3. The proposal: say where the choice could have wobbled

A **site** is a place where the agent's choice could have come out differently: its hand slips, or its code is different. Each site $i$ has a law $Q_i$ for how the world goes if the wobble happens there. Let site $i$ wobble independently at rate $\varepsilon_i$, and let all the rates go to zero.

> **Definition.** The belief at zero on $E$ is the set of all limits of $P_\varepsilon(\,\cdot \mid E)$, over all ways the rates can vanish.

**Claim B.** *If each site can reach $E$, the belief at zero is exactly the set of mixtures of the laws $Q_i(\,\cdot \mid E)$.*

*Proof.* Two wobbles at once are negligible beside one. The conditional law is therefore close to the average of the $Q_i(\cdot\mid E)$ with weights proportional to $\varepsilon_i Q_i(E)$. Choosing the rates gives every set of weights. ∎

So:

* **One site gives one answer**, however the rate vanishes.
* **With several sites the relative rates are the whole answer.** Nothing else is left to decide.
* **Several sites give a set with at most that many corners.** The ignorance is about which part of the agent slipped.
* It agrees with Bayes at positive probability. It survives merging of outcomes, and narrowing to a smaller event that every site can reach.

## 4. Five-and-ten under each candidate

| Candidate | Belief about taking the \$10 | What the agent does |
| --- | --- | --- |
| Bayes | $0/0$ | whatever the default says |
| Popper function, lexicographic law, or a fixed backup law | anything we care to put in | whatever we put in |
| All limits, if "take 10, get 0" is a possible world | worth anywhere from 0 to 10 | cautious: \$5 forever. Hopeful: \$10 |
| All limits, if every possible world obeys the rules of the game | worth 10 | \$10 |
| Random part only, null events removed | the action no longer exists | cannot ask |
| Hand wobbles, or code wobbles | worth 10 | \$10, and stays there |

Two lessons.

**Honest ignorance plus caution rebuilds the trap.** Hypothesis 3 is not enough alone. Worst-case choice on a set of all limits takes the \$5 forever.

**The set of possible worlds does much of the work.** It must keep the worlds where the agent takes \$10, although the agent will not. That is the condition in `counterfactual_li_escapes_obstacle1`. If the agent proves from its own code that it won't take the \$10, and deletes those worlds, every answer is acceptable again (`self_knowledge_vacuity_collapse`).

## 5. Where the sites disagree

**Newcomb.** A predictor reads the agent's code, then fills a box with \$1,000,000 if it will take only that box. The other box always holds \$1,000. Let $t$ be the share of wobbles that happen in the code, before the prediction. The rest are slips of the hand, after it.

* If the agent takes both, then "had I taken one" finds the box full with probability $t$.
* If it takes one, then "had I taken both" finds it full with probability $1-t$.

Either way, taking one box is better exactly when $t > 1/1000$. At $t=0$ this is the causal answer, at $t=1$ the functional one. **The two theories are the two ends of one segment.** Choosing a single site here *is* choosing between the theories. So sites say where the disagreement lives. They do not settle it. Exactly one of the two choices is stable, except at the threshold.

**Troll Bridge is the hard case.** Crossing is worth $+10$, staying $0$. A troll destroys the bridge ($-10$) if the agent crosses by a slip and not by design. For an agent that stays, crossing looks worth $10t - 10(1-t)$, which is negative when $t<1/2$. An agent that crosses by design gets $+10$. Below one half *both* choices are stable, so an agent that begins by staying is trapped again. The trap is not always an artifact of $0/0$.

## 6. What is established

* **Proved on paper, and checked in exact arithmetic on examples:** the Newcomb threshold, the two stable choices at Troll Bridge.
* **Proved in Lean:** Claims A and B, as `law_only_is_ignorant` and `belief_at_zero_eq_mixtures` in [NullSites.lean](../../Rati/Math/NullSites.lean). Claim B holds whatever happens when several sites wobble together. Also `bridge_price_free`, `newcomb_undecided` and `sites_agree_iff`, in [ChoiceSite.lean](../../Rati/LogicalInduction/ChoiceSite.lean).
* **Checked in Lean, but not in the repository:** exact prices resist every trader (section 8).
* **Argued:** that sites are a useful way to describe the extra datum.
* **Guessed:** that physical structure usually narrows the sites.

**What is probably not new.** Claim A is close to Walley's representation invariance, and to the *representation insensitivity* of [de Cooman, Miranda and Quaeghebeur](https://bellman.ciencias.uniovi.es/~emiranda/rep-insens.pdf). I have read only summaries of that work. Limits of positive laws are how game theorists define [consistent beliefs](https://economics.uwo.ca/people/streufert_docs/characterizingconsistency.pdf) off the path of play, and [Halpern](https://arxiv.org/pdf/cs/0306106v2.pdf) compares Popper, lexicographic and non-Archimedean versions. Claim B is an easy result of that kind. [Troll Bridge](https://www.lesswrong.com/posts/5bd75cc58225bf0670375546/passing-troll-bridge) is a known problem.

**What may be new.** Using A to say that an extra datum is unavoidable, B to say how little is enough, and the segment between causal and functional choice. One search found no earlier version of the segment. That is weak evidence.

## 7. What LocaleLean already says

[LocaleLean](https://github.com/MinusGix/LocaleLean) treats conditioning at zero for infinite observations, with Lean proofs. I have read its pages, not its proofs.

**It varies something else.** There the law is fixed and the *reports* shrink to a null region. Here the event is fixed and the *law* moves. The difference matters. If an action is one of finitely many and has probability zero, no report of positive mass shrinks to it. The approaches of `LIMITING_PRICES.md` do not exist for it, so its theorems do not apply directly to five-and-ten.

**The two pictures agree on the outcome.** In its dense example every law can be imitated by some approach. That is the ignorance of Claim A, reached by another road. Its general criterion says which laws survive: those that give positive mass only to opens that meet every report in positive mass. A restriction on what is possible is what limits the answer, as in section 4.

**The random part does delete the action.** A faithful law has no nonempty null opens (`PROBABILITY_ZERO.md`), and the action is an open. This confirms the fourth hypothesis. The null regions that survive there are not opens, and they carry no law of their own. A site law $Q_i$ must therefore live on the ambient space.

**It asks our question.** `LIMITING_PRICES.md` ends by asking which limits survive when the ways to approach are restricted. For finitely many independent sites, Claim B answers the finite version: the mixtures of the site answers.

## 8. The bet, corrected

**The first version.** I bet that a market learns the value of an untaken action if the mechanism behind it also runs in events that do happen. **That is false.** The hub thread found the counterexample. Let the only plausible world be the actual one, and set every price equal to the truth there:

```lean
theorem exact_prices_resist {Φ : Type*} (truth : Φ → ℚ) :
    IsLogicalInductorStream (WorldStream.const (Set.univ : Set Unit))
      (fun _ c => truth c) Set.univ (fun _ c => truth c)
```

I compiled it too, with standard axioms only. It is not in the repository. Its proof is the one inside `obstacle1_greedy_spurious_trap`, which never uses the five-and-ten. The market prices the mechanism correctly, but "10 if I take 10" and "I take 10" both stay at $0$. The knowledge is there and the ratio does not read it.

**What was missing is a bridge.** Suppose others have put 10 into the mechanism and received 10. To use this, the agent needs "if I took the \$10, that same mechanism would run on it". Call this a *bridge* from its act to the mechanism. It is not a fact about anything that happens. Two worlds can agree on every event and differ in the bridge. The market above is then the same in both, and so is any answer computed from its prices. It is wrong in one of them.

So the first danger in my original list has partly come true. **What happens never determines the site by itself.** Something must be assumed.

**The repaired bet.** Ask how *little* must be assumed. Let the agent start with a class of possible bridges. Each says what every action would feed into the mechanism, including the actions it does take. Events can refute some of them.

> The value of an untaken action can be learned exactly when all the bridges that nothing refutes agree on it. Otherwise the belief at zero is the set of values they give.

One assumption could then serve many actions, and be tested on the actions that are taken. The market half should follow from `counterfactual_li_escapes_obstacle1`, taking the unrefuted bridges as the plausible worlds. The refutations would supply the settlement that theorem assumes. That half is probably not deep. The content is in which bridges evidence can never separate.

**The first test is Newcomb.** "My hand could have slipped" and "my code could have differed" agree about everything an agent that never wobbles will see. If that holds up, *no evidence available to such an agent decides between causal and functional choice*. Section 9 gives the outcome.

**What would prove the repaired bet wrong, or not worth having.**

1. **The class of bridges does all the work.** If a natural class is always so small that the answer was assumed, or so large that nothing is learned, the counterfactual has only been renamed.
2. **The classes are arbitrary.** Two equally good descriptions of one physical agent give different sets.
3. **The set is too wide to act on.** In Newcomb the corners disagree, and in most problems that matter they may.

I am less confident in this than I was in the first version. The first item is still the most dangerous.

## 9. The test on Newcomb

I expected the two bridges to be rival hypotheses that evidence cannot separate. **They are not rivals. Both are true.**

Take an agent that settles on both boxes but wobbles, and let every slip be visible. The record will show that when its hand slipped to one box, the box was empty. When its code differed, the box was full. Nobody disputes either statement, or how often each happens. A causal and a functional theorist can share one complete model of the world. They disagree about which of the two statements answers "what if *I* had taken one box?".

So wobbling does not help, and I was wrong to suggest it would. Such an agent can learn $t$. That tells it what usually follows when it finds itself with one box and cannot see why. It does not say that this is the number to choose by.

**No market settles it.** Take two worlds that agree on every claim about what happens, as complete a record as you like. Let them differ only on "had I taken one box, it would have been full". Hold the price of that claim at $q$, and price everything else at the truth.

> `bridge_price_free`. The market resists every trader exactly when $0<q<1$.

One box is recommended when $q>1/1000$. So one unexploitable market recommends one box, and another recommends both (`newcomb_undecided`). The theorem assumes that nothing in the record bears on the claim. That assumption is argued in the paragraphs above, not proved.

**When does the choice of site not matter?**

> `sites_agree_iff`. The hand and the code give the same answer in every case exactly when the world sees the code only through the act.

In five-and-ten nobody reads the code, so the sites agree. In Newcomb and at Troll Bridge somebody does. The theorem is simple, and close to what the literature on functional decision theory calls a fair problem. It tells us where to look: *the sites disagree only because the agent has been read*.

**So there are two questions, and only one is about the world.**

| | What follows a wobble at this site? | Which site is mine? |
| --- | --- | --- |
| Kind of question | a fact about the mechanism | not a fact in the model |
| Can evidence bear on it? | yes, if the mechanism also runs elsewhere | no |
| Matters when | always | the agent has been read |

**A way round the second question.** Step back to an earlier choice: which program to install. If the world reads the installer only through the program it installs, the theorem applies one level up and the sites agree again.

* In Newcomb, both sites say to install a program that takes one box.
* At Troll Bridge, both say to install a program that crosses by design. This also frees the agent that was stuck in section 5.

This is not new. It is the case for committing in advance, and Rati already has the causal agent's wish to do so (`cdt_dynamic_inconsistency_precommit`). What the theorem adds is the exact condition. **It fails if somebody read the installer first.** Then the two sites disagree about the installation too, and stepping back again helps only if there is a choice that nobody had read.

**Verdict on the repaired bet.** Its statement survives, but at Newcomb it says nothing: both bridges stay forever, because evidence was never the way to choose between them. The danger I listed first has come true there. At this point the fine structure of probability zero had given a diagnosis, and not a better rule for updating. Section 11 tries again.

## 10. Why do the hand and the code come apart?

Partly because I modelled them that way. Three things are held to be certain.

1. My code is what it is.
2. My act is what my code outputs.
3. I take both boxes.

"What if I took one?" denies the third, so one of the others must go. A slip of the hand gives up the second. Different code gives up the first. **At probability zero we choose what to give up, and the law does not say.**

The causal theorist *does* believe in the link between code and act. They let it break in the counterfactual, because they hold the past fixed, and the box was filled in the past. The functional theorist holds the link fixed, and lets go of what the past contained.

**The wobble treats the two as equals, and they are not.** A slip is something that happens to an agent. It is not a way of choosing. While the agent is still working out what to do, it has not yet concluded that it takes both boxes. The output of its code is unknown, the link is intact, and "I take one" has positive probability. The box is then full if it takes one. The $0/0$ appears only when the agent treats its own decision as already settled.

This softens section 9. Evidence still does not choose the site. But an agent that keeps "my act is what my code outputs" as part of what it knows has only one site left. A causal theorist can still refuse, and say that what I know now need not be kept when I ask what would have been.

## 11. A rule for null regions: keep the odds

*The third row of the table below is a correct theorem and a bad way to update. See section 12.*

Suppose the link has never failed, and never will. If slips have any fixed chance each day, this has probability zero. It is a null region: the days on which code and act agree, forever. LocaleLean studies the same region for two coins, as the diagonal of a pair of streams.

What should we believe inside such a region? [LocaleLean shows](https://github.com/MinusGix/LocaleLean/blob/master/docs/CONDITIONING_AT_ZERO.md) that shrinking reports can give opposite answers. Here is a principle that needs no reports.

> **Keep the odds.** Take two histories of the same length. Suppose the prior predicts the same future after both, and that the region allows the same continuations after both. Then learning the region does not change the odds between them. A history that the region rules out gets zero.

If the region cannot tell two histories apart, learning it is no reason to favour one.

**What it gives.** The first row holds for every prior. The others are for a prior with independent observations.

| Region | Belief | Lean, in [NullBelief.lean](../../Rati/Math/NullBelief.lean) |
| --- | --- | --- |
| Positive probability | Bayes' rule satisfies the principle | `bayes_keepsOdds` |
| "This rule never fails" | exactly the prior restricted, day by day, to histories that obey the rule | `always_belief` |
| Untouched by any finite change | exactly the prior | `tail_belief` |

* **The link.** Inside "act and code always agree", the hand slip is gone. With any prior that gives one-boxing code a chance, one box means a full box.
* **The dense null region.** In the rare-block game of LocaleLean, some region of probability zero allows *every* law to be imitated by some approach. Finite changes do not affect it. So the principle picks one law out of all of them: the prior. Learning that rare long runs recur forever says nothing about tomorrow's toss.

**Is there always an answer?** Take finitely many outcomes a day, and a prior that gives every history a chance.

* *Yes, for every nonempty region.* This is `exists_keepsOdds`, in [NullExistence.lean](../../Rati/Math/NullExistence.lean). The region need not even be measurable. Condition on the histories of length $k$ that the region allows, and let $k$ grow. Every limit keeps the odds, and compactness supplies one.
* *Stages agree (on paper, not in Lean).* Learn the region, then the answer to a finite question that keeps positive belief. The result keeps the odds for the smaller region.

**It beats a natural rival.** One can measure a null region by the cheapest cover, with a ticket of probability $p$ costing $p^s$. For a biased coin and a region untouched by finite changes, this suggests odds $p^s : q^s$. That changes the odds of the first toss although the region has nothing to do with it.

**Where it falls short.**

1. **It needs a clock.** It compares histories of equal length. This is the extra datum here, and section 2 says there must be one. It seems a mild one for an agent that observes step by step.
2. **Alone, it says too little to a learner.** Section 12 repairs this. With an unknown bias, different histories predict different futures. Learn that the long-run frequency is exactly $1/3$. The answer should be "a coin with bias $1/3$". The principle requires only that the order of tosses not matter, which leaves every mixture of coins. This is the case that matters most for learning.
3. **The belief forgets the region.** In the last row the belief gives the region probability zero, although we have just learned it. LocaleLean proves that such a region carries no law at all. So the state of belief has to be a pair: *a law, and the region we are in*.
4. **It ignores the sizes of null parts.** If a region has a rich part after heads and a single point after tails, it says nothing about the odds between them.
5. The theorems use sets of streams. The pointless versions are not done.

**What is known already.** [Doria](https://proceedings.mlr.press/v103/doria19a.html) conditions on null events by Hausdorff measure when that is finite and positive. Otherwise she uses a finitely additive law with values 0 and 1. Regions untouched by finite changes seem to fall in the second case. [Seidenfeld, Schervish and Kadane](https://projecteuclid.org/euclid.aop/1015345764) show that conditioning on all tail events at once can give the known event probability zero, which is point 3. I have read summaries of both, not the papers. I have not found the principle itself in this form, after a short search.

**What would prove it not worth having.** If the learner's case needs so much added structure that the answer is put in by hand, the principle covers only the easy cases.

## 12. The rule can refuse to learn

The hub thread found this. Your prior is a fair coin. You learn that *the long-run frequency of heads is $3/4$*. This has probability zero, and no finite change affects it. So keeping the odds leaves you with the fair coin. You have been told that heads comes up three times in four, and you go on betting at $1/2$ forever.

Anyone who knows what you know can beat you.

> `tail_belief_exploitable`. For independent observations, take a null region that finite changes never affect. A belief that keeps the odds sells, for as little as we like, a ticket that is certain to pay inside the region, after finitely many observations.

So for such a prior and region, **no law both keeps the odds and knows what was learned**. Knowing it means giving the region probability one. A pair of law and region, which I suggested in section 11, records the conflict without repairing the bets.

**Why the principle misleads here.** At every finite stage, one more head makes a frequency near $3/4$ slightly easier to reach. That difference vanishes in the limiting region, so the region cannot tell heads from tails. But every toss has such a difference, and together they are the whole of what was learned. As a check, require the frequency of a fair coin to stay between $0.7$ and $0.8$ from toss $N$ to toss $3N$. The chance that the *first* toss was heads is then $0.743, 0.748, 0.742, 0.732$ for $N=20,50,100,200$.

**What survives.** Bayes' rule is untouched. So is "this rule never fails", where the answer does give the region probability one. What I said about the link between code and act stands. What I said about the rare-block region does not stand as advice.

**The learner is helped, not hurt.** Add one demand:

> **Know what you learned.** The belief gives the region probability one.

Take a learner who is unsure of the bias, and tell them that the long-run frequency is $1/3$.

* Two histories predict the same future only if they contain equally many heads. So keeping the odds asks only that the order of tosses not matter.
* By de Finetti's theorem the belief is then a mixture of coins. If the frequency is certain to be $1/3$, only one mixture is left: *the coin with bias $1/3$*.

It exists, it is the only one, and nobody put it in by hand. This is `learner_forced`, in [NullLearner.lean](../../Rati/Math/NullLearner.lean). It covers dice as well as coins. The proof there avoids de Finetti: cut the stream into blocks, and average over one block for each toss we ask about.

| Prior | Keep the odds and know what you learned |
| --- | --- |
| Unsure of the bias | exactly one answer, the right one |
| Certain that the coin is fair | impossible |

**The two regions are null for different reasons.** For the learner, the frequency $1/3$ is one point on a dial, and every point has probability zero. For the believer in a fair coin, the news contradicts something held for certain. The conflict in the second case may be deserved: a prior that leaves no room to learn cannot be told how.

**What can the certain agent do?** It must give up some of its symmetry. The fair coin is unchanged by reordering tosses and by turning one over. Keep the first, drop the second, and the answer is the $3/4$ coin. Nothing in the region itself says to choose that way. Reordering does preserve the running count of heads, by which the frequency is approached. So the approach comes back in as the missing datum.

The hub suggests choosing the law nearest the prior in relative entropy per step. That alone does not settle finite questions. Changing the belief about the first toss leaves the rate per step the same. Some symmetry is still needed.

## 13. What the two demands settle, and what they leave open

The hub proposed this test. A learner with a uniform prior on the bias is told that the long-run frequency is *$1/3$ or $2/3$*. Every mixture of those two coins keeps the odds and knows what was learned. So the answer is not unique.

**Claim C.** *Take a learner whose prior is a mixture of at least two coins, with biases strictly between 0 and 1. Take a nonempty measurable region that finite changes never affect. The beliefs that meet both demands are exactly the mixtures of those coins that give the region probability one.*

*Proof.* This is `coin_learner_beliefs`, in [NullMixture.lean](../../Rati/Math/NullMixture.lean), which also proves de Finetti's theorem for finitely many outcomes. After two histories of equal length the learner predicts the same future exactly when they have equally many heads: more heads make the next head strictly likelier. So keeping the odds means that the order of tosses does not matter, and by de Finetti the belief is a mixture of coins. The mixture gives the region probability one exactly when almost every coin in it does. ∎

So the demands settle *which law goes with each point of the dial*. They say nothing about *the odds between points*. If no coin gives the region probability one, no belief exists.

**The odds come from how we find out.** Compare two ways of keeping a record, with the same uniform prior.

| Record | Odds of $1/3$ against $2/3$ |
| --- | --- |
| Count the heads in $N$ tosses. See exactly $N/3$, or exactly $2N/3$ | $1:1$ for every such $N$ |
| Count the tosses until head number $h$. See exactly $3h$, or exactly $3h/2$ | tends to $1:4$ |
| A clock that heads move by 1 and tails by 2. See the frequency when it shows time $T$ | tends to $5:4$ |

Neither uses a window or a label for the dial. Both close in on the same null region. They differ because the clock ticks differently: once per toss, or once per head. This is the Borel paradox in a small form. The labelling of the dial that matters is the one the agent's own record supplies.

**What a record does, in general.** At each stage it cuts the dial into cells.

> **The record supplies the ruler** (`cell_odds`). If the cells around two points shrink, the odds tend to the ratio of the prior densities, times the limit of the ratio of the cell widths.

The widths are free, so any positive odds can be reached (`any_odds`). These are in [NullRecords.lean](../../Rati/Math/NullRecords.lean), with the first two rows of the table as `toss_clock_odds` and `head_clock_odds`. The third is a case of `clock_speed_odds`: if every toss moves the clock, the odds are proportional to its *speed*, the average move per toss. The theorems are about integrals over the bias. That these integrals are the chances in the table is standard, and is not itself in Lean.

**A guess that failed.** I expected cell widths to explain every clock. For the third clock they give $25:16$, the square of the right answer. That clock can jump past the time $T$ without showing it, and how often it does so depends on the frequency. So a record matters in two ways: how finely it cuts the dial, and how likely it is to land on the cell at all. The clock that only heads move never jumps, so there the widths are the whole story.

**What this suggests, as an argument and not a theorem.** The first and third clocks see every toss. Someone who watched either forever would know the same things. They still give different odds. So the missing datum is not *what* the agent can observe. It is *when* it stops to compare. Nothing in the region can say that.

**A warning.** The claim allows coins that the prior had ruled out. It can also force an odd answer. In the rare-block region, long runs of tails recur forever. The only coin that does this with certainty is the one that always lands tails, so that is what the learner must believe. Given that the order of tosses cannot matter, it is the only way out. It may be a better reason to doubt that the order does not matter.

## 14. Two kinds of zero, and the rule is silent about one

The hub objected to the direction of sections 11 to 13. *How does the null fact ever reach the agent?* No finite record says "the long-run frequency is exactly $1/3$ or $2/3$", so somebody must say it. If the message is sent only when it is true, the prior gave the message probability zero as well. The odds between $1/3$ and $2/3$ then depend on how such messages get sent, and the prior never described that.

I think this is right. It separates two cases.

**Facts somebody could tell me.** Only countably many finite messages exist, so a prior can give each describable possibility some weight. Then "exactly $1/3$" is not null, and Bayes is enough. Sections 11 to 13 say what is left over if one insists on a smooth prior.

**What I am certain I will not do.** This stays null however open-minded the prior is about the world. Adding weight would make the certainty false. It is the question this thread began with, and here the rule fails.

> `keepsOdds_of_null_cell`, in [NullExistence.lean](../../Rati/Math/NullExistence.lean). *If a finite history has probability zero, every law on it keeps the odds.*

The reason is simple. The rule passes on odds that the prior already had. After an act of probability zero, every continuation has probability zero too, so there are no odds to pass on. Knowing what was learned adds only that the act was taken. The learner's coin escaped this because every *finite* history had a positive chance, and only the infinite one was null.

So keeping the odds is a rule about limits of possible histories. It does not say what would follow an act I am sure I won't take. For that, this page has only sites and the bridge (sections 3 and 8), and Claim B says exactly how much they leave open.

## What I now believe differently

* Being null in the limit and being null at a finite step are different problems. Symmetry of the prior helps with the first. It says nothing about the second, which is the case of my own untaken act.

* The hand and the code come apart because something certain must be given up, and a wobble treats every way of doing so alike. Knowing that the link holds is itself knowing that one is in a region, often a null one.
* Which histories a region cannot tell apart is useful structure, and not enough. A belief must also give what was learned probability one. Together they settle the learner's case. For a prior that was already certain they can contradict each other.
* At probability zero, symmetry can fix the law at each point of a dial. The odds between points come from when the agent stops to compare, even between agents that see the same things.
* Being null because one is a point on a dial differs from being null because one contradicts a certainty. The probability law gives zero to both.

* "Which site is mine?" is not a question about the world. Evidence cannot answer it, even for an agent that wobbles and sees every wobble.
* It matters only when the agent has been read. Otherwise the belief at zero needs only the mechanism, and that can be learned from elsewhere.
* Sites locate the missing datum. They do not supply it. With one site the rest of the approach is irrelevant, but choosing that site can be the entire dispute.
* Shared structure is not enough to learn about an untaken action. The agent also needs a bridge from its act to that structure, and nothing that happens can prove the bridge.
* Imprecision at zero can be derived. But caution applied to it recreates the failure we wanted to cure.
* A trap can be real. At Troll Bridge the agent's belief about slips is correct, and it is still stuck. It gets out by choosing what to install, not by believing something better about slips.
