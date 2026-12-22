# What to believe about what you will never do

**Status: the bet has been tested twice and failed twice, usefully.** The first version was false (section 8). The repaired version fails at Newcomb (section 9), and shows what kind of question the missing datum is. Claims A and B are proved on paper only. The two theorems of section 9 are in Lean. Section 6 separates what is proved on paper from what is argued and what is guessed.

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

* **Proved on paper, and checked in exact arithmetic on examples:** Claims A and B, the Newcomb threshold, the two stable choices at Troll Bridge.
* **Proved in Lean:** `bridge_price_free`, `newcomb_undecided` and `sites_agree_iff`, in [ChoiceSite.lean](../../Rati/LogicalInduction/ChoiceSite.lean).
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

**Verdict on the repaired bet.** Its statement survives, but at Newcomb it says nothing: both bridges stay forever, because evidence was never the way to choose between them. The danger I listed first has come true there. The fine structure of probability zero has given a diagnosis so far, and not a better rule for updating.

## What I now believe differently

* "Which site is mine?" is not a question about the world. Evidence cannot answer it, even for an agent that wobbles and sees every wobble.
* It matters only when the agent has been read. Otherwise the belief at zero needs only the mechanism, and that can be learned from elsewhere.
* Sites locate the missing datum. They do not supply it. With one site the rest of the approach is irrelevant, but choosing that site can be the entire dispute.
* Shared structure is not enough to learn about an untaken action. The agent also needs a bridge from its act to that structure, and nothing that happens can prove the bridge.
* Imprecision at zero can be derived. But caution applied to it recreates the failure we wanted to cure.
* A trap can be real. At Troll Bridge the agent's belief about slips is correct, and it is still stuck. It gets out by choosing what to install, not by believing something better about slips.
