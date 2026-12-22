# What to believe about what you will never do

**Status: a bet, not a result.** Nothing here is in Lean yet. Section 6 separates what is proved on paper from what is argued and what is guessed.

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

* **One site gives one answer**, however the rate vanishes. We need to know *where* the wobble is, not how likely it is.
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

Either way, taking one box is better exactly when $t > 1/1000$. At $t=0$ this is the causal answer, at $t=1$ the functional one. **The two theories are the two ends of one segment, and the position on it is a fact about how the agent could have differed.** Exactly one of the two choices is stable, except at the threshold.

**Troll Bridge is the hard case.** Crossing is worth $+10$, staying $0$. A troll destroys the bridge ($-10$) if the agent crosses by a slip and not by design. For an agent that stays, crossing looks worth $10t - 10(1-t)$, which is negative when $t<1/2$. An agent that crosses by design gets $+10$. Below one half *both* choices are stable, so an agent that begins by staying is trapped again. The trap is not always an artifact of $0/0$.

## 6. What is established

* **Proved on paper, and checked in exact arithmetic on examples:** Claims A and B, the Newcomb threshold, the two stable choices at Troll Bridge.
* **Argued:** that sites are the right extra datum for an agent.
* **Guessed:** that physical structure usually fixes the sites, and that this carries over to logical inductors.

**What is probably not new.** Claim A is close to Walley's representation invariance, and to the *representation insensitivity* of [de Cooman, Miranda and Quaeghebeur](https://bellman.ciencias.uniovi.es/~emiranda/rep-insens.pdf). I have read only summaries of that work. Limits of positive laws are how game theorists define [consistent beliefs](https://economics.uwo.ca/people/streufert_docs/characterizingconsistency.pdf) off the path of play, and [Halpern](https://arxiv.org/pdf/cs/0306106v2.pdf) compares Popper, lexicographic and non-Archimedean versions. Claim B is an easy result of that kind. [Troll Bridge](https://www.lesswrong.com/posts/5bd75cc58225bf0670375546/passing-troll-bridge) is a known problem.

**What may be new.** Using A to say that an extra datum is unavoidable, B to say how little is enough, and the segment between causal and functional choice. One search found no earlier version of the segment. That is weak evidence.

## 7. The bet

**The theorem that would make this worth having.** Suppose the part of the world that turns a wobble at site $i$ into an outcome also runs in events that do happen.

* *With the overlap*, a market that resists traders learns $Q_i(\,\cdot\mid E)$, and so the value of an action that is never taken.
* *Without it*, some market resists every trader and is wrong about that action forever.

The second half should follow the existing trap. The first half is the real bet. It must do more than `counterfactual_li_escapes_obstacle1`, which already learns the value of an untaken action but assumes that the counterfactual worlds report the right payoff. Here that payoff has to be *earned* from things that happened. The trap would change from "no trader can fix it" to "this much shared structure fixes it, and no less".

**What would prove it wrong.**

1. **The site is just the counterfactual renamed.** If $Q_i$ can only be written down by someone who already knows what taking the \$10 would do, nothing is gained. The test: can the $Q_i$ be learned from events of positive probability, such as other agents, past slips, or the parts of the world the agent does not control?
2. **The sites are arbitrary.** Two equally good descriptions of one physical agent give different sets.
3. **The set is too wide to act on.** In most problems that matter the corners disagree, as in Newcomb.

I think the first is the most dangerous.

## What I now believe differently

* The missing datum is *where* the choice could have wobbled. The hub's guess was the whole approach. With one site, the rest of the approach does not matter.
* Imprecision at zero can be derived. But caution applied to it recreates the failure we wanted to cure.
* A trap can be real. At Troll Bridge the agent's belief about slips is correct, and it is still stuck.
