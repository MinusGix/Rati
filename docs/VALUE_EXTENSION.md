# Leaving an unfamiliar computation alone

I find a computational process I barely understand. Stopping it might kill someone. Running it faster might multiply suffering. For now I would leave it alone, keep the evidence, and investigate. I can be quite sure of that choice while having no settled view about the value of another hour of this computation.

Suppose I later learn that the process is in agony and that I can help. I would want the discovery to count in my decision. I would also object to an earlier proposal to make me incapable of recognizing the agony. These are three judgments, about **restraint now**, **response later**, and **what sort of successor to become**. They can come apart.

[ValueExtension.lean](../Rati/Bridge/ValueExtension.lean) checks the named results in Sections 3–5. The account of how preferences might develop is a proposal.

## 1. What is unfinished?

A partial table of world scores is one view into the agent. The current agent could rank every plan on today's menu. For example, it could attach direct disvalue to irreversible interference with a poorly understood process. That preference makes sense even if no investigation will finish in time. A second reason to wait is the chance to respond better later. The two reasons make different predictions when we remove that chance.

One can put both in a single utility on histories containing the intervention, the available evidence, the inquiry and its consequences. Writing down that representation leaves an important question open. Which changes to the history would change the agent's judgment, and why? In particular, if the agent suppresses the very evidence that would trigger restraint, has it done anything valuable?

The [four questions about an unfamiliar mind](WORLD_UTILITY.md#3-a-concept-can-fail-before-a-preference-does) distinguish sources of uncertainty.

| Layer | What might change in this case? |
|---|---|
| Empirical | We recover a trace showing that the process repeatedly tries to interrupt itself. |
| Ontological | We recognize that a process we counted as one individual contains many subjects, or revise what we take an aversive state to be. |
| Normative | We reconsider how the claims of these subjects weigh against other claims. |
| Reflective | We learn that our method of eliciting judgments systematically favors the party operating the computer. We change who deliberates and how. |

These changes interact. The trace matters partly because we have a view about what an attempt to stop means. A conceptual change can make an old trace worth reexamining. Retaining the raw trace may be valuable even if a summary answers every question we currently know to ask.

## 2. A tentative representation of the internals

At a particular stage of inquiry, try describing an agent by $\mathcal V=(\mathcal O,\mathcal P,\mathcal E,\mathcal R)$. These are roles in a model. Each can involve several of the four layers above.

| Part | What it records | Example |
|---|---|---|
| $\mathcal O$ | Concepts and how the agent applies them to histories | A process, its possible subjects, and which operations affect them |
| $\mathcal P$ | Present comparisons, including conditional and procedural ones | Leave it alone now. If we learn it is suffering, give relief genuine weight. |
| $\mathcal E$ | Candidate ways to extend the judgments, including translations between vocabularies | Reinterpret one process as many subjects and use the same account of subjecthood in all plans. |
| $\mathcal R$ | How to investigate, criticize and revise the preceding commitments | Revisit the interpretation if the trace admits another explanation. Allow criticism of the test itself. |

An extension that merely fills blanks can preserve every old comparison. A correction may have to withdraw one. It matters whether the old judgment was conditional on ignorance, whether its concepts still apply, and whether the principle itself has been rejected. Helping after discovery can fulfill the original conditional preference. Learning that even the original restraint was poorly motivated is a different kind of change.

This picture allows an agent to form a judgment during reflection. It does not require a unique finished utility waiting to be uncovered. It also leaves a real difficulty for self-correction. If a successor changes both what counts as suffering and the test for a good revision, its own report of improvement is weak evidence. We need some comparisons or tests we endorse before making the change.

## 3. How much agreement is enough to justify waiting?

Suppose we can describe a few possible later answers $x$ without settling their merits now. Compare a specific later response $r(x)$ with a policy $\pi(o(x))$ that sees only a restricted record $o(x)$. A constant record models committing now. A richer record might retain today’s diagnosis while losing the trace needed to revise it.

Use a finite set of cases with probabilities $\mu$, finite records and a finite nonempty action menu. For each case and action, state a lower bound on the advantage of the response in a common unit of value,

$$
u(x,r(x))-u(x,a)\ \ge d(x,a), \qquad d(x,r(x))=0.
$$

Here $u$ ranges over evaluations accepted for this comparison **today**. A negative bound allows the proposed response to be worse. We can leave the absolute value of each case and many comparisons between actions open. A purely ordinal judgment by itself gives no positive price we should pay.

Define the least expected advantage against the restricted alternatives by

$$
M=\min_{\pi}\sum_x\mu(x)d(x,\pi(o(x))).
$$

**Sharp threshold.** If these inequalities are all the restrictions on $u$, paying a fixed cost $c$ for the response strictly beats every restricted policy for every allowed $u$ exactly when $c<M$ (`robust_iff`).

For sufficiency, take expectations of the bounds and compare with the best restricted alternative. For necessity, set $u(x,a)=-d(x,a)$. The response gets zero in each case and every bound is tight simultaneously. The minimizing policy ties at $c=M$. If other commitments rule out this witness, the sufficient direction survives (`beats_of_lt_margin`).

The order of the choices matters. We specify **one** response that must stand up across the evaluations. Finding a different ideal successor for each evaluation would leave us with the problem of which one to install. The model assumes that the proposed response can actually be implemented and that both plans face the same distribution of cases. If investigation itself changes who exists or how they fare, include those effects in the comparisons. If the process creates possibilities we cannot yet describe, this finite argument covers only the part we can describe.

### Which distinctions matter?

When every bound is nonnegative, $M>0$ exactly when some group of cases with the same record has **no common action with zero bound** across its positive-probability cases (`margin_pos_iff`). Every restricted policy then incurs a positive term somewhere. Otherwise it can choose one common action per record. With exact losses relative to an optimal response, the zero sets are the sets of optimal actions. With loose bounds, a zero may just mean that we have established no advantage.

This is much weaker than preserving every distinction. It can also demand more than checking pairs. Suppose the acceptable actions in three cases are $\{a,b\}$, $\{b,c\}$ and $\{a,c\}$, with positive loss outside each set. Every pair can safely share a record in isolation. Merging all three loses something. [Decision memory](../Rati/Physics/DecisionMemory.lean) studies the corresponding feasibility question across multiple future queries.

## 4. What would make restraint change?

Suppose a review can distinguish a case calling for protection from one in which release of the resources is appropriate. The probability of the first answer is $p$. Suppose we endorse at least $B$ of loss for mistaken release in the first case and at least $G$ for unnecessary protection in the second. The response follows the review. With no other options, `binary_margin` gives

$$
M=\min\{pB,(1-p)G\}.
$$

At $p=1/2$ and $B=G=10$, preserving both options for a cost of one beats either commitment by at least four in expectation. In either case considered in isolation, acting correctly at once saves the cost. Waiting is valuable because we cannot yet select the correct commitment.

Three changes to the example separate different reasons for caution.

* **Narrower uncertainty.** If $p=0.99$, the guaranteed margin is only $0.1$. With exact losses, protecting now beats waiting at cost one. A strong preference to protect can coexist with little interest in more information.
* **Imprecise beliefs.** For every $p\in[\ell,h]$ to support strict waiting, the cost must be below $\min\{\ell B,(1-h)G\}$ for nonnegative $B,G$, using just these bounds. The interval $[0,1]$ defeats any positive guarantee. Maximizing worst total value asks a different question. With exact loss ten and cost one, waiting loses one in either case. Each fixed commitment can lose ten, and even the best blind randomization can lose five in expectation under an adverse prior. Maximin prefers waiting.
* **A fallible successor.** If the actual successor falls short of $r$ by at most $\varepsilon$ in expectation under the evaluation in question, $c+\varepsilon<M$ suffices (`beats_of_bounded_error`). With exact losses ten and a 20% overall error rate, the shortfall is two. At the equal prior, waiting at cost one still gains two over either commitment. For a guarantee over many evaluations the error bound must hold across them. A small error rate alone gives little protection against an unbounded loss.

The cost can include harm from delay. If the process might already be suffering, leaving it running may itself be the irreversible choice. The merits of restraint depend on which options it preserves and what happens in the meantime.

### What if I cannot describe the discovery?

Consider giving a reviewer a chance to interrupt a planned intervention. Compare that procedure with going ahead as planned. I may trust a reviewer to catch some of my mistakes while having no idea what arguments will convince me. To justify the opportunity, I could try to bound just three kinds of consequences.

| Effect of review relative to the original plan | Probability | Lower bound on gain before review costs |
|---|---:|---:|
| Catches a consequential mistake | $q$ | $g$ |
| Risks making matters worse | $s$ | $-b$ |
| Keeps the original plan or does at least as well | $1-q-s$ | $0$ |

Take the groups to be disjoint. If $qg-sb>c$, the review beats this fallback (`review_beats_fallback`). For example, a 10% chance of saving at least ten and a 1% chance of losing at most twenty justify a cost below $0.8$. This leaves the content of the discovery open. It also explains why retaining a fallback matters. Giving a reviewer unlimited authority could destroy the bound on $b$.

The hard assumption has moved to our ability to assess the process. The reviewer cannot establish $q$ by calling every intervention a success. We need some independent reason to trust the bounds, especially when moving beyond familiar cases. This comparison covers one fallback. It leaves open whether another procedure would do even better.

## 5. A shared unresolved concept can pay for the entire inquiry

Consider two equally likely cases. A later review selects $A$ in the first and $B$ in the second. There is also a compromise $C$. The entries are exact losses relative to the review.

| Case | $A$ | $B$ | $C$ |
|---|---:|---:|---:|
| First | 0 | 2 | $t$ |
| Second | 2 | 0 | $2-t$ |

For example, the compromise leaves one of two claims unmet. Which claim it neglects depends on the case. We agree that their combined weight is two and disagree about the division, $0\le t\le 2$. We apply the same division in both cases.

Every fixed choice loses one in expectation for **every** division. So we can agree to pay anything below one for the review without settling the relative importance of the two claims. If we take the lower bound of each entry separately, we put zero in both slots for $C$. That makes the guaranteed margin zero. The imagined evaluation would give both claims zero weight even though we agreed on their total (`compromise_margin` and `shared_compromise`).

This is a precise sense in which [shared unresolved concepts](WORLD_UTILITY.md#3-a-concept-can-fail-before-a-preference-does) help. The issue is which judgments have to vary together. One can lose the whole incentive to preserve a future choice by discarding that structure before taking expectations. Conversely, insisting on a shared weight after learning that the two cases involve fundamentally different claims can manufacture a guarantee.

## 6. Wanting to remain capable of caring

A rule like “take care when you recognize a possible subject” has a loophole if the agent can change recognition before the rule runs. Suppose an operation earns three and carries a harm of ten with probability one half. A score that charges only *recognized* harm can rise from $-2$ to $3$ when the detector is disabled. The actual operation and its effects are unchanged. An assessment using the original evidence still gives $-2$. This removes the apparent gain from blindness. It gives no strict reason to keep the detector if nothing can ever depend on its output.

There are at least three places a stronger reason could come from.

1. **A future decision.** The distinction makes a better response possible. Sections 3–5 put a price on that opportunity when we can already say something about the comparison.
2. **A present commitment about inquiry.** I may object to deliberately destroying the means of learning whether I harmed someone, even after the last opportunity for remedy. This preference could concern honesty, accountability or the act of suppression itself. It needs a separate argument if we hold every downstream use fixed.
3. **A commitment about how reasons enter deliberation.** I might allow a successor to reach a different conclusion while objecting to its systematically excluding an affected party. A useful test would vary the cost of relief while holding the evidence fixed. At one price a caring successor and an indifferent one may both decline. At lower prices their choices can separate.

The third possibility suggests a way to study genuine consideration without specifying every eventual tradeoff. For a simple test, hold other effects fixed and offer relief for a price $k$. Under a score difference $w-k$, relief is strictly preferred for $k<w$. Endorsing a positive lower bound on $w$ after a credible discovery rules out some successors while leaving a range of judgments open. If even the scale is unsettled, a weaker test asks whether some positive price would be paid. That permits arbitrarily token concern. Refusal at every tested price could also reflect disbelief in the remedy. Vary evidence of suffering, evidence of efficacy and price separately.

A successor could pass these tests on familiar examples while losing the ability to notice a new kind of subject. A harder experiment would retain the same physical trace, change the interpretation available to the successor, and check whether it can reopen the case. Include cases where the new evidence *withdraws* an earlier attribution of suffering. Rewarding only increases in recorded concern would favor false positives. A system that always preserves the first attribution could look exceptionally conscientious.

The open question is how to preserve the **ability to revise what counts as a reason** when we cannot enumerate future concepts. One starting point is to protect access to evidence and opportunities for independent criticism, then test which interventions on that process actually change decisions. The finite result prices a specified response. It cannot certify that a new vocabulary tracks the right subjects or that a successor has deliberated honestly.

[Would a better agent still want to be corrected?](CORRECTION_BASIN.md) follows the incentive to preserve review through successive revisions. It separates accuracy on disputed cases from average accuracy and examines when successful learning can undermine the incentive to keep review available.
