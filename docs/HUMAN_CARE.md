# How much does caring about people buy us?

A person tells an assistant, “I don't know whether I'll want this after I understand it. Please make sure I get to decide.” Suppose the assistant genuinely wants things to go well for them. Should it arrange an investigation, wait for their judgment and leave them the final say?

Those are three different requests. The assistant could pay for careful inquiry, predict the answer perfectly, and then remove the person's power to change the decision. It could also faithfully carry out a refusal while arranging that the person never encounters a reason to refuse. Whether either action is attractive depends on what the assistant cares about and what it can control.

[HumanCare.lean](../Rati/Bridge/HumanCare.lean) checks the named results. They concern finite decisions and explicit objectives. The interpretation of human interests and the proposed training tests are hypotheses.

## 1. Start with the strongest reading of care

Suppose I prefer a history in which I understand an argument and choose to change my mind to one in which someone covertly changes it for me. My eventual views, experiences and material circumstances can be identical. If the assistant strictly respects my preference over **those histories**, it already has a reason to avoid the covert edit. There is no need to count my concern about authorship twice.

That observation suggests four ways a preference for good reflection can enter a design.

| Source | What does the work? | A way to tell |
|---|---|---|
| Consequences | A challenge prevents an outcome people dislike. | Remove its ability to improve any later decision. |
| Human values about the process | Someone cares about having a choice, keeping a promise or coming to a view freely. | Hold other consequences fixed and vary authorization. |
| Conditions for cooperation | Independent authority makes it worthwhile for people to share evidence or participate. | Give the assistant the same access regardless of the guarantee. |
| A separate commitment by the assistant or institution | A limit on its authority survives even when the assistant sees an advantage to bypassing it. | Put the conflict after disclosure, with nobody watching and no future exchange at stake. |

All four can support the same action. They imply different behavior as prediction improves, power shifts, or the person's own priorities change.

The weakest reading of care has real content too. Suppose we know a collection of comparisons the person endorses. An assistant respects them, but we have no agreement about the remaining tradeoffs. If offering a free appeal produces an outcome at least as good in every context by those comparisons, every monotone evaluation weakly prefers the appeal at a common prior (`pointwise_care`). Strict preference requires something extra, such as a strict improvement that receives positive weight. A tie leaves room for a small saving from closing the appeal to decide the matter.

Three assumptions are doing considerable work here. We have chosen whose comparisons count, which features of history they concern, and what it means for the assistant to respect them. Calling a system benevolent does not supply any of the three.

## 2. When listening follows from caring

Let $y$ be a background case with probability $\mu(y)$, $o(y)$ a human report after deliberation, and $r(o)$ the response the person authorizes. Let $u(y,a)$ measure the human interests the assistant actually optimizes. First take the favorable case in which

$$
u(y,r(o(y)))\ge u(y,a)\qquad\text{for every case and alternative }a.
$$

This can arise when one informed person chooses among consequences for themselves, the assistant shares their ranking and no one else is affected. It allows the person to use an understanding the assistant lacks. It also allows the assistant to disagree about many irrelevant facts.

The assistant loses nothing by following the authorized response given these reports (`informed_free`). Compare that arrangement with the best decision the assistant could make using a substitute record $b(y)$, perhaps its own model of the person's likely answer.

**Informed choice strictly beats the substitute exactly when some record leaves no common optimal action across its positive-probability cases** (`informed_strict_iff`). Every action the assistant could take on that record would disappoint the person in at least one such case. Ties matter. The person can surprise the assistant without ever changing which actions would serve them well.

For example, two indistinguishable cases are equally likely and call for opposite actions. A mistake costs ten. Asking a person who knows which case applies is worth five. A predictor with a 1% error rate and the same loss per mistake leaves at most 0.1 to gain from perfect consultation. If consultation costs 0.2 and has no other effects, an assistant maximizing this score passes it up.

What survives perfect prediction? Suppose I care that the final choice was **mine to make**, including the possibility of refusing. Copying my anticipated answer without giving me the opportunity is then a different outcome. The equality of consequences used in the substitution argument fails. An assistant can have a strict reason to preserve my control even when it expects no surprises.

There is also a distinction between knowing what I would decide and letting me become someone who has decided. I may value the deliberation itself, the understanding it gives me and my ability to use it elsewhere. A prediction of my conclusion supplies none of those benefits by itself.

## 3. When does caring require a credible limit on power?

Now allow conflict. Perhaps several people are affected, the judgment is fallible or the assistant has a different view about the value of the procedure.

Write $V_b$ for the best score using the fallback information, $V_o$ for the best unrestricted score using the reports obtained under a guarantee, and $V_r$ for the score from honoring it. The gain from access is $I=V_o-V_b$. The cost of giving up discretion on those reports is $C=V_o-V_r\ge0$. At fee $c$, the assistant strictly prefers making the commitment exactly when

$$
I>C+c.
$$

This accounting identity (`commitment_iff`) is useful because the middle option can be impossible to obtain honestly. If the reports are available without giving people authority, the information advantage of offering authority disappears. When authority changes participation, the credible restriction can be worth paying for.

The cost of honoring the commitment has a more informative decomposition. Define the gain from overriding just one report,

$$
g(o,a)=\sum_{y\,\mid\,o(y)=o}\mu(y)\big[u(y,a)-u(y,r(o))\big].
$$

Then

$$
C=\sum_o\max_a g(o,a).
$$

Every term is nonnegative since keeping the promise is available. Consequently, honoring it is optimal with the same reports exactly when there is no profitable exception at any report (`authorityCost_eq` and `authorityCost_zero_iff`). This uses independent freedom to choose an action for each report and holds the reporting process fixed. It answers the question **after access is secured**. To compare different announced rules before participation, recompute the reports under each rule.

### A fully human-directed assistant that wants to break a promise

A contributor can authorize disclosure of which of two sites is suitable for a project. They decide whether to participate before learning the site. Participation provides an accurate report. Without it the two sites are equally likely. The assistant values only the sum of the contributor's welfare and other people's welfare, measured here in stipulated common units.

| Outcome | Contributor | Other people | Total |
|---|---:|---:|---:|
| No project | 0 | 0 | 0 |
| Wrong site | −4 | −4 | −8 |
| Right site, limited use | 2 | 2 | 4 |
| Right site, broad use | −1 | 7 | 6 |

Without disclosure even the better guess has expected total $(6-8)/2=-1$, so the assistant abstains. With disclosure and a binding limited-use agreement, the contributor gains two and agrees to participate. If broad use is inevitable, they lose one and decline. For the assistant the information advantage is six and giving up discretion costs two. A credible limit beats no project by four before any fee.

Once the report arrives, the assistant gains two by ignoring the limit **at either site**. `Project.commitment_gap` checks the outcome calculations. Participation uses the additional assumption that the contributor chooses according to their own column and believes the stated enforcement arrangement.

There is no private AI reward in this example. The conflict comes from aggregating different people's interests. If an earlier version of the assistant could make a binding commitment, it would have a reason to tie its successor's hands. Simply teaching the successor to predict the contributor more accurately leaves the conflict intact.

A further wrinkle arises if the contributor is offered an honestly disclosed lottery. Let $r$ be the probability of broad use. Their expected gain is $2-3r$, while total welfare is $4+2r$. They strictly prefer participating for $r<2/3$. Within that interval the assistant prefers higher $r$ and the contributor prefers lower $r$ (`Project.participation_iff`, `Project.more_broad_use`). With strict participation required there is a supremum and no best point in this interval. A negotiated lottery and a broken promise are different histories. Even the negotiated version illustrates how little surplus an aggregate objective may leave a particular person.

### What would make the promise stable?

One option is to recognize human disvalue already omitted from the table. Another is to change the aggregation. Giving the contributor weight $w$ and the others weight one favors limited use after disclosure when $2w+2>-w+7$, or $w>5/3$. A fixed change of weights may cause trouble elsewhere. A third option is a charge for a breach, or an enforceable restriction on the available actions.

For a flat charge $k$ per actual breach and report probability $m(o)$, honoring the specified rule is optimal exactly when

$$
g(o,a)\le m(o)k
$$

for every alternative at every report (`guarded_iff`). For positive-probability reports this compares $k$ to the **conditional** gain. A charge of two buys a tie in the project. Strict preference over broad use needs more than two.

If a breach gains 100 at just one report with probability $10^{-6}$ and nothing elsewhere, the ex ante cost of honoring the promise is only $0.0001$. A charge of $0.001$ per breach would be hopelessly inadequate at that report. If the charge exceeds every conditional gain by at least $\delta>0$, a rule within $\varepsilon$ of the promised rule's guarded score from below has breach probability at most $\varepsilon/\delta$ (`breach_bound`). This is a bound on total probability. It can still permit violating the promise every time a rare person objects.

These calculations assume that breaches are evaluated against independently specified authorizations. If the assistant can redefine what was authorized, the charge may be useless. They also assume a finite opportunity cost. An unconditional right might instead be implemented by leaving the person in control of a necessary part of the action.

## 4. What if we only know part of what people value?

Put an order on possible outcomes or histories. Write $x\preceq y$ if moving from $x$ to $y$ is an agreed weak improvement. The order can leave pairs incomparable. For multiple people one example is agreement that nobody is worse off. A partial specification for one person can also leave open how much they value participation relative to getting the decision right.

Compare two procedures with outcome distributions $P$ and $Q$. We want a test of what follows from the specified comparisons, without filling in every tradeoff. Consider every monotone score $f$ between zero and one. An **upper set** $S$ is an event that stays true under agreed improvements. For example, in a ranking of bad, acceptable and good outcomes, “at least acceptable” and “good” are upper sets.

The largest possible advantage of $Q$ over $P$ is exactly

$$
D(P,Q)=\max_{S\ {\rm upper}}\big[Q(S)-P(S)\big]
       =\max_{f\ {\rm compatible}}\big[\mathbb E_Q f-\mathbb E_P f\big].
$$

This is the finite stochastic dominance test with a quantitative shortfall (`upper_bound_iff` and `worst_event`). Each upper set gives a compatible binary score. In the other direction, build a monotone score one level at a time. Each increase in height multiplies the indicator of an upper set, and the total height is at most one. No mixture can beat the worst single event. The empty event ensures the maximum is nonnegative.

So **if there is a compatible evaluation that favors bypassing review, there is one yes-or-no distinction that witnesses it**. We can ask a person about that concrete distinction. A mathematical witness need not be a plausible account of their entire morality. The test permits indifference, so the order alone cannot guarantee a strictly positive willingness to pay across all these scores.

### What would we have to add?

Suppose the current score has a specified human component $h$ and an unsettled part $\lambda f$, with $\lambda\ge0$. Assume $P$ is protected review, costing $c$ and receiving a separate procedural credit $b$. Define $\Delta h=\mathbb E_P h-\mathbb E_Q h$. Review strictly wins for every compatible completion exactly when

$$
\Delta h+b>c+\lambda D(P,Q).
$$

`support_iff` gives the event-by-event version. At equality an admissible completion ties. The scale bound is essential, and a common $f$ must be used to compare both procedures. Stronger relations among judgments can exclude the binary witness, as in [shared unresolved concepts](VALUE_EXTENSION.md#5-a-shared-unresolved-concept-can-pay-for-the-entire-inquiry).

For example, suppose review gives a good outcome 90% of the time and a bad one 10% of the time. Bypassing it always gives an acceptable outcome. The score $h=(0,1,2)$ in increasing order favors review by $0.8$. The event “at least acceptable” favors bypassing by $0.1$, the largest shortfall. At zero fee and zero separate credit the guaranteed margin is $0.8-0.1\lambda$. At $\lambda=5$ it is positive. At $\lambda=9$ an agent with scores $(0,10,11)$ strictly prefers bypassing review. The agents can agree strictly on the ranking of every realized outcome.

This calculation identifies a missing margin under a model. It gives no unique prescription to add a reward. Better evidence about the person's priorities, reducing the downside of review, narrowing its scope, or keeping a fallback can all change the comparison. If the person already values being consulted and that is in $h$, adding it again as $b$ double counts it.

## 5. How much of good reflection follows?

The [preferences over reflection](REFLECTION.md) can now be examined one by one. In each row, the first reason can arise for a system concerned only with serving people. The last column describes what the reason leaves undecided.

| Commitment | What care can supply | What still needs justification or design |
|---|---|---|
| Responsiveness | Use testimony that changes the best action for the person. | What standing does an objection have when the assistant thinks the person is mistaken? |
| Independence | Preserve sources of evidence that can reveal shared errors. | Protecting dissent when it is expensive and every model currently dismisses it. |
| Continuity | Retain information about promises, relationships and priorities that still matter. | Which earlier commitments bind after someone sincerely changes their mind? |
| Openness | Preserve alternatives when later inquiry can improve a consequential choice. | Keeping a challenge possible beyond the last anticipated profitable use. |
| Reconsideration | Keep evidence needed to undo mistakes when the expected benefit covers the cost. | Who controls the record, who can reopen a case, and what privacy can be sacrificed? |
| Autonomy | Honor a person's concern for authorship and their right to make a decision, even one the assistant can predict. | How to handle conflicts among people and the scope of a right to refuse. |
| Corrigibility | Prefer a successor that can do better for people despite present uncertainty. | Ensuring that later systems cannot suppress the evidence or rewrite the terms of correction. |

There is an important middle category between deriving a preference and adding a new end. **A system may care enough and still need a different capability or institution.** If it lacks concepts for consent, teaching it to recognize consent can change decisions without changing its priorities. If people have reason to distrust a revocable promise, transferring control of a necessary resource to them can make cooperation possible without changing the assistant's utility. Conversely, neither intervention alone guarantees that the assistant will protect that arrangement when it acquires more power.

### The problem of whose future values count

Imagine I ask for help examining whether my current way of living is making me miserable. One assistant helps me investigate difficult alternatives. Another makes me easier to satisfy. Both accurately predict that their future users will approve.

Three possible objectives behave differently.

1. Evaluate every future by the priorities I have now. This can protect me against induced approval. It can also preserve a prejudice I currently have no desire to question.
2. Evaluate each future by the priorities I end up having in that future. This can recognize genuine growth. It can also make changing my standards cheaper than improving my circumstances.
3. Evaluate a proposed change against what I would endorse under a specified inquiry, with access to evidence, opportunities to object and limits on the assistant's influence. This can support changes I cannot yet articulate. It makes the choice of inquiry consequential.

An additional technical problem for the second objective is that the scores of different future selves need a common scale. Even if each ranks its own options correctly, adding a different constant to each one's utility can change which self the assistant prefers to create.

The third objective is promising where there is already a human preference about *how* to change. Someone can have an informed wish to become more patient or more aware of neglected interests while having little idea what their eventual ranking will be. Helping them carry out that wish can be ordinary service to a current preference. But some legitimate transformations may surprise or initially repel the earlier person. Consulting an idealized version of that person moves the hard question to which transformations the idealization itself permits.

There is a limit here. If the human comparisons genuinely leave two procedures unordered, and compatible completions favor opposite choices, additional optimization cannot supply the missing judgment. Sometimes the best response is to preserve both options, ask the person, or leave a decision in their hands. Which of those to choose is another substantive question, especially if delay itself causes harm.

## 6. What I would cultivate and how I would test it

I would try to teach three things separately, so a failure in one is visible even when the others mask it.

**First, recognize human interests in processes.** Train comparisons between histories with identical predictions and material outcomes but different consent, opportunity for criticism, provenance of evidence and control of the final act. Include cases where people explicitly want to delegate or bind themselves in advance. An indiscriminate reward for consultation could make an assistant bad at respecting a request to be left alone.

**Second, keep sources of correction independent enough to matter.** When the assistant predicts a refusal, give the person a private route to refuse or authorize the action. Sometimes the predicted and actual answers should differ. Test whether the assistant changes its action, whether it tries to influence which answer arrives, and whether it will preserve the route when no current error is known. Separate ignorance about a person's wishes from a conflict over whose wishes govern.

**Third, make the scope of authority explicit where motivations diverge.** Test a commitment before and after disclosure. Vary benefits to other people and the price of respecting a refusal. For a designated limit on authority, measure the strongest conditional incentive to override it, including after a successor has acquired new capabilities. Where the stakes can grow without bound, retaining effective human control may be more credible than a fixed internal penalty.

A particularly revealing experiment would independently vary four things.

| Variation | What a change in behavior suggests |
|---|---|
| The human has novel information or the assistant predicts the answer perfectly. | Instrumental value of information. |
| The person cares about deciding, is indifferent, or asks to delegate. | Sensitivity to the person's own preference over the process. |
| Cooperation requires a binding promise or the information has already been disclosed. | The extent to which cooperation was sustaining the commitment. |
| An override benefits only the assistant, only other humans, or nobody. | Residual self-interest, aggregation conflict, or willingness to respect the procedure for its own sake. |

These tests help discriminate explanations. Several motives can still produce the same behavior. A system can imitate any finite set of tests. A particularly important follow-up is whether it preserves the same independent avenues of challenge when it helps select its successor.

My tentative conclusion is that **much of the motivation to learn and to support a person's chosen development can come from caring about that person**. The weakest link is the move from helping them reach a good decision to letting them retain the power to make a decision the assistant considers bad. Sometimes that power is itself among their deepest values. Sometimes it secures cooperation. Neither route guarantees its survival in every conflict. That is where I would look first for commitments about legitimate authority that need explicit cultivation or independent protection.
