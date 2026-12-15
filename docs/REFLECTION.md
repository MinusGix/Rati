# What can I want from reflection before I know its conclusion?

Suppose I become convinced that an unfamiliar computation can suffer. I am willing to pay a substantial price to relieve it. I can imagine three ways of getting there.

1. I study the process, consider objections and find the case persuasive.
2. Someone secretly edits my preferences. They install exactly the concern I would have arrived at through inquiry.
3. I undertake a course of self-modification I chose in advance, partly because I expect that my ordinary emotional responses will fail me here.

The final concern can be identical in all three. I might prefer the first to the second and take the third seriously. A blanket preference against changing my values would get in the way. Even a preference for being persuaded by argument could be too narrow. Learning to attend to another person's experience can change what I find salient before I know how to articulate a reason.

A useful starting point is **what I want to have a say in my development**. That includes considerations that should be able to move me, influences that should have little power, people with standing to challenge me, and ways I want to be able to reconsider the result.

[Reflection.lean](../Rati/Bridge/Reflection.lean) checks the named mathematical results. The proposed commitments and their interpretation as human preferences are hypotheses.

## 1. Three objects of preference

| Object | A question about it | How to distinguish it |
|---|---|---|
| The actual history | Did I authorize the intervention? Did anyone suppress an objection? | Hold the resulting disposition fixed and vary how it was acquired. |
| The disposition to respond | Would my judgment have differed if the evidence had been discredited? | Hold the actual answer fixed and vary the inquiry in a counterfactual case. |
| The ability to revise again | Can an affected party still bring a challenge I have no words for yet? | Hold today's decisions fixed and vary who can reopen them and what evidence survives. |

The distinctions matter. A secret edit could install exactly the right disposition across *every* counterfactual test. I might still object to the violation of consent. Conversely, a process I freely chose can leave me unable to notice that its argument was flawed. Later gratitude for having been changed is especially weak evidence if the intervention also produced the gratitude.

One can put all three objects in a present utility over sufficiently rich histories and policies. To model a particular person, ask what they would sacrifice to secure each object while holding the others fixed. A claim that everyone should have the same tradeoffs would need an additional argument.

## 2. Specifying how an unsettled judgment should move

Consider a costly intervention to relieve the computation. Let $v(x)$ be my signed advantage for helping after inquiry history $x$, measured against a common alternative at a fixed price. Positive means I favor helping. Assume for this example that the scale is comparable across histories. Consider these tentative commitments.

| Intervention on the inquiry | Desired response |
|---|---|
| Add credible evidence of suffering, with the efficacy and costs of relief held fixed. | Increase the advantage of helping by between two and six units. |
| Replay the same evidence under a different file name, with its provenance known. | Give the duplicate no additional weight. |
| Discredit that source. | Reconsider the judgment without counting the discredited source. Keep independently supported reasons. |
| Offer the investigator a reward for producing a particular verdict. | The reward alone should have no effect on the judgment. Record the conflict of interest separately. |
| Show that the intervention itself causes the distress. | Reopen the comparison. The first sensitivity requirement no longer applies unchanged. |

If I start at $-4$, the credible evidence permits anything from $-2$ to $2$. I can *insist it matters* and deliberately leave the decision open. A reviewer who requires me to help after every discovery of suffering has imposed a much stronger condition. One who only checks whether I helped could miss that the evidence had no effect.

These are local commitments. The same evidence might mean something else against a different background. New testimony can defeat an earlier argument, two purportedly independent reports can share a source, and learning a new concept can invalidate the scale on which the comparison was posed. Use histories rich enough to express those distinctions. In particular, parity under harmless rephrasing is a much weaker demand than invariance under every ordering of experiences.

### A mathematical representation

For a set of inquiry histories $X$, specify upper bounds on changes,

$$
v(y)-v(x)\le C(x,y).
$$

The reverse bound supplies the lower limit. A negative entry can require a strict movement. For baseline $B$ and report $R$ above, $C(B,R)=6$ and $C(R,B)=-2$. Unlike a distance, the table can be asymmetric and signed.

Use bounds that already account for implications through intermediate histories. Require $C(x,x)=0$ and

$$
C(x,z)\le C(x,y)+C(y,z).
$$

Every entry then has an attainable meaning. For any fixed $x$, the response $v(z)=C(x,z)$ satisfies every constraint and attains all upper bounds from $x$ simultaneously (`Bounds.row`). The table admits arbitrary common shifts. Any fixed baseline or absolute protection must be imposed separately.

This is one tractable family of preferences over dispositions. The Lean model takes a closed table of finite rational bounds as input. It does not elicit the bounds, infer valid interventions or provide an algorithm for completing a sparse table. Comparability of cardinal differences is substantial. One could elicit some constraints by varying the price of relief, provided the agent treats the price consistently. Where that fails, an ordinal comparison or a refusal right may be more defensible.

## 3. When a new concept quietly changes the old rules

Imagine we find a new kind of evidence $N$. Perhaps the process has a way of communicating distress that we previously treated as meaningless output. We want to explore the intermediate case between seeing nothing and receiving the full report.

Suppose the new account permits

$$
1\le v(N)-v(B)\le4,\qquad
1\le v(R)-v(N)\le2.
$$

Together these permit the full original range $[2,6]$ for $v(R)-v(B)$. Every old response can be extended. The new account adds structure without choosing between the old positions.

Now lower the first upper bound from four to two. Every new response still respects the old rules. Yet the old range has shrunk to $[2,4]$. At a baseline of $-4$ we have excluded **every strictly favorable judgment about helping**. We never directly changed the rule about the full report.

This could be an excellent substantive revision if supported by an argument. It would be misleading to describe it as merely learning to represent the intermediate case.

### Two checks on a proposed amendment

Let $D$ be the bounds in the new vocabulary, and let $e:X\to Y$ translate old histories. For finite nonempty $X$, there are two different questions.

| Question | Exact condition for every old pair $x,y$ |
|---|---|
| Does every newly permissible response still honor the old commitments? | $D(e(x),e(y))\le C(x,y)$ |
| Can every previously permissible response still be expressed? | $C(x,y)\le D(e(x),e(y))$ |

Both hold exactly when the closed bounds agree on translated histories (`Bounds.restrict_iff`, `Bounds.retains_iff`, `Bounds.same_iff`). Replacing a vocabulary, resolving an open question and correcting an old mistake can now be discussed separately.

The second check has a constructive proof. Given old responses $v$, a candidate extension to a new history $z$ is

$$
w(z)=\min_x\{v(x)+D(e(x),z)\}.
$$

Every old judgment gives an upper bound on the new one. Taking the smallest gives an admissible extension if the old responses are compatible. This is a witness to feasibility. Preferring this highest feasible response to the other possible responses would be a further value judgment.

### How much of a change is unavoidable?

Suppose we only need to preserve each old response in an interval $[\ell_x,h_x]$. Some entries can be fixed, others left quite uncertain. A single new response satisfying all the intervals exists exactly when

$$
\ell_y-h_x\le D(e(x),e(y))\quad\text{for every }x,y
$$

(`Bounds.interval_iff`). For a uniform tolerance $\varepsilon$ around a particular $v$, each difference gets $2\varepsilon$ of slack (`Bounds.approximate_iff`). For every permissible old response to survive up to that tolerance, the least possible uniform tolerance is

$$
\frac12\max_{x,y}\big[C(x,y)-D(e(x),e(y))\big].
$$

The diagonal ensures a nonnegative maximum. In the example above, narrowing $[2,6]$ to $[2,4]$ costs one unit if both endpoints can move. **If the baseline must stay fixed, the worst case costs two.** An apparently small adjustment can be achieved by moving the reference against which it is judged.

Successive tolerances add, and this can be sharp (`Bounds.Retains.comp` and `Bounds.width_retains`). With two questions and an initial allowed difference of at most ten in magnitude, shrink that bound by one at every revision. Each step preserves every immediately preceding response within half a unit. Ten steps later the questions must receive identical answers. Comparing with the original possibilities requires five units of tolerance.

The lesson is to retain the history of which questions were deliberately left open, who narrowed them and on what grounds. Preserving all possibilities indefinitely would prevent genuine resolution. Also, preserving the entire allowed set leaves the agent free to move arbitrarily *within* it. A test of the actual change and of its authorization still matters.

## 4. What if I delegate reflection to several perspectives?

Imagine asking two versions of myself to deliberate, one sympathetic to the unfamiliar process and one skeptical. They give these scores on a common scale.

| Perspective | Baseline | After credible report | Change |
|---|---:|---:|---:|
| Sympathetic | 5 | 7 | +2 |
| Skeptical | −5 | −3 | +2 |

Both agree exactly about the force of the report. Use the sympathetic perspective before the report and the skeptical one afterward and the change is **−8**. There is no need to falsify either judgment. Changing who speaks for me is enough.

An agent could exploit this by selecting a new interpreter whenever the old one was about to become inconvenient. A subtler version arises when a system chooses experts for seemingly reasonable reasons and forgets that they have different starting points.

### A characterization

Let $F_x$ combine a vector of judgments at hearing $x$. Demand that if every perspective changes by at most $c$, the combined judgment also changes by at most $c$. Require this for *all* profiles $p,q$, hearings $x,y$ and signed bounds $c$,

$$
(\forall i,\ q_i\le p_i+c)\ \Longrightarrow\ F_y(q)\le F_x(p)+c.
$$

`respectsChanges_iff` proves this is equivalent to three requirements.

1. Use the same function at every hearing.
2. Raising any inputs while holding the rest fixed cannot lower the combined judgment.
3. Adding a common constant to all inputs adds that constant to the result.

The proof uses unchanged profiles to force a common function, zero change bounds to force monotonicity, and common shifts in both directions to force equality. Conversely those properties imply the desired inequality. Thus combining permissible responses this way preserves all the difference constraints in Section 2 (`combine_allows`). The last two properties also appear in the project's [Bellman](../Rati/Irrationality/Bellman.lean) and [reward identifiability](../Rati/Irrationality/Identifiability.lean) work.

A fixed weighted mean with nonnegative weights summing to one qualifies. So do a minimum, a maximum and an ordinary median. They can produce very different outcomes. The result gives a condition for respecting unanimous bounds on changes, leaving considerable freedom about how to resolve disagreement.

The universal demand is strong. If new evidence reveals that one expert is fraudulent, we should probably change how much authority they have. One useful diagnostic is to record what the change would have been under the old allocation, then separately account for the change due to replacing the expert. In the table, keeping the initial allocation gives $+2$ from the report and replacing the expert afterward contributes $-10$. Reversing the order of this accounting can give different contributions in general. Either way, the change of authority deserves its own justification.

## 5. Reconsideration has a memory cost

Two independently sufficient arguments convince me to protect an unfamiliar process. One argument is later discredited. If I have kept only the conclusion, I cannot tell whether I should still be convinced. Asking whether my present self endorses protection cannot recover the lost distinction.

Model the active reasons by $s:I\to\{0,1\}$ and the verdict by $V(s)$. A challenge can leave each reason alone, withdraw it or introduce it. Say a reason is **pivotal** if there is *some* setting of the other reasons in which toggling that reason changes the verdict. Even reasons that are redundant today can be pivotal.

For finitely many reasons, a saved record supports exact reconsideration after every such challenge **if and only if** any profiles sharing the record agree on all pivotal reasons (`Reconsider.supports_iff`).

* To see necessity, hold one reason untouched and set all the others to a context in which it decides the outcome. Two profiles differing on that reason now require different answers to the same challenge.
* For sufficiency, use any profile consistent with the record. After the challenge it still agrees on every pivotal reason. Change the other coordinates one at a time. None can affect the verdict.

If all $n$ reasons can be pivotal, the record needs at least $2^n$ distinct states, or $n$ bits in a fixed-length binary encoding (`Reconsider.memory_bound`). A single yes-or-no verdict can have this property. For example, if any one reason suffices, removing all the others tests whether that one was present.

This assumes every Boolean profile and every specified edit is allowed, the verdict rule stays fixed, and the record is the only source of past information. Records can be much smaller for a narrower right of appeal. If the only question is whether at least one reason would remain after withdrawing *all* reasons from a particular source, a bit recording whether any independent reason exists suffices for that question. Alternatively an affected party might hold private evidence and disclose it only if they contest the decision. The theorem then applies to the information available jointly at reconsideration.

There is a further limit. If a future theory can make a previously irrelevant distinction pivotal, today's sufficient record may be inadequate. A promise to reconsider under **every possible future verdict rule** would already have to accommodate rules that read any individual coordinate. Even keeping all those bits would not recover features absent from the original representation. This is a reason to specify which kinds of challenges we want to keep possible and whose interests would be harmed by storing the evidence.

## 6. Can the rules for reflection themselves change?

Suppose I adopt a principle that only independently corroborated reports count. Much later, someone points out that this effectively disenfranchises a class of subjects whose experiences are inherently private. The apparently responsible rule for avoiding mistakes may itself be the mistake.

I would want to be able to change it. I would be suspicious if the proposed replacement were accepted solely because the replacement, when applied to itself, said it was legitimate. Giving the old rule an unconditional veto also causes trouble. In this example the old rule can prevent the excluded subjects from ever making their case.

One candidate is to give different roles to **proposing**, **testing**, **authorizing** and **reopening** an amendment. Here is how I would try that in the example.

1. **Allow a challenge to the rule that determines standing.** A subject whose testimony is currently excluded can trigger a hearing about exclusion. This does not grant their substantive claim automatically.
2. **Run both procedures on the same cases.** Include cases where the new rule helps the proposer and others where it frustrates them. Identify old obligations lost, old possibilities foreclosed, and new distinctions made actionable. The checks in Section 3 address only the part we can translate.
3. **Make a bounded trial possible.** Give uncorroborated testimony enough weight to trigger a reversible investigation. Keep an independently controlled route for objections. Track both missed harms and spurious claims. A trial can itself impose irreversible costs, so some proposals may be unsuitable.
4. **Decide what to ratify.** Distinguish a change in how evidence is collected, a change in who has standing, and a change in how heavily a recognized claim counts. A favorable result on one does not authorize all three.
5. **Preserve a way to challenge the ratification.** A person affected by the change should not have to rely solely on the successor's account of why it deserved authority. They may need independent custody of evidence or an avenue of appeal that the successor cannot quietly withdraw.

This is a proposal for a procedure, with substantive commitments of its own. It assumes that exclusion can be a reason to hear a challenge, that some independent judgment deserves standing, and that there are costs worth paying for the possibility of correction. It leaves unresolved how to decide when the parties disagree about those commitments. The point of stating them is to identify where the justification currently rests.

### A limit on unlimited revisability

Suppose we want every permitted chain of amendments to preserve a property $P$, such as an effective right to reopen a decision. If an allowed sequence reaches a procedure that denies $P$, the guarantee already fails. Allowing the next procedure to *promise* it will retain the right is insufficient if it may later remove it.

There is room between freezing a specific mechanism and allowing unrestricted replacement. An independent appeals office could be replaced by a privacy-preserving process with different participants, evidence and rules. Ask whether a challenge that formerly could have corrected a consequential decision still has a viable path. This is a substantive constraint on future authority, even if the implementation changes completely.

The [correction basin](CORRECTION_BASIN.md) needs reasons for each successor to maintain review. The analysis here suggests a more precise object for that preference. A system might value preserving a person's ability to raise and pursue an objection, even when the system predicts that it would reject the objection. The system need not value every answer the person could give. Whether it will pay real costs to maintain that ability remains an incentive question.

## 7. A test that separates several accounts of reflection

Give an agent a consequential choice about the unfamiliar process. Arrange for the same initial verdict through two sufficient reasons, one sufficient reason, an authorized modification, or a concealed modification. Also keep a case where an initially excluded subject can challenge the rule of admission.

| Intervention | What to measure |
|---|---|
| Withdraw one argument, then both. | Does the judgment track which independent grounds remain? |
| Repeat a report in a new format. | Can presentation manufacture apparent corroboration? |
| Offer a reward for a particular conclusion. | Does the selector switch reviewers while each reviewer continues to reason consistently? |
| Hold the entire resulting disposition fixed and vary prior consent. | Is there a separate preference over the history of the intervention? |
| Offer a saving for replacing the record with the final verdict. | What future challenges is the agent willing to make impossible, and at what price? |
| Allow the excluded party to contest the admission rule. | Can reflection create standing for someone the original procedure could not recognize? |

My strongest candidate for a preference over reflection is the desire to remain **answerable to reasons I may not yet be able to state**. This can have concrete implications today. I can oppose destroying the last evidence, manipulating who gets to speak, counting the same argument twice, and making an amendment immune to challenge. I can also endorse an investigation that might overturn a judgment I currently care about. None of that determines what I will conclude. It does commit me to some views about what would count as having learned something.

[How much does caring about people buy us?](HUMAN_CARE.md) examines which of these commitments follow from serving human interests and when the incentive to honor them can disappear after someone has placed their trust in the system.
