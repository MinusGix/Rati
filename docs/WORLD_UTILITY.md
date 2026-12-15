# Caring about a world you will never see

Suppose I care whether someone beyond my future light cone suffers. There are two questions I can ask about that preference. Would I judge the two histories differently if I could describe them side by side? Could the difference change any choice available to me? A yes to the first is compatible with a no to the second.

[WorldUtility.lean](../Rati/Bridge/WorldUtility.lean) checks the named results below. The interpretation of human preferences and the proposals about revision are hypotheses.

## 1. What a physical agent can use

Separate the physical input, the representation computed from it, and the subject of evaluation. An agent can use a local record $h$ to compare interventions by

$$
S_h(a)=\sum_e \mu(e\mid h)\,U(W(a,e)).
$$

Here $e$ holds fixed the background conditions and $W(a,e)$ is the resulting history. Nothing in this calculation needs a signal arriving from the future. The agent can compute a forecast with local machinery. Whether the forecast tracks the intended fact is another question.

A fixed utility $v$ over the agent's record makes a stronger commitment. Two histories with the same complete record receive the same value. Write $o(w)$ for the record of history $w$. A possibly partial score $u$ can be matched on its defined entries by some $v(o(w))$ exactly when no two defined entries disagree on a shared record (`partial_record_iff`). A match leaves every record without a defined judgment unconstrained.

The choice of record matters. If it includes my actions, an observer can reward my pressing the button. If it includes my beliefs, an observer can reward my being convinced that it worked. Neither automatically assigns the right score to the remote outcome. For a fixed model one can often reproduce decisions by scoring predicted effects. Ask whether the same scoring rule still works after changing the causal connection between the button and the effect.

### A one-way channel

Sending help costs one unit. It delivers two units of benefit if the channel is connected and zero otherwise. The sole receipt reports whether I sent it. The world scores are

| Action | Connected | Disconnected |
|---|---:|---:|
| Withhold | 0 | 0 |
| Send | 1 | −1 |

In `receipt_separation`, every adaptive test built from these receipts gives identical answers in the two contexts. The preferred action reverses. No fixed utility over the receipts preserves both comparisons. Nevertheless, at a specified prior I prefer sending precisely when the probability of connection exceeds one half (`send_iff`).

This example distinguishes **no return signal** from **no influence in either direction**. In the former I might help without ever learning the result. In the latter the remote fact can still matter to my assessment of a history.

## 2. When does the hidden part cancel?

Let $X(a,e)$ be the record and $u(a,e)$ the world score. Given a record score $v$, it preserves all pairwise payoff differences in every context exactly when

$$
u(a,e)=v(X(a,e))+c(e)
$$

for some function $c$ independent of the action (`gaps_iff_offset`). This is a statement about cardinal differences. Mere agreement on which action wins is weaker.

Under a common probability distribution on contexts, the offset cancels from expected differences (`offset_cancels`). A person who cares intensely about a causally isolated stranger can make exactly the same choices as one who is indifferent. Behavior on this menu cannot establish which person we are observing. Political or moral conclusions about the stranger's standing do not follow from cancellation.

Two ways to break cancellation are particularly relevant to [preference composition](PREFERENCE_STRUCTURE.md).

### A shared cap

Local help produces $x\in\{0,2\}$ units of benefit at cost $x/2$. Remote benefit $z\in\{0,2\}$ is beyond my control. With the additive score $x+z-x/2$, helping always gains one. With a shared cap,

$$
U(x,z)=\min(2,x+z)-x/2,
$$

helping gains one at $z=0$ and loses one at $z=2$ (`shared_cap_reverses_help`). The uncertainty matters even at an ordinary Bayesian prior. Capping a total can make helping one individual depend on how fortunate an unrelated individual is. Capping a residual taste for art and capping all moral concern are very different design choices.

### Worst-case evaluation

Consider the following decision under two possible contexts. The remote event subtracts four from both actions in context two.

| Action | Before | Worst | After | Worst |
|---|---|---:|---|---:|
| Safe | $(1,1)$ | 1 | $(1,-3)$ | −3 |
| Risky | $(0,3)$ | 0 | $(0,-1)$ | −1 |

Maximizing the minimum total score now selects the risky plan (`maximin_offset_reversal`). Every fixed prior gives the same ranking before and after the change. The remote cost is shared across the actions but varies across contexts, and the worst context can differ by action.

This exposes a choice between comparing worst total scores and comparing actions *within* each model before taking the worst difference. The latter cancels the common offset. It can also leave a pair incomparable. If the ambiguous remote cost can be combined independently with every local context, the same worst remote cost may simply be added to every plan. Worst-case reasoning alone does not force the reversal.

## 3. A concept can fail before a preference does

There are at least four questions I might be trying to answer about a new kind of mind.

| Unresolved question | What might settle it? |
|---|---|
| Empirical — Is this mind in pain? | Evidence under an agreed concept |
| Ontological — Which features, if any, make this architecture an instance of pain? | A better account of how the concept applies |
| Normative — Given its experiences, what obligations do I endorse toward it? | A judgment about its standing and competing claims |
| Reflective — How should I investigate this and revise my commitments? | Deliberation about evidence, authority and the risk of convenient answers |

A credal set over physical histories addresses the first question once an interpretation is fixed. For the second and third, retain several interpretations or leave the entry open. Assigning zero to an undefined entry quietly makes a substantive comparison with everything else.

The fourth question can already have a practical answer. I may prefer leaving an unfamiliar computation alone until I understand it, even if I cannot say whether its continuation is good or bad. Throughout this section, **partial** describes the table of world judgments we chose to expose. The agent may have a complete ranking of its available plans, including plans for investigation, restraint and later revision.

[OntologyAndDrift.lean](../Rati/Irrationality/OntologyAndDrift.lean) assumes a fine score against which to measure approximation error. Here take a partial evaluation $u:W\to\mathrm{Option}(R)$ instead. One completion assigns the same value to a world whichever plan reached it. For distributions $p,q$ over a common finite world space,

$$
\Delta_f=\sum_w (p(w)-q(w))\,u_f(w).
$$

* `gap_independent_iff` proves that all completions agree on the gap precisely when $p(w)=q(w)$ at every unresolved world, if entries can be filled independently without bounds.
* `arbitrary_gap_of_unknown` shows why the qualification matters. A single unresolved world with unequal probabilities can produce any gap if its value is unrestricted. Even a tiny probability difference suffices.
* `adverseFill_minimizes` allows each unknown value an interval. To find the least favorable gap, take the low endpoint where $p$ has more mass and the high endpoint where $q$ has more. Keep every settled judgment fixed.

For instance, a settled advantage of 3 survives an extra 0.01 probability on one unresolved outcome valued in $[-100,100]$ if all other unresolved probabilities coincide. The worst gap is 2. The same calculation with unbounded valuations provides no guarantee.

**The coordinates of partiality matter.** If a new kind of mind appears under both plans in otherwise different histories, assigning unrelated unknown values to those whole histories may destroy an important shared constraint. Suppose the missing judgment is a common weight $t$ in $U_t(w)=U_0(w)+tN(w)$. By `weightedGap_eq`, the uncertain term in the comparison is $t(\mathbb E_p N-\mathbb E_q N)$. The gap is independent of $t$ exactly when both plans have the same expected $N$ (`weightedGap_independent_iff`), even if their distributions over complete histories are disjoint. A theory of composition can tell us which unknowns should be shared.

## 4. Wanting to become someone who cares about the world

Imagine choosing a successor just before permanently losing contact. One successor preserves a comforting record of being helpful. Another expends real resources to make its promises come true after contact ends. Give both the same chance of producing every remaining observation of the chooser, including the experience of choosing if that counts as an observation.

A fixed expected utility of that observation stream cannot strictly prefer either successor. A current preference for one can still arise from valuing the successor's actions, the future of the beneficiaries, or fidelity to an endorsed procedure. If the chooser can observe which successor it installed, satisfaction with the act of delegation is another explanation. A thought experiment that erases that difference tests the form of a representation. It need not be an experiment we can run.

A promising model of a human is a set of settled comparisons plus commitments about **how to extend them**. For example, I can judge that an honest discovery of suffering should change what I do, and that hiding the evidence should not count as alleviating it, while remaining unsure which unfamiliar processes are capable of suffering. This leaves room for both genuine discovery and the formation of new judgments.

[Leaving an unfamiliar computation alone](VALUE_EXTENSION.md) develops this example. It separates a present preference for restraint from the option to act on later judgments, and tests how much of the case against deliberate blindness follows from comparisons already endorsed today. Which extensions deserve endorsement remains open.
