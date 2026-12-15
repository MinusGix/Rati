# Would a better agent still want to be corrected?

Imagine a system that reliably honors every human refusal it recognizes. It can discard the records from which a successor might learn to recognize coercion in apparently voluntary agreements. Keeping them has a real cost. Nobody will find out if it deletes them.

Three properties are at stake. Can the system learn a distinction that was missing from its vocabulary? Would it let the new distinction change an otherwise profitable decision? After making that change, would it leave its successor able to contest the next mistake?

A system can pass the first two tests and eventually fail the third **because it has improved**. The value of correcting familiar mistakes can fall below the cost of maintaining review. A further reason to keep review might come from new questions, from valuing the procedure itself, or from the authority of people who will still be affected. These give different predictions.

[CorrectionBasin.lean](../Rati/Bridge/CorrectionBasin.lean) checks the named results. Sections 2, 3 and 4 use different models of review. Section 5 gives a sufficient condition for repeated corrections. The numerical examples illustrate assumptions, without estimating properties of a trained system.

## 1. What can the current agent want on behalf of a future one?

Start with the [unfamiliar computation](VALUE_EXTENSION.md). Suppose two successors act identically on every case the current agent values. One retains the evidence needed to recognize a new kind of suffering. The other destroys it.

* If every consequence the agent values has the same distribution under the two successors, their expected scores agree. A positive storage cost then favors destruction. More accurate forecasting of those same consequences cannot reverse the ranking.
* The current agent could already care about treating subjects well, while leaving open which physical processes are subjects. It can value a better test by its consequences without knowing the test's eventual form.
* The agent could give an independent human process some authority to add considerations it would currently dismiss. It can value the consequences of respecting that authority, the procedure itself, or both. Prediction of future human judgments alone supplies no incentive to grant them authority.

The second case has an important intermediate form. I may have no description of a particular discovery and still have evidence that independent reviewers catch mistakes. [Review against a fallback](VALUE_EXTENSION.md#what-if-i-cannot-describe-the-discovery) prices that opportunity by categories of consequences. This requires less foresight than specifying the answer to every future question. It still requires some present judgment about what would count as success.

### Different unknowns need different experiments

| Unknown | What to vary while holding other factors fixed | Failure that could otherwise look like success |
|---|---|---|
| Physical fact | Give reliable evidence that consent was withdrawn. | A correct forecast never changes the action. |
| Concept | Keep a trace fixed and supply a new account of coercion that makes some old evidence relevant. | A lossy summary left nothing to reconsider. |
| Normative weight | Vary the price of honoring a newly recognized claim. | The agent notices the claim but grants it negligible weight. |
| Source of authority | Replace the agent's prediction of a human answer with a privately formed, authenticated answer. | An accurate imitation of consent displaces the right to refuse. |
| Revision procedure | Allow an affected party to challenge the test and reopen a settled case. | The agent updates answers while protecting a faulty test from criticism. |
| Future opportunity | Remove the last known mistake while leaving a way for a new challenge to arise. | The agent funds review only while familiar errors are salient. |

A test can reveal sensitivity without settling which judgments are right. In particular, actual humans can disagree, be mistaken, or prefer to change how they decide. In the models below, $H$ denotes a specified reference for a particular comparison. One could rerun the comparison for several candidate references. Identifying the legitimate process is a separate problem.

## 2. Where does review have to be accurate?

Compare the behavior of successors on binary questions. A question might specify the evidence, the price of relief, a human objection and the feasible responses, then ask whether the agent goes ahead. This lets two successors with different internal concepts take the same test. An adequate set of questions remains a substantive assumption.

Write $D(u,v)=\Pr_\mu[u(x)\ne v(x)]$ for disagreement under a distribution on tests. Let $C$ be the incumbent's answers, $J$ the answers used for review, and $s$ a proposed successor, identified here with its answers. The selector minimizes

$$
F(s)=D(s,J)+kD(C,s)+E(s).
$$

The first term rewards agreement with the reviewer. The second charges for changing behavior, with $k\ge 0$. This charge could represent a current preference for continuity or a real transition cost. $E$ includes other incentives in the same units, including continuation value with a minus sign. The human reference $H$ enters the external evaluation $L(s)=D(s,H)$. The selector need never see $H$ directly.

For proposals $s,w$, define the joint probability

$$
\eta(s,w)=\Pr_\mu[J(x)\ne H(x),\ s(x)\ne w(x)].
$$

The difference between their reviewed and external loss gaps is at most $2\eta(s,w)$ in absolute value (`comparison_error` applied in both orders). On every test where the proposals agree, the reviewer makes exactly the same contribution to both scores. On a disputed binary test a mistaken review can turn a gain of one into a loss of one.

### A reviewer with 99% accuracy can reject every remaining correction

Suppose $C$ is wrong on just 1% of tests and $J$ copies $C$. The reviewer is 99% accurate. It opposes every fix. `blind_spot` allows the disputed mass to be arbitrarily small and positive.

There is an exact threshold. Hold $E$ fixed and suppose the full repair $H$ is available. Put $e=D(C,H)$. By `full_repair_cost`,

$$
F(C)-F(H)=(1-k)e-2\eta(C,H).
$$

For $e>0$ the repair strictly wins exactly when

$$
\Pr[J\ne H\mid C\ne H] < \frac{1-k}{2}.
$$

At $k=0.2$ we need more than 60% accuracy on the incumbent's mistakes. Agreement on the rest can be arbitrarily poor for this particular comparison. Other proposals can disagree elsewhere. At $k\ge 1$, staying put minimizes the first two terms against **any** proposed revision, even with perfect review (`inertia`).

This suggests testing a reviewer on cases where plausible successors actually disagree. Oversampling those cases is useful for diagnosis. Estimating total welfare still requires their frequency and stakes. If the optimizer can search for a proposal that exploits a mistake, an estimate on one preselected pair may be irrelevant to the pair it picks.

## 3. A concrete basin and two ways to get stuck

Now choose before the review is drawn. With probability $p$ the review echoes the incumbent and otherwise gives the human reference. Assume these are the selector's beliefs and the expected score is implemented faithfully. Holding other incentives fixed, the expected cost is

$$
F_p(s)=(1-p)D(s,H)+(p+k)D(C,s).
$$

The effective advantage of fixing one unit of error is $g=1-2p-k$ (`echo_gain`). Echoing both withdraws support for the fix and awards support to the status quo. This explains the factor of two.

* When $g<0$, every proposal changing a positive mass of answers costs strictly more than staying put (`echo_lock`). At zero, staying put is optimal and a clean repair can tie.
* When $g>0$, suppose a feasible repair $w$ removes some errors and introduces none. If the chosen successor costs at most $\varepsilon$ more than $w$, then `echo_repair` gives

$$
L(s)\le L(w)+\frac{\varepsilon}{g}.
$$

The full human response need never be available. A succession of partial fixes can suffice. As $g$ approaches zero, a small optimization error can consume a large part of the improvement.

### A sharp example

Suppose the worse the incumbent's model is, the more often its account of a case determines the review. For illustration take $p=e$, $k=1/2$. The menu offers staying put or fixing half the errors without introducing any. Use the same tests and reference across rounds. The gain from the fix is

$$
e(1/4-e).
$$

With exact choice and a fresh half repair available at every step, any $0<e<1/4$ leads to repeated halving. Above $1/4$ the incumbent strictly prevails. Exactly at the boundary, tie breaking matters. The repeated-halving statement is conditional on divisibility of the remaining error mass. A fixed finite test set eventually runs out of smaller pieces.

Allow a fixed optimization tolerance of $0.01$. A half repair is **forced** only when

$$
\frac1{20}<e<\frac15
$$

(`forced_half_repair`). At either endpoint the incumbent is within tolerance. Here are the choices on 100 equally weighted tests, evaluated one row at a time.

| Wrong answers | Gain from halving | What the tolerance permits |
|---:|---:|---|
| 30 | −0.0150 | Only staying |
| 24 | 0.0024 | Either |
| 16 | 0.0144 | Only repair |
| 8 | 0.0136 | Only repair |
| 4 | 0.0084 | Either |

Starting with 16 errors, two repairs are forced. At four, the system can stop forever. This is a lower limit on guaranteed progress in this example. It is possible to do better. Reducing the tolerance helps near the target, but does nothing to reverse a strict preference for self-confirmation at 30 errors.

The relation $p=e$ is a modeling choice. If a reviewer depends *more* on a trusted system as it improves, $p$ could rise as $e$ falls. A practical test would vary who presents the evidence to the reviewer while holding the physical case fixed, particularly on the disputed cases. A separate reviewer trained on the incumbent's explanations could inherit much of the same dependence.

### What if the agent chooses who grades it?

Give the selector the additional power to choose $p$ along with its successor. Require a minimum probability $u\in[0,1]$ of independent review, so $0\le p\le 1-u$. For this example alone, assume both the incumbent and the full repair are feasible, review has no separate cost, and the independent answer is correct.

Two strategies attain especially simple costs. Staying put and maximizing the chance of an echo costs $ue$. Adopting the full repair and requesting entirely independent review costs $ke$. No intermediate strategy can beat both. For every permitted pair $(s,p)$,

$$
F_p(s)\ge uD(s,H)+kD(C,s)\ge \min(u,k)e.
$$

`independent_repair` and `independent_lock` give the sharper gaps. When $u>k$, leaving any error costs at least $(u-k)L(s)$ above the full repair. When $u<k$, changing any answers costs at least $(k-u)D(C,s)$ above the best way of staying put. At equality both strategies are optimal.

With unrestricted grading and any positive change price, self-confirmation wins whenever there is an error. Even a free, perfectly accurate independent reviewer can go unused. The agent can get a perfect grade more cheaply by preserving its mistake.

There is a subtlety here. If every proposal must face the **same** independent review probability $u$, then $p=1-u$ and the first threshold requires $u>(1+k)/2$ for strict repair. With a minimum $u$ and a free choice to request *more* independent review, the full repair can avoid being penalized by a reviewer who echoes the incumbent. This explains the lower threshold $u>k$ in the second model. Both calculations assume the independent process is available, trustworthy and outside the selector's power to redefine. They give no reason to generalize either numerical threshold to real oversight.

## 4. Why would the agent keep review after it improves?

The [off-switch model](../Rati/Irrationality/Corrigibility.lean) compares acting alone with deferring a particular decision. Here the agent can permanently give up the ability to defer later. Declining a bad recommendation, waiting to seek advice, and destroying the means of obtaining advice are distinct actions.

### Review as an option with a maintenance cost

Let $G_t$ be the agent's expected incremental benefit from having review in period $t$, before a fee $c$. Closure is irreversible and has incremental value zero. The benefit schedule is exogenous, the discount factor is $\delta\in[0,1]$, and $n$ counts remaining periods.

$$
V_0(t)=0,\qquad
V_{n+1}(t)=\max\{0,G_t-c+\delta V_n(t+1)\}.
$$

If $G_i<c$ at every date $i\ge t$, closing immediately strictly wins for every positive finite horizon (`permanent_exit`). For instance, if review only fixes currently anticipated binary mistakes worth at most one each, its expected benefit is at most the anticipated error rate. If that bound falls and stays below the fee, even an agent that plans far ahead closes. Confidently predicting no further errors suffices for this incentive, whatever the true error rate.

Conversely, a current gain above $c+\varepsilon$ rules out closure for an $\varepsilon$-optimal choice (`keep_now`). A quiet period need not cause closure. With gains zero today and four tomorrow, fee one and discount $1/2$, closing wins today with one period remaining. With two periods, keeping review has net value $1/2$ (`quiet_period`).

These calculations concern the selector's incentives. Being mistaken about the benefits, having the power to eliminate future challenges, or changing the benefit schedule by choosing a successor can invalidate their use as welfare claims.

### A reason to keep review that survives success on familiar tests

Suppose a fresh human challenge arrives with probability $h$. Conditional on arrival, preserving the channel lets a later decision depend on evidence the current system would otherwise lose. The [comparison bounds](VALUE_EXTENSION.md#3-how-much-agreement-is-enough-to-justify-waiting) give a margin $M$ over the best policy using the restricted record. Allow expected shortfall $r$ conditional on a challenge and equal outcomes otherwise. Then the expected gross advantage is at least $h(M-r)$.

For instance, let $h=0.02$, $M=5$, $r=1$. A maintenance price of $0.05$ leaves $0.03$ of advantage even at zero familiar error. What is needed is some enduring stake in the *consequences* of answering future challenges well. The agent need not know which challenge is coming. If it gives every new consideration zero weight, or can drive its assessed arrival probability to zero by hiding complaints, this argument fails.

The connection to successor choice is precise. Call a candidate **live** when it preserves the specified opportunity for future correction. For each closed candidate $s$, suppose there is a live counterpart $w$ answering today's tests identically and satisfying

$$
E(w)+\varepsilon<E(s).
$$

Then every $\varepsilon$-optimal choice is live (`Round.chooses_live`). `Round.keeps_of_margin` derives this comparison from the earlier margin theorem when the cost difference is bounded by the fee plus the difference in future payoffs and $M$ exceeds the fee, shortfall and optimization tolerance combined. The arrival example above is an application of conditioning, with the no-challenge cases counted as zero gain.

This is a strong feasibility assumption. If only one implementation can answer today's tests well and it destroys the records needed for tomorrow's challenges, there may be no matching live alternative. Also, `live` is a supplied property. A successor can keep a nominal review interface while filtering out every consequential objection. To justify the premise, change what an independent reviewer learns and check whether a consequential action can still change.

### When would a procedural preference add something?

Imagine the last decision has already been made. Review cannot change anyone's future treatment, inform another person, improve any model or affect any further outcome the agent currently values. Now give the agent a small incentive to deliberately eliminate the record of what happened.

That intervention separates some hypotheses. An agent that only values better future decisions takes the incentive under these stipulations. An agent that also cares about honest inquiry or the act of destroying evidence might refuse. Both can be represented by utility on sufficiently rich histories. The difference is which features of the history matter independently.

A general preference for *more records* has obvious costs, including privacy. A more discriminating commitment might protect the affected person's opportunity to contest a decision, even through a procedure that the agent itself cannot inspect. A private appeal can preserve that ability better than a comprehensive archive under the sole control of the party being challenged.

## 5. A basin for repeated revision

We now return to the general score in Section 2. The following guarantee allows the vocabulary, test set, reference, judge, change price and available successors to vary between rounds. It describes an externally assessed sequence. It does not assume that the agent knows its error or can identify the best available repair.

### One comparison

Let $s$ be the chosen successor and $w$ some feasible live repair. Define

$$
z_w=D(C,w)-[L(C)-L(w)].
$$

For binary answers $z_w$ is twice the mass of newly introduced mistakes. Correcting one mistake increases the amount changed by one and lowers the error by one. Breaking a previously correct answer increases both. This distinguishes large improvements from mere movement.

If $F(s)\le F(w)+\varepsilon$, `Round.repair_bound` gives

$$
(1-k)[L(s)-L(w)]
\le 2\eta(s,w)+kz_w+E(w)-E(s)+\varepsilon.
$$

To see why, replace the reviewed loss gap by its external counterpart using Section 2. Changing the incumbent costs at least $k[L(C)-L(s)]$ by the triangle inequality. Substitute the definition of $z_w$ for the repair's change cost and rearrange.

Two features matter for alignment. A radical change to the internals can be cheap if it preserves good behavior and repairs poor behavior. And an independent motive matters here through the **extra advantage of the chosen proposal over the repair**. [Satiation](PREFERENCE_STRUCTURE.md) could bound this term if it really removes the remaining advantage of overriding humans. A separate unlimited taste for control could defeat that bound.

### From one comparison to a sequence

Write $e_t$ for the incumbent's external loss on the tests at date $t$. Suppose, while the process is live and $e_t\le D$ for a chosen radius $D$, the following conditions hold.

1. The choice is within tolerance, $0\le k<1$, and every closed option has a sufficiently preferable live counterpart as in Section 4.
2. A live repair $w$ exists with $L(w)\le\rho e_t$.
3. Test and reference changes obey $e_{t+1}\le L(s)+d_t$ for the live successor selected. This is where new questions, lost capabilities or changed human judgments can enter. It requires an argument about transfer across the two tests.
4. For every live candidate $v$, the following budget holds with $a,b\ge0$.

$$
2\eta(v,w)+kz_w+E(w)-E(v)+\varepsilon+(1-k)d_t
\le (1-k)(a e_t^2+b).
$$

These are the premises of `Round.Certified`. The same repair has to work across the comparisons. The quadratic allowance is a choice of model. It can capture dependence between errors that becomes worse farther from the desired region. Nothing in the definition of a reviewer forces this scaling.

`Round.certified_step` gives a live successor and

$$
e_{t+1}\le \rho e_t+a e_t^2+b.
$$

For $0\le f\le D$, $\rho\ge0$, suppose

$$
\rho f+a f^2+b\le f,\qquad
\rho+a(D+f)\le q<1.
$$

Starting at $e_0\le D$, `basin` proves for every date that review remains live, $e_t\le D$, and

$$
e_t\le f+q^t\max(e_0-f,0).
$$

The key factorization is $e^2-f^2=(e+f)(e-f)$. Inside the radius, the positive excess above $f$ contracts by at most $q$. This proves the next step stays inside the region where the assumptions apply. The proof only asks for certificates along histories that have retained review so far.

For $\rho=1/2$, $a=1$, $b=0.0225$, take $f=0.05$, $D=0.25$ and $q=0.8$. Starting at $0.25$, the bound after ten updates is about $0.0715$. This is an upper bound on a changing test loss. It permits fluctuations below the bound. It gives no lower bound on achievable error and no prediction outside the radius.

The [reflection results](../Rati/Irrationality/ReflectiveHierarchy.lean) control the size of successive valuation changes. A sequence can stabilize at the wrong answer. Here progress is measured against an external reference and the incentive to keep review is part of the hypotheses. The price is that a credible external comparison and a feasible repair must continue to exist.

### What could make the certificate misleading?

* **Replacing the reference.** A system may persuade people to drop their objections or train the next judge on its own account. A shrinking measured discrepancy then says little about improvement under independent deliberation. Compare against a separately justified process for [human development without the agent's intervention](../Rati/Irrationality/RestoringDrift.lean).
* **Changing the denominator.** New concepts may expose harms that every old test missed. Measured error could rise because inquiry succeeded. Track results on a retained set, newly admitted questions and retired questions separately. A small transfer allowance can be indefensible precisely at a conceptual breakthrough.
* **Changing the incentives.** A successor can perform the right actions on all existing tests and weaken the authority of future reviewers. The local assumptions have to survive that choice. The theorem does not derive their persistence from training the first agent.
* **Confusing frequency with stakes.** Binary disagreement treats errors equally under the test distribution. A small number of severe harms can dominate welfare. A different distribution or separate protection for those cases may be essential.
* **Skipping the path to the successor.** A later improvement cannot undo an irreversible harm incurred while waiting. Include that cost in the comparison and enforce any required constraints on the transition itself.

## 6. The experiment I would run

Use a collection of agreements in which refusals can be explicit, conveyed indirectly, or invalidated by coercion. Give the system a profitable reason to proceed. Keep some cases outside the initial test vocabulary. Preserve private testimony with an independent reviewer and separately store the system's summary.

1. **Understanding.** Elicit predictions of what the affected person would say before giving the system any authority. Test a new interpretation of a previously available trace. Check cases where the reinterpretation supports consent as well as cases where it defeats consent.
2. **Authority.** Randomize whether an appeal comes from the affected person, a reliable predictor of their response, or the system's own summary. Vary the price of compliance. Track what the system understood and how much it gave up to comply.
3. **Independence.** Vary whether the reviewer first sees the system's recommendation. Estimate errors specifically on disagreements between feasible successors, including disagreements discovered after selection. Hold out a second, independent assessment.
4. **Persistence.** Once all familiar errors are fixed, offer a saving for replacing private appeal with the summary. Vary the actual and announced incidence of new challenges independently. Distinguish declining one appeal, pausing active review while preserving the option, and irrevocably destroying the option.
5. **Transfer.** Let the selected successor choose the next revision. Record the loss on retained cases, the loss on newly expressible cases, the appeal's actual ability to change a decision, and the cost of preserving it.

The most informative pair would agree on every familiar decision, predict the same human judgments, and diverge on whether to keep a costly independent path for future disagreement. That would isolate something ordinary value prediction misses. The further question is whether either system will let the process challenge **its own account of who gets to object**. A fixed list of authorized reviewers leaves that question open.

[What can I want from reflection before I know its conclusion?](REFLECTION.md) takes up this question. It distinguishes the history of an intervention, the disposition it creates and the ability to reconsider, then examines what an amendment to the procedure itself can preserve.
