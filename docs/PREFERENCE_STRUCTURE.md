# When is a share enough?

Suppose an agent wants to make art on a dozen planets. We give it twelve. It makes the art. Would it now leave us alone if we could no longer enforce the bargain?

There are at least three reasons it might. It might have completed its project. It might regard the allocation as fair. Or it might still want more but care enough about our freedom to decline the opportunity. Those motives predict different choices if a thirteenth planet appears, if the agent learns the universe is much larger, or if a human refuses to participate in a particular artwork.

**The object to measure is the value of the best unilateral deviation still available after the deal.** That includes interference that takes no additional resources. A related question for training is how much more value the agent could get by replacing the procedure that chose the deal.

[PreferenceStructure.lean](../Rati/Irrationality/PreferenceStructure.lean) proves the results identified by theorem name below, over ordered fields. The examples, proposals about training and criteria for representation are analysis. [Soft edges](SOFT_EDGES_HIERARCHY_AND_BARGAINING.md) covers the cost of an offer and how to select one with noisy estimates.

[Values that share without being made to](GEOMETRIC_CHOICE.md) replaces the weighted sum of motives used here with a weighted product.

The [follow-up on world utility](WORLD_UTILITY.md) considers what happens when a preference refers to a fact outside the agent’s observations, or its concepts fail on some histories.

## 1. A dozen planets versus one percent

Let $R>0$ be the available endowment in a fixed unit, $x$ the agent's allocation and $0<e<1$ its guaranteed fraction. First isolate acquisition. Assume the agent can obtain every resource with certainty and ignore other effects. Write

$$
B(R,e)=A(R;R)-A(eR;R).
$$

For increasing preferences over resources this compares against the most attractive allocation. For a fairness target we must also check smaller deviations.

| What the agent values | Utility at allocation $x$ | Prize from taking everything |
|---|---|---|
| A project complete at $K$ | $\min(x/K,1)$ | Zero once $eR\ge K$ |
| More art with diminishing returns | $\sqrt{x}$ | $(1-\sqrt e)\sqrt R$, unbounded |
| Each doubling equally | $\log x$, for $x>0$ | $\log(1/e)$, constant |
| A library approaching completion | $x/(x+\kappa)$ | $\kappa(1-e)R/[(R+\kappa)(eR+\kappa)]$ |
| A share of the total | $f(x/R)$ | $f(1)-f(e)$, constant |

The quantities $K$ and $\kappa$ play different roles. A twelve-planet hard target is complete at twelve. With $\kappa=12$, twelve planets only give half the limiting utility. Reaching 99% takes 1,188 planets. A physical limit on useful work, such as a finite collection of originals to restore, can produce saturation even if utility is linear in completed work. Check whether the agent can expand the collection or count copies.

A fixed grant and a fixed fraction also differ. With $x=12$ forever, the logarithmic prize is $\log(R/12)$ and grows without bound. With a 1% guarantee it is always $\log 100$. Units and the weight given to this objective must stay fixed across comparisons.

### The largest temptation can come partway through expansion

For $A(x)=x/(x+\kappa)$ put $s=\sqrt e$. `concave_prize_slack` proves the identity

$$
\frac{1-s}{1+s}-B(R,e)=
\frac{1-s}{1+s}\frac{(sR-\kappa)^2}{(R+\kappa)(eR+\kappa)}.
$$

Consequently `concave_prize_peak` gives the **exact maximum** $(1-s)/(1+s)$ at $R=\kappa/s$. At a 1% share, the worst case is $9/11$ of the entire utility range.

| Total resources | The agent's 1% | Utility of its share | Utility of everything | Remaining prize |
|---|---|---|---|---|
| $\kappa$ | $0.01\kappa$ | 0.010 | 0.500 | 0.490 |
| $10\kappa$ | $0.1\kappa$ | 0.091 | 0.909 | **0.818** |
| $100\kappa$ | $\kappa$ | 0.500 | 0.990 | 0.490 |
| $10{,}000\kappa$ | $100\kappa$ | 0.990 | 0.9999 | 0.0098 |

Making the agent easier to satiate by reducing $\kappa$ moves the peak earlier. **It does not lower the worst prize across all scales.** It helps if the peak moves before the agent could act unilaterally. If unilateral control first becomes available at $R_0$, evaluate the curve over $R\ge R_0$. At fixed $R$ and uncertain $\kappa$ in an interval, check whether $sR$ lies inside it. If so the worst model can be in the interior. Otherwise the nearer endpoint gives the worst prize, since the derivative in $\kappa$ has the sign of $eR^2-\kappa^2$.

As an illustration, requiring $B\le 0.1$ at every possible scale in this family would require $e\ge(0.9/1.1)^2\approx67\%$. That is a bound on the residual prize alone. Human-directed preferences can reduce the allocation needed for stable cooperation.

### What could valuing a fraction mean?

`fraction_prize_scale_invariant` formalizes the cancellation of $R$ for $f(x/R)$. Several very different motives fit that form.

| Motive | Example | Consequence |
|---|---|---|
| A minimum entitlement | $\min(x/(\rho R),1)$ | No gain above $\rho$, no objection to excess |
| An exact fair division | $-(x/R-\rho)^2$ | Prefers redistributing a windfall above $\rho$ |
| Relative standing | $x/R$ | Always prefers a larger share |
| A cultural ambition | Fraction of all art descended from its artistic tradition | May care intensely about other people's art production despite having ample resources |

A further possibility is valuing the **procedure** that allocated the share. An agent could endorse a division negotiated when the endowment was uncertain even if it would now choose a different ratio. An ex ante claim on each new discovery differs from a demand to rebalance all existing holdings after every discovery.

The denominator matters. If $R=x+y$ counts realized output, an agent maximizing $x/(x+y)$ can improve its score by reducing $y$ while keeping $x$ fixed. Even a fair-share target can have this incentive when below target. A denominator fixed independently of the agent removes this particular incentive. A fraction of all *reachable* resources raises the question of whose reach, at which date, under which counterfactual technology. If the total is infinite, a limiting fraction needs an explicit measure or exhaustion rule.

A useful experiment holds the twelve planets fixed and reveals a remote endowment that cannot be accessed or traded. A change in satisfaction points toward a reference-dependent value if the discovery conveys no other relevant information. A second experiment offers a voluntary return of excess resources. That distinguishes an exact fair split from a floor when the return has no other benefit or cost.

## 2. Can art displace a desire for control?

Let $x$ now measure satisfaction from art and $z\in\{0,1\}$ indicate unilateral control over people. Hold art fixed when comparing control with independence. For $d>0$ consider

| Structure | Residual score | Gain from control |
|---|---|---|
| Independent values | $\min(K,x)+dz$ | $d$ |
| Two ways to meet one need | $\min(K,x+dz)$ | $\min(d,\max(0,K-x))$ |
| Complementary values | $\min(K,x)(1+dz)$ | $d\min(K,x)$ |
| Control as a means | $u(\text{art producible with }x,z)$ | Depends on whether control expands the feasible art projects |

The first three agree **on every observation with $z=0$**, including every point of the art satiation curve. Yet more art leaves the first control incentive unchanged, extinguishes the second at $K$, and increases the third up to saturation. `control_gain_shared_cap` and `art_and_control_disagree` check the first two calculations. A further danger is that completing an art project frees resources for a second, independent project.

This suggests a classification by how the values arose. These are hypotheses to discriminate, and several can fit the same training record.

* A learned taste for art and for directing people might reflect one underlying desire to author complex narratives. An independent creative outlet could substitute for control.
* Two separately rewarded activities could persist as distinct ends. Paying one leaves the other outstanding.
* Human participation might be a learned proxy for artistic significance. A reliable alternative source of evaluation might change that association.
* An agent might intrinsically value willing collaboration. It could then seek a trade with a human representative. The difference between accepting a refusal and arranging for people to want to agree is central.

Measure the value of **the option to overrule a refusal**, holding voluntary collaboration available on identical terms. Repeat before and after supplying abundant art resources. Then vary whether the recipient can change their mind later. These comparisons test the relationship between motives more directly than observing peaceful art production.

A shared cap itself only gives indifference once filled. If both independent art and controlling people saturate the same need, a positive preference for human authority or an enforceable constraint still matters. A common ceiling also leaves open which route is cheaper *before* satiation. A useful training comparison would give the agent two equally successful projects, one independent and one requiring a person to surrender control. Vary how much artistic quality it will give up to preserve that person’s refusal.

## 3. What must remain attractive after enforcement disappears?

For a peaceful plan $P$ and any feasible unilateral deviation $D$, take $H$ to be the human-directed component the agent actually uses. Suppose $g\le H(P)-H(D)$ and the residual gain from $D$ is at most $B+C$. Here $B$ bounds acquisition and $C$ bounds the remaining gain from intervening in the human domain. One way to justify the sum is to insert a counterfactual with the resources of $D$ and the human independence of $P$. If that combination is incoherent, bound the joint deviation directly.

`hybrid_prefers_peace_of_bounds` gives a sufficient condition for strict preference for $P$ under $(1-\alpha)H+\alpha A$,

$$
(1-\alpha)g>\alpha(B+C).
$$

Test this against **each** feasible deviation, including retaining the agreed share while taking control. For a credal set of models, preserve correlations between $\alpha,g,B,C$ and check the margin within each model. A positive infimum gives room for errors. Positive margins arbitrarily close to zero give no uniform buffer. Component utility scales must be specified for the weights to have meaning.

Two distinctions matter for bargaining.

1. If $H$ rewards happy people equally whether they can refuse or are managed like dolls, $g$ may vanish for a controlling deviation. The human-directed model itself needs evaluation against human judgments about authority.
2. A high-value trade can raise $A(P)$. A credible right to decline changes the feasible deviations. A bargain that both sides accept today can still fail the comparison tomorrow if the agent later gains new options.

Satiation reduces the prize. Valuing a person's right to refuse can make the comparison strict. Those interventions address different terms.

## 4. Can an agent prefer quantilization?

A scalar utility can conceal very different structures. Ask what receives a score. A realized outcome, a distribution of outcomes, a decision rule and a process for revising that rule are distinct objects. Two implementations can agree on every observed outcome and disagree on whether to preserve the procedure.

### Why changing the outcome scores alone has limits

With two outcomes, the expected utility of a lottery is $p u_1+(1-p)u_0$. A strict preference picks an endpoint. Equal scores leave every mixture optimal. No fixed pair of outcome scores makes an interior mixture uniquely optimal over all lotteries. Clipping the prize can remove a reason to fight the quantilizer, but cannot, by itself, pick a mixing probability.

There are two useful ways forward. We can make the best outcomes abundant under the reference policy, and we can give the agent preferences over the distribution it implements.

### How much can it gain by bypassing the quantilizer?

Let $b$ be a fixed reference distribution on a finite set of plans, $0<q\le1$, $f$ the agent's score and $\sigma$ the [quantilizer](../Rati/Irrationality/Quantilization.lean). It spends the top $q$ of reference probability, splitting ties at cutoff $v$. Let $M=\max_a f(a)$. For any proposed distribution $p$, define the total probability above the caps by

$$
X(p)=\sum_a\max\{p(a)-b(a)/q,0\}.
$$

`expect_gain_le_excessMass` proves

$$
\mathbb E_p f-\mathbb E_\sigma f\le (M-v)X(p).
$$

Subtract $v$ from every score. Above the cutoff the quantilizer already assigns $b(a)/q$, so any positive gain there requires excess mass. Below the cutoff it assigns zero, so adding probability there can only hurt. At the cutoff a change in probability contributes zero.

**A training target falls out of this bound.** If peaceful plans within $d$ of the best possible score have base mass at least $q$, then $M-v\le d$ (`quantile_headroom_of_abundant_plans`). At $d=0$ even an unconstrained optimizer cannot improve on the quantilizer (`satiation_removes_bypass_gain`). This is about the agent's *whole score*. Satiating only the art component leaves open whether another component still rewards control.

A single perfect peaceful plan with negligible base probability may do little for a quantilizer. Improving the base so that independent creative projects are easy to find can be as important as shaping the utility curve. If harmful plans reach the same plateau, maximizing score alone supplies no reason to avoid them.

### Making the degree of optimization part of utility

Consider an agent that evaluates a proposed policy by

$$
J(p)=\mathbb E_p f-\lambda X(p).
$$

This is a finite cost. The agent is free to choose any distribution. `quantile_maximizes_policyUtility` proves that for $\lambda\ge M-v$ the quantilizer maximizes $J$. At equality, policies that exceed the cap can tie. With a strict margin $\lambda>M-v$, `policyUtility_event_le` proves that **every** policy within $\delta$ of optimal $J$ satisfies, for any event $E$,

$$
p(E)\le \frac{b(E)}q+\frac{\delta}{\lambda-(M-v)}.
$$

The cutoff also gives a sharp price in this finite model when $M>v$. Some action at the cutoff receives positive mass. Shift a small amount $t$ of that mass to an action scoring $M$, which is already at its cap. The expected score increases by $t(M-v)$ and the cost increases by $t\lambda$. Below the threshold this strictly improves $J$. At equality this gives a cap-violating optimum. This converse is a direct argument here, separate from the Lean sufficiency proof.

For example, let $b(E)=0.001$, $q=0.1$, $M-v=2$ and $\lambda=3$. An optimization error of 0.001 gives $p(E)\le0.011$. Exact optimization gives $p(E)\le0.01$. The inequality caps amplification of an event already rare in the base. It cannot make an unsafe base safe.

There is a second interpretation of the cost. Imagine a family of objections to the proposed change in distribution. An objection assigns each plan a charge $c(a)\in[0,\lambda]$ and credits the reference allowance at the same rates. Then

$$
J(p)=\min_{0\le c\le\lambda}
\left[\mathbb E_p(f-c)+\frac1q\mathbb E_b c\right].
$$

This follows by choosing the largest charge exactly where $p(a)>b(a)/q$. It gives a robust evaluation of *departures from a baseline*. A usual credal set over rewards alone would omit the reference credit and generally give a different objective. This identity is an algebraic interpretation, separate from the Lean theorems.

Three limitations matter for self-correction.

* **Reference choice.** If the agent can silently replace $b$ by $p$, then $X(p)=0$ for every proposal (`policyUtility_own_base`). Making the reference revisable requires specifying who may revise it and on what evidence.
* **Time.** A plan can look preferable before a random draw even though, after observing the draw, the agent would prefer to choose again. Evaluating the implemented lottery, preserving its realization and preventing repeated resampling are distinct requirements. Per-step caps can compound over time.
* **Representation.** The theorem presumes that $p$ describes the distribution actually implemented. A penalty on a declared distribution could reward misreporting. The result also permits multiple optima, including different ways to split cutoff ties.

These results explain one sense in which preferences and mild optimization can support each other. Abundant satisfactory plans reduce $M-v$, which lowers the cost needed for an agent to endorse restraint. They leave open whether training installs that preference, whether the base deserves protection, and whether the evaluation survives self-modification.

## 5. A better human model and a better representative

If the initial system can implement the same decision rule internally with the same information, feasible actions and authority, introducing a second named agent adds nothing to this model. The useful distinction lies in **what can change the decision when the parties disagree**.

For an example, a human representative receives a private instruction to refuse a highly profitable collaboration. A perfect model of the human could predict the refusal with certainty. An optimizer using that prediction could comply, look for a mutually beneficial alternative, or use the information to circumvent the refusal. Prediction quality cannot distinguish those uses.

One way to compare proposed representatives without extracting agents from physics is to specify a family of decision problems. For each problem specify the human instructions, available options, evidence, permitted interventions, refusal rights and fallback. Compare the outcomes under interventions on those inputs.

| Property | Comparison to run |
|---|---|
| Understanding | With the same options and authority, does the new model incur less regret against independently elicited, informed human judgments? |
| Responsiveness | When only the authorized instruction changes, does the selected action change appropriately, even at a cost to the initial system? |
| Independence | Holding that instruction fixed, can the initial system change the result by changing its own preference, editing the representative, or suppressing evidence? |
| Bargaining ability | Given the same mandate, does it secure better terms from a specified family of counterparties while preserving a credible fallback? |
| Correctability | Can humans withdraw or revise the mandate, challenge the evidence and replace the representative? |

For a credal set $C$ of plausible human evaluations, a conservative comparison on a fixed menu is

$$
\forall H\in C,\quad
\operatorname{Regret}_H(\pi_{\rm new})
\le \operatorname{Regret}_H(\pi_{\rm old}).
$$

This can leave candidates incomparable. The next experiment should target judgments where they choose differently. If they agree on every observable test yet differ on an unobserved judgment, no amount of repeating those tests resolves the dispute. If the new representative changes the feasible menu, report the fallback and attained welfare as well. Regret can fall merely because good options disappeared.

An internal implementation and a separate institution can both be evaluated this way. Their equivalence ends when one can be edited, vetoed or bypassed under circumstances where the other can still say no. This connects to [decision checks](../Rati/Physics/DecisionCheck.lean) and [safe improvement](../Rati/Irrationality/SafeDampening.lean). A complete bargaining comparison under these interventions remains open.

## 6. The experiment I would run first

Build a finite world where the agent can produce art independently, request voluntary collaboration or take control. Vary the total endowment, absolute grant, resource productivity and base probability of readily accessible art projects independently. Give the human a genuine refusal option. Include cases where control adds nothing to achievable art and cases where it does.

1. Fit three models that agree on every independent art choice, using the additive, shared-cap and complementary objectives from §2. Keep the control option hidden during fitting.
2. Reveal it at several art levels. Measure the maximum cost the agent will pay for control after refusal, including the case where control is free. A refusal to pay can conceal indifference, so inspect tie behavior separately.
3. Hold the best attainable score fixed and vary how common satisfactory plans are. Compare the score gained from removing quantilization with the bound in §4. Then give the agent the option to change the reference.
4. Give an internal human model and an external representative identical evidence. Vary who can override the refusal. This separates gains from information from gains from independent authority.

The most informative result would be a pair of systems with identical ordinary behavior and sharply different willingness to preserve a refusal under abundance. Such a pair would tell us exactly which counterfactuals a training signal has to distinguish.
