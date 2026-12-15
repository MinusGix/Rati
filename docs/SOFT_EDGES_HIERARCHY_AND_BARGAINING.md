# How much misalignment can a small concession absorb?

A useful soft edge would keep small mistakes cheap and give a mechanism for repairing some of them. [SoftEdges.lean](../Rati/Irrationality/SoftEdges.lean) separates three questions. How much can a near miss cost? Which offers change the decision? Can we find one without exact knowledge of the payoffs?

[When is a share enough?](PREFERENCE_STRUCTURE.md) varies the size of the endowment, compares independent and shared sources of satisfaction, and studies when the agent itself prefers a quantilized policy.

## 1. Bounding harm and repairing a shortfall

An agent compares options by $(1-\alpha)H+\alpha A$, where $H$ is human utility and $A$ is residual utility. For $0\le\alpha<1$, suppose the chosen option weakly beats an available reference by this criterion and improves residual utility by at most $B$. Then `hybrid_choice_human_loss_le` gives

$$
H_{\rm ref}-H_{\rm chosen}\le \frac{\alpha}{1-\alpha}B.
$$

For a 2% residual weight and a residual gain capped at one unit, the loss is at most $1/49$ human utility units. This depends on the utility scales and on using the same human evaluation for choice and welfare. Small weight alone offers no protection against an arbitrarily valuable residual prize.

### Paying for the offer

Let $e$ be a share of a unit resource. Compliance gives $(H(1-e),A(e))$. Takeover succeeds with probability $p$ and gives $(H_T,A(1))$. Failure gives $(H_S,0)$. Define $M(e)$ as compliance value minus expected takeover value. Holding the takeover and shutdown terms fixed, `allocatedMargin_sub` gives

$$
M(e)-M(0)=\alpha[A(e)-A(0)]-(1-\alpha)[H(1)-H(1-e)].
$$

If $M(0)=-d$, the offer repairs the shortfall precisely when the right side exceeds $d$ (`allocation_repairs_shortfall_iff`). Equality leaves a tie. A positive change can still leave the agent preferring takeover.

For $H(x)=x$, $A(x)=x/(x+\kappa)$ and $e,\kappa>0$, the margin improves exactly when

$$
\alpha>\frac{e+\kappa}{1+e+\kappa}.
$$

With $e=\kappa=0.01$, the change is $0.51\alpha-0.01$. The threshold is $1/51$. `share_reverses_decision` checks both directions with $p=1$.

| Residual weight | Human takeover payoff | No offer | 1% offer |
|---|---|---|---|
| 1% | 0.988 | Compliance | Takeover |
| 2% | 0.9799 | Takeover | Compliance |

The takeover payoff differs across rows and stays fixed within each comparison. The second offer adds just $1/5000$ to the margin. The separate residual-only calculation (`concave_residual_deterrence`) omits the human cost and answers a different question.

### A correction rule with measurement error

`firstCertifiedShare` tries a finite list of offers in order, accepting the first estimated margin above an error bound $\eta$. Include zero first to keep the original deal if it clears the test. Restrict the list to affordable offers.

If $|\widehat M(e)-M(e)|\le\eta$ for each listed offer, `firstCertifiedShare_spec` proves that every returned offer gives strict compliance. On abstention, every listed margin is at most $2\eta$. Thus a listed margin above $2\eta$ guarantees success, even if all estimates err in the same direction. In the second row, `noisy_offer_repairs_shortfall` proves that errors up to $10^{-5}$ still select 1% from the list $[0,0.01]$.

This is **pre-deployment correction**. It needs a credible error bound and the ability to test offers before any irreversible action. Abstention can miss a small positive margin. Strategic misreporting, learning the bound and recovery after deployment remain open.

## 2. What could break over time?

* **Timing.** In the residual-only finite schedule, the peak escape probability determines deterrence at every date. The schedule $(0,0,0,0,0.9)$ defeats a test based on the average $0.18$ at a threshold of $0.5$. This compares dates with given payoffs. It leaves continuation values open.
* **Drift.** In the specified recurrence, repeated shifts below a per-step alarm threshold can accumulate without bound. Positive anchoring $w_0$ caps the shift at $\delta/w_0$. [RestoringDrift.lean](../Rati/Irrationality/RestoringDrift.lean) also computes equilibrium drift under a separate grounding fraction $g$ as $(1-g)\eta b/[g+(1-g)\eta w_0]$. Its dead-zone rule has the all-time bound $\max(\delta_{\rm nat}+\eta b,b/w_{\rm hi})$ under the stated sign and step-size restrictions.
* **Error accounting.** `regret_le_of_error_bounds` adds assumed leakage, model and drift errors to the allocation cost. `anchored_regret_le_of_error_bounds` uses a Lipschitz premise to convert the shift bound into welfare units. Estimating those errors remains a separate problem.
* **Disclosure.** In `honest_disclosure_swap_to_worse_trap` replacing a candid agent with an opaque competitor lowers human utility from 0.98 to 0.75. A different deployment rule rewards disclosure in the specified game. This relies on the assigned competitor payoff and decision rule.

The earlier combined ROSE and provenance statement was removed. Its components describe separate games. A joint result would need one game specifying which offers, reports and commitments are available and what happens after rejection.

## 3. What information does reflection use?

[ReflectiveHierarchy.lean](../Rati/Irrationality/ReflectiveHierarchy.lean) assumes successive valuation changes contract geometrically after some depth. Over the reals this gives convergence. A strict limiting optimum with a positive gap gives eventual choice stability. Idempotence suffices in one step. A finite rule library alone can cycle forever (`one_rule_cycles` uses Boolean negation). The two-step decoy example stores the clean valuation.

In the noisy endorsement model, the true type always answers 1. The false type answers 1 with probability $r$ and otherwise answers 0. A randomized rule seeing only the answer must preserve 1 to stay correct on the true type. It cannot reduce $r$ simultaneously for both types (`cleaner_channel_requires_information`). The earlier transformation had access to the hidden type and was removed.

`repeat_endorsement` keeps 0 and asks again on 1. A fresh answer with error $s$ conditionally independent given the type reduces the false type's error to $rs$. Its welfare becomes $10-6rs$ and the true type retains 10. Replaying the first answer gives no gain. Whether differently framed questions supply fresh evidence is empirical.

## 4. Which bargaining anchor is fixed?

[NormativeBargaining.lean](../Rati/Bridge/NormativeBargaining.lean) distinguishes the full feasible maxima used by `IsROSEMetaPoint` from the maxima among individually rational options in `IsUtopiaPoint`. They coincide when both dictators remain individually rational. `roseMeta_disagreement_invariant_utopia` uses this condition at both baselines.

On $x,y\ge0$, $x+y\le10$, `simplex_nash_vs_fixed_anchor` and `shifted_simplex_utopia` give the following comparison.

| Disagreement | Nash | ROSE at fixed $(10,10)$ | Individually rational maxima | ROSE at those maxima |
|---|---|---|---|---|
| $(0,0)$ | $(5,5)$ | $(5,5)$ | $(10,10)$ | $(5,5)$ |
| $(-4,0)$ | $(3,7)$ | $(5,5)$ | $(10,10)$ | $(5,5)$ |
| $(4,0)$ | $(7,3)$ | $(5,5)$ | $(10,6)$ | $(7,3)$ |

At the last baseline, $x\ge4$ forces $y\le6$. The recomputed anchor excludes $(5,5)$ as a ROSE point. The fixed rule ignores disagreement by definition. Its guarantee against a fair lottery over dictators is weak Pareto dominance, with equality on this simplex.

Two other examples show range normalization responding to a dominated option and ROSE responding to a new extreme corner. These are sensitivities of particular rules. A universal impossibility theorem would require axioms on the class of rules.

## 5. Advice, authority and monitoring

[AsymmetricAgency.lean](../Rati/Irrationality/AsymmetricAgency.lean) evaluates advice against no advice. A rational Bayesian can ignore any channel, so that baseline comparison alone cannot screen channels. `IsQHSafeAdvice` combines posterior faithfulness with prior-expected welfare under the recipient's quasi-hyperbolic choices. At $\beta=1$ only faithfulness constrains the channel.

At $\beta=\delta=1/2$, fully faithful disclosure lowers welfare from 20 to 16 in `faithful_advice_can_harm`. In the separate shield example disclosure raises welfare from 6 to 16 and a partial signal achieves 20. Passing the test says nothing by itself about consent, individual outcomes or future preference change.

Restricting the action set removes forbidden actions from subsequent sampling. It increases the mass of a retained good set of positive mass if conditioning discards positive mass. The four-action example satisfies the [bootstrap inequalities](FRONTIERS_OF_ALIGNMENT_STRUCTURE.md) after restriction. Separate examples show a framing-induced majority cycle and a two-principal comparison of exploitation with debiasing plus ROSE.

A monitor also needs the recipient's context. In `covert_key_evades_blackbox_monitor` a uniform hidden bit makes the auditor's observed message independent of the private bit, while the recipient with the key can recover it. This exhibits a specific information gap. It gives no general test for manipulation from text.

The [research index](IRRATIONALITY_MASTER_INDEX.md) lists open experiments for coupling these models.
