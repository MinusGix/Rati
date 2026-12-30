# Learning the value of a reusable lemma

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Decision theory and market tests](LOGICAL_ACTIVATION.md) · [Earlier generator](LOGICAL_BOUND_CONCEPTS.md) · [Stopping](LOGICAL_RESIDUALS.md)

Can an earlier proof file tell a prover when to spend work on a rule for a new one?

On the [screened files](#what-happened-on-the-57-screened-files), the answer looked promising when the prover could choose which requests should use a lemma. Two individual files explained the entire gain. On the [first offers](#did-targeting-individual-requests-transfer), the same triggers lost. On the [reserve](#did-predicting-the-size-of-the-gain-help), a learned value estimate lowered squared error very slightly while losing money on its purchases. **Keep Direct available.** Every result depends on what the prover could have done instead and how much a proof is worth.

* To run the learner, [train and replay one file](#running-it).
* To understand what went wrong, compare [a rule that helps without being cited](#how-can-a-helper-improve-search-and-disappear-from-the-proof), [a confident wrong prediction](#which-earlier-files-move-a-forecast) and [what redundant parentheses changed](#does-stabilizing-the-notation-improve-the-decisions).
* To test a remedy, [pay for a structural match](LOGICAL_INSPECTION.md) or [retrieve a definition](LOGICAL_ALTERNATIVES.md). Each has a separate deployment panel.
* To test whether a different mix of workloads could explain a failure, [solve for a single rule across several panels](LOGICAL_ROBUSTNESS.md).
* For a proof generator, [start with the guided and blinded controls](#do-generated-rules-earn-their-cost). For partial feedback, [price a second observation](#was-observing-both-routes-worth-the-training-cost).

## Protocol before measuring the new workloads

One example is a **block**, regardless of the number of targets, rotations and repeated measurements. Start every target at the same source boundary with only paid helpers added. Select by statement syntax and availability at that boundary. Check exact source types even on misses. Keep related structures, duals and renamings together. Previously studied offers can contribute training examples.

Count the work of establishing the rule, inspecting features, choosing the action and proving or failing to prove every target. Use 1,000 configured heartbeats per proof from the [earlier price grid](LOGICAL_RESIDUALS.md#test-plan). Also evaluate the same decisions at 0, 100, 209, 500, 655 and 5,000. Track which original statements are solved and which named helpers occur in their proofs. Losing one baseline proof rules out a claim of lossless pruning.

### The broad offer

The buyer gets a statement and can pay to check a supplied proof. This isolates selection. The cost of discovering that proof is unknown.

* **Direct** tries `rfl`, `simp` and `grind`, restoring the goal on failure.
* **Pass** adds a `simp_all` attempt before `grind`.
* **Buy** pays once before the first proof and supplies the helper to precisely that extra attempt.
* **Rescue** runs Pass on every goal. Pay on the first miss and retry failed goals with `simp_all` and the helper in a fresh command. Charge both commands.

Use distinct groups for training, model selection and testing. Fit shallow trees of signed gains. In each leaf choose the action of largest training mean. Compare a constant decision, counts of symbols in the offer, and additional counts in the first visible request. The primary choice is among all four plans. Separately compare Buy with Pass, and Rescue with Pass at the first miss. The last decision may inspect the missed statement and its position. No decision may inspect later requests, file identity, original declaration names, helper proof, actual setup work or the result of an untried action. Lock policies before evaluation, run them in Lean, repeat the measurements and check sensitivity to deleting whole evaluation groups.

### Natural demand for generated bounds

Keep [the bound generator](../examples/MinedBoundsCore.lean) fixed. Compare passing, buying all, buying the notation rules, buying for the first request, buying on the first mention of each new operation and buying after its first mention. Retain failed establishment attempts and charge for them. Use later statements in source order. Distinguish earlier exposures from new evidence.

### Decision criterion

Require a gain over the strongest fixed plan after paying for selection. Isolate the contribution of purchase from that of a cheaper unassisted search. Measure how much better information could be worth before enlarging the model.

## Frozen design

The [screen](../examples/acquisition_selection.py) prefers a token from the helper’s left side in at least three later requests, a `simp` annotation and longer runs. On 40 of the 57 test blocks such a token occurs in eight requests. On 53 the offer earned the annotation bonus. This selects for likely reuse using later **headers**. No action may inspect them in advance. Of the 210 selected offers, prefix and type checks exclude 54 before any target proof tactic runs. The fresh panel has 156 eligible offers. Add the 21 old offers to training and keep all their topic groups there. Sort the other group names by the SHA-256 bytes of `acquisition-v1/` followed by the name, assigning successive groups to test, test, validation, train, train, train and repeating. This gives 103 training blocks, 17 for selection and 57 for deployment. No anonymous statement repeats verbatim across partitions after whitespace removal. The actions use a 200,000 configured heartbeat cap per command. Use one cyclic order rotation per arm. On a block take the median of the **whole** bill across rotations, rounded to a raw heartbeat. Use independent repeated measurements and refit separately. Both the tree and the action list must agree in order to call a replication exact.

Fit by maximizing total net utility relative to Pass, over observed cut points. Allow a constant and trees of depths one and two with at least five or ten distinct training groups in each terminal region. Each offer gets one vote. Prefer higher utility on validation groups, then a narrower observation and fewer nodes. Use the measured fixed action bills for fitting and model selection. Pay for the deployed controller on test. Report the counterfactual value on the same fixed bills separately.

For generated bounds, add two alternatives to the six plans above. **Retrieve** searches for a matching earlier theorem among local declarations and six generic library lemmas. **Complete** also tries to prove the proposals retrieval missed. First, Each and After act on operation mentions, even if the goal closes by reflexivity. The notation plan skips the two class projections named `SemilatticeInf.inf` and `Lattice.inf`. All eight use operation-filtered hints. Measure an additional Direct control that can skip even the candidate scan. To isolate acquisition after proposing a concept, give the learner the eight plans with the common scan. Fit one depth-one tree per held-out topic using the other topics, each child requiring two distinct training topics. Only the candidate count and anonymous first request are available to this learner. Fit all folds on the first measurement, then replay every policy in Lean on a new measurement of the same streams. These are paired cross-validation results on a small purposive panel. The broader supplied-proof experiment has the separate test partition.

## Follow-up before testing — paying once across requests

Development traces include cases where a helper is valuable for only some requests. Freeze this follow-up alongside the main study, before opening test outcomes. In each block, receive an anonymous statement, then either run Direct from the original prefix or run Buy. Pay the setup fee at the **first** Buy. Later decisions can still skip the extra simplifier. In all cases count the live inspection, decision and proof bills.

A trigger is a set of signals. Buy on exactly those signals. Use a constant, four bins for overlap between an equation's left side and a request, then refinements by helper relation and relative header length, then early position and request relation. Learn a set for each vocabulary on training groups and select a vocabulary on validation groups. Use the same splits and 1,000 price as above. Estimate the gross marginal gain at a position using the two primary proof commands, with the median raw command cost over the four development rotations. Charge the median setup only once per activated block. This replay omits the cost of choosing. The live run measures it.

At the chosen vocabulary, also fit one table charging the setup for every positive decision and one ignoring setup. Both pay the real one-time fee at deployment. Compare Direct, Buy, these three triggers, and a matched ablation that runs Pass whenever the shared-cost trigger would buy. The matched buyer still pays to decide. Require every active proof to agree with the independent Buy control, every skip with Direct and every ablated activation with Pass. Confirm on a second run.

### Follow-up before testing — value after the current request

Use the same signal vocabulary selected for the shared trigger. Give a new policy the history of those signals in this block, the current signal, and one bit recording whether the helper has been acquired. Fit by exact backward induction on the training histories alone. Buy on a strict positive expected gain including the value of already owning the lemma for later requests. Once acquired, use the lemma only for positive expected gross gain. Compare with three paid controls.

* **Myopic** uses the same history but ignores the future benefit of ownership when buying.
* **Pooled** uses just the current signal, charging the full fee while unowned and zero after purchase.
* **Shadow** follows the same choices as the policy with future credit but uses Pass on activations and never pays for a lemma. Track the simulated ownership bit even after a failed attempt.

On the first unknown history use Pooled from then on. Use the same four-way rotations and source checks. Charge for all inspections, even when the decision is to skip. Report the gain over Myopic and Pooled, added and lost proofs, unseen histories, and net value against the four original block controls. Do not select a different policy from these results.

### A challenge without the recurrence filter

Freeze the same fitted models for an additional panel of previously unused files outside the development import graph. Take the first syntactically suitable helper and at most eight adjacent requests. The file must have at least one such request. Do not rank helpers by recurrences, the length of the stream, future tactic outcomes or a `simp` annotation. Preflight the selected files once. Do not substitute a later offer if the first fails. Charge the same online work, compare the same policies and keep the two samples separate. The availability of at least one request, the source syntax restrictions and preflight still condition this sample. A real-time system that has to find the offers pays other costs.

### How unfamiliar are the offers?

| Role | Blocks | Groups | Requests |
| --- | ---: | ---: | ---: |
| Training | 103 | 44 | 770 |
| Model selection | 17 | 11 | 120 |
| Screened deployment | 57 | 22 | 436 |
| First eligible offer | 71 | 16 | 228 |
| Reserve for numerical forecasts | 33 | 14 | 87 |

The [overlap audit](../examples/purchase_overlap.py) found no common files, exact anonymous headers, likely binder renamings or complete first-request feature vectors between development and the screened test set. Against a **wider** inventory of 2,902 previously studied headers, a renaming check matched the shape of one square-root inequality, in `Data/Nat/Sqrt` and `Analysis/Real/Sqrt`. A syntactic match need not give the same type in different sections.

Development modules can see 38 screened test modules through imports, including two direct edges. The reverse direction reaches development from 56 of 57 test modules. Reachability does not establish that the prover used a declaration or saw any test label. We also report the 19 files outside the forward visible import graph (144 requests) and the seven files in the five groups entirely outside it (55 requests). The labels `isolated` and `whole` in `results.json` refer to that one direction.

The [first-offer panel](../examples/prospective_blocks.py) uses the original inventory of 3,035 compiled Mathlib files. Look outside that inventory for files whose direct imports were available, and remove the full development import closure, including private edges. Freeze 110 files before checking eligibility. Of those, 39 drop out. Among the 71 that pass, 27 have exactly one request, 33 have a `simp` annotation and just 14 meet the earlier minimum horizon and recurrence criteria. No target file or exact or likely renamed header overlaps the earlier inventories. Groups for deletion here are top-level directories. They are coarser than the topic groups used for the main split. All three deployment panels condition on particular source and availability criteria. None is a random sample of theorem proving in general.

### A follow-up on notation

The selected portfolio inspects **the offer alone**. With at most one opening parenthesis it buys just when there is a `↔`. With two or more it buys just when there is a `+`. Otherwise it runs Direct. Binary also splits on the number of opening parentheses. Gate splits first on a length of 37, then on `↔` or `∧`. Gate makes its decision only at the first Pass miss.

This prompted an exploratory follow-up after the original fits had been frozen. The first deployments had started. We chose the transformation from the tree splits, inspected the anonymous offers and tried development fits before examining their deployment outcomes. We keep the main study unchanged.

1. Wrap the proposition in two redundant pairs of parentheses, with one pair as a secondary check. Change only what the decision procedure reads. Check [in Lean](../examples/PurchasePresentation.lean) the original and transformed helper types for every offer on which any block action can change. Reprice the implied actions on the original fixed bills, omitting selection cost.
2. Fit another portfolio with the same train, validation, menu and depth choices. In the **offer** counts replace length $n$ by $n-2k$ for $k$ opening parentheses, then set the count to zero. Keep the other features, including any counts in the request and word matches on the original tokens. These headers have $n\ge 2k$. Both the main and follow-up portfolios selected only Direct and Buy. [Deploy them side by side](../examples/InvariantBenchmark.lean) with a third control that chooses like the follow-up but substitutes Pass for Buy. Pay the decision cost in all three cases. Keep the original commands and the original four fixed controls. Check that both transformed views give the same reduced record as the unmodified offer.

[OfferInvariance](../Rati/Bridge/OfferInvariance.lean) proves a distinction between keeping stable information and training a stable tree. On the space of count vectors, adding a pair increases $n$ by two and $k$ by one. Two records extend to a common one by such additions exactly when their reduced lengths and other features agree. Every invariant function factors through this record. A **finite** tree with separate raw thresholds on $n$ and $k$, however, must ignore both to be invariant everywhere. Add enough pairs and every raw length and opening-count comparison takes its high branch. The tree now depends only on the other features. Even the single test $n-2k\le 37$ has no such representation on the whole count space. This model neither requires every count vector to be a real declaration nor establishes invariance to other rewrites of Lean syntax.

Lean found identical quantified types for all three presentations on the 70 offers with any possible change in action. Two added pairs alone change Portfolio on 11 of 57 screened offers and 18 of 71 first offers. They change Binary on 32 and 25. One pair changes Portfolio on 3 and 5 respectively. For example, `taylor r X = X + C r` receives Direct. Enclosing that equation in two pairs changes the choice to Buy.

The refitted portfolio reads the first request. With at most one distinct word there, it buys for a request containing `≠`. Otherwise it buys for an offer containing `↔`. A word here is a distinct run of two or more ASCII letters or underscores. This sensitivity test changes the representation **and refits the policy**. The new tree need not use any length test. The same validation procedure may choose a different set of observations.

### Learning from an incomplete log

A separate [feedback replay](LOGICAL_ACTIVATION.md#can-the-prover-learn-from-just-one-route) asks whether trying both routes is worth its cost for **training the next buyer**. We fixed this analysis while the original deployments were running, before comparing their results. It uses the original four Binary leaves. In each leaf start with the original training estimate of Buy minus Pass, at weight one. Update with one observation per screened file and predict for the first-offer files. The 57 screened files have 32, 13, 8 and 4 observations in the four leaves. Their import closure also excludes every first-offer file.

Compare no update, paired labels and a random single route per source file. Evaluate the latter both with center zero and with the training mean of the two plans' midpoint in the leaf. Compute expectations over every route assignment. Use one update per leaf, reverting to the original estimate when it receives no evidence. Break ties in favor of Pass. Use the original fixed bills, without a new charge for arithmetic, randomization or deciding. Count the work of the second route in the audit comparison, crediting source proofs only on the initially assigned route.

Repeat after excluding each target's top-level directory from the screened update. Also check within each panel, using other groups on the panel to predict the excluded group. These checks reuse files in different folds. They describe hypothetical feedback on measured bills. All the original live policies stay frozen, and each of their test sets stays out of its training data.

### Can we train directly on the size of the gain?

The signs and errors of the original trees gave different answers. We specified a follow-up **after** seeing the screened block results and one screened trigger result. The first-offer runs had begun. We had seen a recursion failure on one file there. We had not compared aggregate results there. Keep both panels exploratory for this question.

We reserved the remaining 46 of 156 directory winners from the [first-offer queue](../examples/value_blocks.py) before eligibility checks. Take them in the original order, with no replacements. Preflight excluded 13. Nine offers failed the helper type check. The remaining exclusions were one each for the target type, relation, predicate and cursor. The 33 eligible offers have 87 requests in 14 top-level directories. Twelve have just one request. No file, exact or likely renamed header, or full offer-and-request vector repeats from earlier panels. One offer vector matches on the first-offer panel. No earlier module imports a reserve file and no two reserve files import one another. In the opposite direction, 31 of the 33 import development modules. This is a new test of frozen choices on the remaining eligible files, with shared mathematical background.

Use the original 103 training files and 17 validation files. For each block independently predict **Buy minus Direct** and **Buy minus Pass**, including setup. [Fit](../examples/acquisition_value.py) one constant training mean and 15 regularized linear predictors for each target.

* Three designs use 22 offer features, 46 offer and first-request features, or a single indicator for each of the 16 possible overlap signals on the first request. All include a free intercept.
* For each feature, multiply its training sum of squared deviations from its mean, floored at one, by 100, 10, 1, 1/10 or 1/100 to set the penalty on its squared coefficient. Use the same multiplier throughout a fit.
* Select by the smallest validation sum of squared errors for that target. Prefer the constant then the designs in the stated order and stronger penalties on ties. Keep the original training fit. Independently repeat the fitting and selection. Score the original tree means and the best nonconstant model as well.

Both runs selected penalty multiplier 1/10. Against Direct, adding the request reduced validation root mean squared error from the constant's 992 to 918. Against Pass the 16 signals reduced it from 799 to 758. These are selection scores. [Lean checks the unique rational optimum](LOGICAL_ACTIVATION.md#what-does-squared-error-pay-for) of all 32 candidate models in each run. This guarantee is conditional on the input designs, labels and penalties. It says nothing about the quality of the measurements or about transfer.

A new statement can still have an **old model input**. No deployment file on these three panels has a first-request vector matching training on all 46 counts. With only the 16 possible first-request signals used by the Pass model, 56 of 57 screened files, 65 of 71 first offers and 32 of 33 reserve offers have a match in training. Only `RingTheory/Int/Basic` has an unseen first signal on reserve, number 13. These counts concern the *first* request only. The [trigger support check](#four-training-optima) uses all requests.

Freeze the two scoring rules, four fixed plans, original portfolios and triggers before any reserve timing. At the first request [compute a signed integer numerator in Lean](../examples/ValueBenchmark.lean) for each decision. Buy if positive, otherwise run the specified reference plan. Stick to this choice for the whole block. A paired control replaces Buy with Pass on the Direct-based policy's purchases. Charge for evaluating the score, proof work and setup. Rotate the three arms. Reconstruct every numerator in Python and check the observed proof identities and uses against the original fixed plans. Report numerical errors **before** observation cost, and live gain **after** it. Keep the same strongest fixed comparator among all four plans for deployment.

## What happened on the 57 screened files?

**A useful lemma and a profitable plan are different claims.** In measurement 2, buying every lemma added 14 proofs and lost none relative to either unassisted plan. It earned 4,687.292 over Pass but lost 21,155.704 against Direct. Pass had spent an extra 25,842.996 without adding a single proof. These are totals over 436 requests in configured heartbeats at the price of 1,000 per proof.

The two independent fits produced identical policies, purchases, solved identities and tracked proof dependencies. The table gives the number of blocks with a purchase, the number of proved statements and **net gain over Direct**. Direct is the strongest fixed plan at this price. All plans retained its 41 proofs.

| Plan | Blocks paid | Proved | Run 1 | Run 2 |
| --- | ---: | ---: | ---: | ---: |
| Direct | 0 | 41 | 0 | 0 |
| Pass | 0 | 41 | −25,842.793 | −25,842.996 |
| Buy | 57 | 55 | −21,156.014 | −21,155.704 |
| Rescue | 56 | 55 | −68,965.601 | −68,965.044 |
| Portfolio | 16 | 48 | −8,947.989 | −8,947.833 |
| Binary | 21 | 49 | −23,305.617 | −23,306.042 |
| Gate | 7 | 48 | −27,972.713 | −27,973.355 |

Removing any one of the 22 evaluation groups leaves all three learned policies behind Direct in both measurements. With one vote for each group the portfolio loses about 65 per file. On the 19 files outside the development import graph the portfolio proves 9 against Direct's 8, losing 2,733 overall. On the seven files in groups wholly outside that graph each proves 5 and the portfolio loses 440. These subsets overlap the full panel.

The detailed examples below use measurement 2, which completed first.

### What did the learner miss?

The portfolio beat Direct on training by 18,459.799 and on validation by 2,692.798, replayed on the measured fixed plans. It chose Buy in 16 screened files. On those same files it gained about 1,778 over substituting Pass. But that extra search was too expensive compared with Direct. In total the live portfolio lost **8,947.833**. Charging nothing for decisions and reading the outcomes from the fixed plans still leaves a loss of 8,943.968.

Even a learner told the correct **average** return of every plan in each of these four leaves would run Direct in all four. One leaf, at most one opening parenthesis and an equivalence, illustrates the error. In training Buy beat Pass by 734 per file and Direct beat Pass by 225. On 13 new files those margins became 185 and 690. The purchase retained a positive return relative to the extra simplifier, but the cheap search became more valuable.

Binary got the sign of Buy minus Pass right on 35 files, compared with nine for the constant prediction of a positive return. Yet its root mean squared forecast error rose from the constant's 891 to 934, and Binary lost 2,150 against always buying. A single leaf of 32 files accounts for its entire loss against the optimal assignment of actions to leaves. Its training forecast of −94 per file became +90. The signs alone give no indication of the size of the misses.

### When did reuse repay setup?

Compare the actual Buy and Pass commands. Charge setup to the first request and keep the small remaining overhead separate. The first requests added six proofs and earned 136.974 after all 57 setup charges. Later requests added eight more proofs and earned another 4,550.933. Four files started at zero or below and finished positive before overhead.

* In [`Order/Filter/NAry`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/NAry.lean#L132) the lemma evaluates `map₂` when the **left** input is pure. The first question asks about a pure right input and the balance is −50.852. The second has both inputs pure. The new proof uses the rule and takes the balance to +965.675. The file ends ahead of Direct as well.
* [`RingTheory/Ideal/Colon`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Colon.lean#L83) starts profitably. The characterization `N.colon S = ⊤ ↔ S ⊆ N` appears in three new proofs. Buy earns 3,797.462 over Pass and 3,402.826 over Direct. The portfolio found this one. It missed three [Frobenius proofs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Frobenius.lean#L43) worth 2,769.638 over Direct.
* For `BalancedCoreHull` and `LeftRight` the recovery disappears when both searches are charged equally on shared misses. The fourth recovery, on `PMF.bind`, involves a new proof without a surviving reference to the helper.

With the benefit of hindsight, choosing one plan per file from the same four would have earned 10,335.236 over Direct. The opportunity was concentrated in six files. The portfolio chose two of those six.

### How can a helper improve search and disappear from the proof?

On [`PMF.bind`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/ProbabilityMassFunction/Monad.lean#L112) the offer `bind_apply` expresses a computation rule proved by `rfl`. The paid simplifier solves line 118, which asks when an element belongs to the support of a composite probability distribution. Its finished term has no dependency on the helper. We selected this discrepancy for a [nine-route diagnostic](../examples/AcquisitionGuide.lean), rotating all routes and repeating in reverse order.

* Direct, Pass, and Pass with the purchased declaration present but unmentioned all missed it. Explicitly unfolding `PMF.bind` early or late also missed it.
* Buy solved it in every rotation. A separate `simp_all?` explanation names the helper. The kernel then checked the **same term and type** in the original environment without that declaration. The simplifier could use a definitional equality to find a term that stands on its own.
* A local `show … from fun … => rfl` spelling out the rule at the types already in scope recovered the same statement. Two versions with fresh type parameters missed it. The local rule was supplied by hand after inspecting this case.

Over all seven requests, Buy cost 2,705.260 and the successful local version 2,979.885. Each proved just this one statement. Direct cost 1,610.491 and solved none. At 1,000 per proof even Buy lost 94.769 to Direct. A final citation count misses this search benefit. A new proof can still cost too much.

### Can a different proof price rescue the portfolio?

Keep every measured choice fixed. The portfolio earns seven more proofs than Direct at an extra 15,947.833. Buying always earns another seven at an extra 19,207.871 over the portfolio. Intersect the strict inequalities against all four fixed plans. The resulting price interval is approximately **(2,278.26, 2,743.98)** per proof in this measurement. Removing the ideal topic requires a price above 4,087.64. Removing the polynomial topic requires one below 2,447.95. There is no single price in both intervals. These are sensitivity calculations after measuring the policies. The original price was fixed beforehand.

### Which requests should see the lemma?

The [shared-fee rule](LOGICAL_ACTIVATION.md#sharing-setup-creates-complementarity) makes a positive return on the screened files. A deliberately conservative control makes more. Both gains depend on two files.

| Trigger training | Activated requests | Files paid | Proved | Gain over Direct, run 1 | Run 2 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Shared, one setup | 67 | 12 | 47 | +169.039 | +168.979 |
| Repeated, charge on every use | 51 | 9 | 47 | +1,306.394 | +1,306.358 |
| Sunk, ignore setup | 106 | 27 | 50 | −796.671 | −796.582 |
| Shared decisions with Pass | 67 | 0 | 41 | −3,894.690 | −3,893.979 |

These comparisons use the original four fixed plans. All live policies paid the actual setup once if they bought and paid for all 436 decisions, including skips. Relative to the same choices with Pass in the trigger run, Shared earned 4,062.958 in run 2. Relative to the independently measured Direct control the gain remains positive even taking the least favorable pair of rotations separately on every file (+136.060). The corresponding lower bound for Repeated is +1,294.725. This deals only with timing variation on these files.

**What changed between fitting and deployment?** The chosen [16 signals](../examples/activation_policy.py) use three pieces of information. Does the offer contain `↔`? Is the request longer than the offer? How much of the left side's token set appears in the request? Repeated fires on 7 and 15, full overlap with a nonempty set for an offer containing `↔`. Shared also fires on 6, partial overlap for such offers when the request is no longer. On run 2, adding 6 earned 185.255 on training and lost 299.374 on validation before controller costs. The validation choice was between four vocabularies for Shared. Repeated was a control throughout.

On the screened files those extra 16 calls across five files earned no new proofs. Their gross return was −549.859 and three extra files required 586.602 of setup. This explains the direction and almost all of the measured difference of −1,137.379. The optimization [certificate](../examples/ActivationCertificate.lean) concerns the training bills. It cannot warrant using the same set under a change in demand.

All six additional proofs in **both** Shared and Repeated use a purchased lemma. They are lines 83, 100, 112 in `RingTheory/Ideal/Colon` and 109, 124, 129 in [`RingTheory/Nilpotent/Defs`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Nilpotent/Defs.lean#L109). Both policies win on these two files and lose on the other 55. Each survives 20 of 22 single group removals. Removing Ideal puts Shared behind by 3,229 and Repeated by 2,092. Removing Nilpotent puts them behind by 2,705 and 1,568 respectively. On the 19 files outside the development import graph both lose over 1,850 against the simultaneous Direct control. There is evidence here for a useful mechanism on particular files and little support for a portable profit.

### Four training optima

[Enumerating every subset](../examples/activation_support.py) of the 16 signals revealed **exactly four** training optima in each run. They make the same decisions on all 770 training and 120 validation requests. The signals numbered 4 and 12 never appeared. Any extension by those signals agrees on every development file, whatever its weight. The fitted rule took the smallest optimum, which skips both.

One screened file separates all four optima. In `Probability/ConditionalProbability` the text before the first spaced equality is `μ[|s]`. None of its tokens pass the overlap filter. The offer contains `↔`. The first, shorter request produces signal 4, the seven longer ones signal 12. These are the only occurrences of either signal in the 57 files.

| Extra signals enabled | Screened replay gain over Direct, run 1 | Run 2 |
| --- | ---: | ---: |
| None, as deployed | +249.104 | +249.261 |
| 4 | +1,511.491 | +1,511.673 |
| 12 | −2,242.711 | −2,242.683 |
| 4 and 12 | −480.172 | −480.119 |

These are **fixed command** comparisons, before controller cost. The two new signals share 500.152 of setup. The [test for equal returns](LOGICAL_ACTIVATION.md#what-if-the-fit-never-sees-a-signal) fails. A choice among training optima can reverse the conclusion on deployment.

How much of the opportunity lies outside the training vocabulary's observed support? In run 2, choosing the best subset in hindsight among the signals seen in development improves on Shared by 1,136.461. Permitting the absent signals adds another 1,262.412. That brings the 16-signal ceiling to 2,648.134. The decomposition first optimizes on the restricted set and then releases the restriction. It leaves the deployed method unchanged.

### Can the prover wait?

We asked, after seeing the results, what changes if a file ends early. Keep the original price and vary the endpoint from one to all available requests. [Compute](../examples/acquisition_horizon.py) gains against Direct using the same setup and command medians as for fitting the trigger. These diagnostics exclude decision work and loop overhead. They use the six-way trigger measurements on deployment files. This explains small differences from balances in the seven-way block ledger. No new file was sampled.

In three of 57 screened files the sign changes if the buyer must commit to Buy or Direct for the entire file. The table gives run 2's [minimax regret](LOGICAL_ACTIVATION.md#when-does-the-first-action-really-depend-on-later-demand) over possible endpoints. Under **flexible use**, the buyer chooses just the first action and learns the remaining stream before the second request. Each strict reversal below persisted across all 36 pairs of Buy and Direct rotations in both measurements.

| File | Commit to a plan | Flexible use | Flexible, equal cost on shared misses |
| --- | ---: | ---: | ---: |
| [Conditional probability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/ConditionalProbability.lean#L209) | 462.286 | 0 | 0 |
| [Filters](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/NAry.lean#L125) | 55.239 | 0 | 0 |
| [Balanced core](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/BalancedCoreHull.lean#L186) | 90.248 | 68.908 | 0 |

* In conditional probability the first proof uses `cond_eq_zero`. The purchase earns 1,262.412 immediately. Neither route solves the seven later requests, on which Buy spends an extra 1,991.792. Paying once and skipping the remaining activations avoids the reversal.
* In the filter file the first use costs an extra 9.208 even before setup. Delay the purchase to the second request. This is better than paying on the first regardless of whether there is a second request.
* In the balanced core file the first use saves 141.510 against a setup fee of 275.819. The full stream justifies buying and the first request alone does not. The minimax probability of buying is about 0.513. **Every attempt failed** on both routes.

One [training example](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Sigma.lean#L49) remains ambiguous even after equalizing shared misses. Both routes prove `mk_sigma_iff` and the paid command saves 0.663. Setup costs 28.527. The next proof, `mk_mem_sigma`, succeeds only with the purchase. Delaying until then forgoes just the first saving. The minimax regret of 0.648 disappears as well if shared successes are charged equally. Such small differences can depend on details of the command environment.

### Did paying for future use change any decisions?

There are two comparisons here. Holding history fixed, does the future value of owning the lemma justify buying earlier? Holding the ownership bit fixed, should a decision depend on the exact sequence of requests?

The [backward pass](LOGICAL_ACTIVATION.md#what-is-a-lemma-worth-after-this-request) distinguishes 433 training histories. **342 occur in just one file**. Future credit changes one decision while unowned. In validation and on the 57 screened files, Option and Myopic make identical choices. Of 436 test requests, 180 take the fallback for unseen histories, spread over 43 files. Of the other 256 requests, 54 use a history observed just once in training.

| Policy | Extra attempts | Files paid | Proved | Gain over Direct, run 1 | Run 2 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Option | 55 | 13 | 45 | −1,419.503 | −1,419.173 |
| Myopic | 55 | 13 | 45 | −1,420.132 | −1,419.456 |
| Pooled | 56 | 9 | 47 | +1,194.493 | +1,193.874 |
| Shadow, Pass on Option activations | 55 | 0 | 41 | −2,739.381 | −2,739.402 |

The tiny differences between Option and Myopic fall inside the rotation ranges. Supplying the helper instead of using Pass on the 55 activations earns 1,320.229 in run 2. This still leaves Option behind Direct.

The key comparison is with Pooled. Use the present signal and ownership alone. Buy on 7 or 15 before acquisition and use the wider Sunk set after acquisition. Pooled proves two more statements than Option. The difference can be located exactly.

* Eight consecutive requests in `RingTheory/Ideal/Colon` all carry signal 15. Option pays immediately and uses the helper three times. Pooled keeps using it, recovering lines 100 and 112.
* The number of training files sharing this prefix falls from 11 at the first request to 5 at the second, 2 at the third and 1 at the sixth. Only `Algebra/Divisibility/Units` and `Topology/Maps/OpenQuotient` have four consecutive instances at the start. Their fourth requests both lose from using a helper already owned. Every later matching prefix has negative training gain as well.

The history model had enough information to imitate Pooled. On training command bills, Option improved on Pooled by 14,266.471 in run 2. The fitted use of that extra information cost it two proofs on the new files.

## Does the gain transfer to the first eligible offer?

Dropping the requirement for repeated use produces quite different bills. On 228 requests in 71 previously unused files, Direct and Pass each proved 44 statements. Buy and Rescue reached 54 without losing an earlier proof. Only five of the new proofs reference the paid helper. Buy now **loses to Pass**, even though both try the extra simplifier. The comparison uses the same price of 1,000 configured heartbeats per proof.

| Plan | Files paid | Proved | Gain over Direct, run 1 | Run 2 |
| --- | ---: | ---: | ---: | ---: |
| Direct | 0 | 44 | 0 | 0 |
| Pass | 0 | 44 | −15,573.659 | −15,573.257 |
| Buy | 71 | 54 | −22,769.189 | −22,769.509 |
| Rescue | 53 | 54 | −50,519.601 | −50,519.292 |
| Portfolio | 24 | 46 | −4,486.441 | −4,486.908 |
| Binary | 39 | 48 | −20,413.458 | −20,413.186 |
| Gate | 3 | 44 | −17,566.729 | −17,567.055 |

The portfolio captures two additional proofs. Its 24 purchases lose 4,481.899 before the cost of deciding in run 2. Just five of those purchases account for 4,087.802 of the loss, all from the leaf requiring at least two opening parentheses and an addition. As on the screened files, the best policy in hindsight on these same four leaves would choose Direct in all four. The best individual plan per file could instead have earned 8,499.377 over Direct.

None of the three learned policies wins after dropping any one of the 16 directories. At **fixed decisions** the portfolio beats all four fixed plans only between about 3,243.45 and 3,285.33 per proof in run 2. This is disjoint from the [screened price interval](#can-a-different-proof-price-rescue-the-portfolio).

### Where did the change come from?

On run 2 the first Buy attempts added seven proofs over Pass. The gain from those attempts falls short of setup by 670.099. Later attempts added three more proofs, yet **lost another 6,525.202**. Charging both methods equally when neither proved the goal changes the full margin from −7,196.252 to +4,442.417. This is a diagnostic calculation. The unproductive searches still consume real resources.

* A single file, [`Analysis/Normed/Module/MStructure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/MStructure.lean#L97), costs 5,249.678 relative to Pass. The offered equivalence can rewrite a projection into its complement repeatedly. Excluding that file still leaves Buy behind by 1,946.574. The [standalone checks on master](#-also-failing-on-master) explain the failure.
* The **27 one-request files** together return +1,112.517 against Direct. [A characterization of positive operators](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Positive.lean#L181) accounts for +3,990.297 on its own. The other 26 together lose 2,877.780. There is no opportunity for later reuse on any of these files.
* Only [`Order/SuccPred/Fin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SuccPred/Fin.lean#L35) recovers from an initial loss relative to Pass. Both plans prove the first request. Buying the equation defining `Order.succ` leaves a shortfall of 69.049. Lines 42 and 47 then earn 2,211.783 from two additional proofs. Neither finished term references the new declaration. This is consistent with the [earlier search diagnostic](#how-can-a-helper-improve-search-and-disappear-from-the-proof). We did not repeat the term removal experiment on these two statements.

### Did targeting individual requests transfer?

The [two profitable screened triggers](#which-requests-should-see-the-lemma) lost on the first offers. Both found exactly two new proofs that cite the helper, on line 183 of `Analysis/InnerProductSpace/Positive` and line 47 of `RingTheory/KrullDimension/Basic`. Neither lost a Direct proof. Sunk recovered **all ten** extra proofs obtained by buying on every request, across just 35 purchases. None of these policies repaid its costs at the planned price.

| Policy | Activations | Files paid | Proved | Gain over Direct, run 1 | Run 2 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Shared | 26 | 15 | 46 | −3,400.143 | −3,399.308 |
| Repeated | 21 | 11 | 46 | −1,864.850 | −1,864.990 |
| Sunk | 79 | 35 | 54 | −4,791.970 | −4,791.712 |
| Shared with Pass | 26 | 0 | 44 | −1,764.853 | −1,764.747 |

Two separate costs matter. In run 2, running Pass at Shared's selected positions lost 1,764.747 relative to Direct. Giving that same search the lemma lost another 1,634.561. Even the most favorable pairing of rotations on every file leaves Shared 3,392.548 behind Direct.

Dropping the projection file **alone** moves Shared to +1,948.508, Repeated to +3,482.826 and Sunk to +556.104. Dropping **all of Analysis** also takes away the profitable positive-operator proof. None of the three policies beats Direct after removal of any single top-level directory. Choosing a single file to exclude after observing failures answers a different question from the preplanned checks.

Four sets of triggers shared exactly the same training optimum. Here, firing on the two previously unsupported signals as well loses another 1,736.521 in the replay on command medians. Even the best of the four is 8,243.963 behind the best set for this panel with the same 16 signals. The loss cannot be fixed by breaking the training tie differently.

### What did the early purchases earn?

[Scaling the future credit](LOGICAL_ACTIVATION.md#what-if-we-give-only-partial-credit-for-later-use) revealed a single switch. In run 2 the offer in [`Order/SymmDiff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SymmDiff.lean#L113) cost 70.054 to establish. Its first use saved 28.531. The next two uses together contributed a further 54.731. All three attempts failed, with and without the rule. Give the policy more than 41.523 / 54.731 of the forecast future credit and it buys. Give it that fraction or less and it skips. This was the **only** training file beginning with signal 0.

Why should that purchase predict anything about the cardinality of a monoid algebra? The tokenizer discards single letters and misses `∆`. It sees no words on the left of `a ∆ a = ⊥`. It also sees none on the left of `#R[M'] = lift.{v} #R ^ card M'`. Both offers are equations with a shorter first request. That is enough for the learned policy to treat the two openings identically.

The full sweep between 0 and 1 contains exactly two strategies in both fits. The cutoff was 0.75934 in run 1 and 0.75867 in run 2. The fallback after an unseen prefix is identical for both strategies, conditional on ownership.

On the first-offer panel, Option and Myopic finally diverged. They encountered 91 unseen prefixes in 228 requests. The decision at the single disputed history led to extra purchases at the first request in three files. Ownership then changed three more actions.

| Policy | Activations | Files paid | Proved | Gain over Direct, run 1 | Run 2 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Option | 50 | 28 | 48 | −7,077.961 | −7,078.205 |
| Myopic | 44 | 25 | 47 | −7,099.031 | −7,099.023 |
| Pooled | 22 | 11 | 46 | −1,887.521 | −1,887.070 |
| Shadow | 50 | 0 | 44 | −4,865.690 | −4,866.325 |

The only additional proof over Myopic was [`cardinalMk_of_fintype`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Cardinal.lean#L31). The supplied rule gives the cardinality with a universe lift. The first request asks for the corresponding formula in a common universe. The proof cites the helper.

**The payoff came from the first attempts.** In run 2 those three commands together earned 871.003 over Myopic before 711.5025 of extra setup. Subsequent activations lost 154.805 on the cardinality file and gained 15.429 in `Data/NNRat/Floor`. The isometry file had no further requests. Allowing for 0.724 saved on identical actions and 0.0305 of other charges leaves **+20.818**. Run 1 gave **+21.070**. The margins range from −10.847 to +107.066 and from −11.193 to +106.920 respectively under independent choices of rotations on each file. Future credit prompted an early purchase. The later uses themselves reduced its return.

## Does stabilizing the notation improve the decisions?

We tested [meaning-preserving changes to the offered statement](#a-follow-up-on-notation) in two ways. First, reprice the **same** frozen trees after exposing them to extra parentheses, keeping the four fixed plans' proof bills. The table reports run 2 and omits the cost of deciding. Positive returns can come from spending less work even if fewer proofs survive.

| Tree and panel | Decisions changed out of those possible | New proofs | Proofs lost | Gain from adding two pairs |
| --- | ---: | ---: | ---: | ---: |
| Portfolio, screened | 11/57 | 0 | 4 | +6,131.440 |
| Portfolio, first | 18/71 | 0 | 2 | −261.883 |
| Binary, screened | 32/57 | 5 | 4 | +4,660.168 |
| Binary, first | 25/71 | 1 | 1 | −3,540.778 |
| Gate, screened | 1/56 | 0 | 0 | +289.542 |
| Gate, first | 0/53 | 0 | 0 | 0 |

Even a **single** pair turns off the portfolio for a proof on the first-offer panel. Two pairs drop all four extra proofs across `Probability/ConditionalProbability` and `RingTheory/Ideal/Colon`, and both extra proofs on the first-offer panel. The decision changes occur before any different proof search. All of the affected helper types were independently checked.

Second, run the **refitted** stable portfolio in Lean and pay for the decisions. On the screened files it buys seven times instead of 16. This saves work but loses the four proofs above. Relative to the original tree in the paired trial it earns +2,554.559 and +2,555.226 in the two runs. Relative to Direct it loses 6,392.657 and 6,392.834. Even compared to the same choices with Pass substituted for Buy, it loses 382.428 and 381.879. All three proofs it adds over Direct come from the nilpotent file.

On **first offers**, the same refit changed ten of 71 decisions. It declined eight purchases and added two. It proved 45 statements against 46 for the original portfolio. It lost 6,392.696 and 6,394.428 to the original in the paired measurements, and 10,879.807 and 10,880.689 to Direct.

Two choices in Analysis reverse the comparison between the two trees. In run 2 the stable tree bought the [repeating projection rule](#where-did-the-change-come-from), losing 5,347.213, and declined the positive-operator equivalence, losing 3,990.409 and the proof on line 183. On the other 69 files combined it gained 2,943.194. Run 1 gives the same decisions. The stable tree still lost to Direct after every single directory deletion. Invariance removes a sensitivity to notation. It offers no protection from merging statements with different proof costs.

## Was observing both routes worth the training cost?

[Learn from the 57 screened files](#learning-from-an-incomplete-log) and make the next 71 decisions in the same four Binary leaves. We have both potential bills, so we can compute exactly what each observation policy would have earned on average. These comparisons omit controller work. The earlier live decisions stay fixed.

| Update | Root mean squared error | Purchases | Proofs | Gain over Pass | Gain over Direct |
| --- | ---: | ---: | ---: | ---: | ---: |
| No update | 1,038 | 39 | 48 | −4,835.952 | −20,409.209 |
| Both routes | 965 | 60 | 52 | −3,225.959 | −18,799.216 |
| One fair route, zero center | 2,300 | 36.32 | 49.08 | −3,323.261 | −18,896.518 |
| One fair route, training center | 2,182 | 36.90 | 49.20 | −3,503.229 | −19,076.486 |

Run 2, in configured heartbeats. Root mean squared error takes the square root **after** averaging the squared errors across assignments and files. Fractional counts are expectations over route assignments. Observing both routes resolves the sign differently in just one leaf relative to the frozen model. This is worth 1,609.993 on 21 files. It still buys for 20 files in another leaf where the group loses 8,111.151. For those files the single-route noise helps by making the policy decline roughly half the time.

**The second route cost far more than the decision was worth.** With the training center, observing both routes raises the expected target return by 277.270, before 182,224.619 in expected extra source work. Even perfect individual Buy versus Pass choices could improve that reference by at most 14,649.810. In run 1 the corresponding improvement, extra work and ceiling are 277.440, 182,224.878 and 14,649.585. This ceiling concerns the next 71 files. It gives no bound on the lifetime value of a label that might be used many more times.

* Excluding each target's directory from the update puts the paired policy **798.821 behind** the centered policy, despite the paired estimate having less than half the root mean squared error.
* In the within-panel comparisons, using paired labels from the other groups loses 5,308.781 against Pass on screened files and earns 2,770.317 on first offers. In both cases the paired learner loses to Direct. The folds reuse sources, so summing the full audit bill across folds would not describe one deployment.

### Would it help to check just a few files?

We asked this after seeing run 2's feedback comparison. Give the buyer hindsight in selecting **any fixed subset of the 57 source files** for a second route, including knowledge of all target outcomes. Keep the update, the four leaves and the independent random assignments fixed. Charge only for the hidden route. In a paired file, use the observed gain. Elsewhere retain the ordinary unbiased estimate.

The [bound for a fixed audit](LOGICAL_ACTIVATION.md#could-a-smaller-fixed-audit-pay-for-itself) rules out all but five nonempty local subsets across the four leaves in each calculation. For the centered update in run 2, for instance, the 32-file leaf can earn at most 760.676 over one route. Only the choices of `Algebra/Opposites`, `Algebra/Group/Defs` or both cost less. The first costs 205.134 and earns 4.383. The other two options both lose more. In the 13-file leaf two individual files remain, and the last two leaves admit no potentially profitable selection.

Even this buyer chooses **no second routes** in both measurements for both choices of center. Combining exact returns on the surviving sets and bounds on the rest gives an upper bound of −61.47 configured heartbeats for any nonempty choice across the four calculations. The conclusion covers all $2^{57}$ precommitted subsets by addition over leaves. The bounds are formal, with exact Python counts checked against independent small enumerations. It does not cover relabeling an example after seeing what happened on its first route, another update rule, or credit for extra proofs during data collection.

## Did predicting the size of the gain help?

**Start with the reserve.** We [fixed two regressions](#can-we-train-directly-on-the-size-of-the-gain) before timing target proofs on these 33 files. The model predicting Buy minus Direct paid for 12 offers. Just one of them made money. The four profitable offers were worth 4,527.848 in all. The selected 12 were worth **−468.960** on exactly the same proof bills, before paying to make decisions. In the other measurement the corresponding return was −468.943. A constant forecast from training would have declined all offers.

### Why one measure of accuracy improved

These are root mean squared errors per file in configured heartbeats, for run 2. The tree gives a **numerical** forecast of the same gain using its training leaf means. The last column counts group deletions for which the regression has smaller squared error than the training mean. Only reserve was held back for this follow-up.

| Panel | Buy compared to | Training mean | Tree | Selected regression | Deletions favoring regression |
| --- | --- | ---: | ---: | ---: | ---: |
| Reserve | Direct | 8,183.00 | 8,339.86 | **8,177.56** | 13/14 |
| Reserve | Pass | 8,246.56 | 8,356.98 | 8,294.95 | 0/14 |
| Screened | Direct | 1,199.41 | 1,356.49 | 1,858.52 | 0/22 |
| Screened | Pass | 891.42 | 933.77 | 947.11 | 0/22 |
| First | Direct | 1,042.21 | 1,160.27 | 1,465.81 | 0/16 |
| First | Pass | 1,011.33 | 1,038.34 | 1,083.73 | 0/16 |

Dropping Topology removes one reserve offer. The regression now scores **1,343.70** against **755.67** for the constant. The original gain came from predicting −655.913 instead of −200.391 on [that one file](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/CountablyCompact.lean#L210). The actual loss was **47,013.370**. Both forecasts declined it. Over all 33 offers, mean absolute error is worse for the regression (2,232.71 against 1,833.10). It gets 19 purchase signs right against 29 for the constant.

The distinction matters for pricing. Squared error counts mistakes even at large **negative** additional charges, where a subsidy makes an unattractive offer relevant. The [area identity](LOGICAL_ACTIVATION.md#what-does-squared-error-pay-for) converts this to an exact comparison. Restrict the integration to **nonnegative** additional fees. The square root of twice the mean regret area now favors the constant, 547.53 against 953.80. On this panel there is no nonnegative uniform surcharge at which following the Direct-based regression earns more than following the constant. The [surcharge check](../examples/value_thresholds.py) independently resums the gains over the chosen files at zero, at every positive forecast and just below it. The margin is linear between these events and zero beyond the last one. This compares the original forecasts and fixed bills. It keeps the reward per proof in training unchanged.

### What happened to the profitable offers?

In the reserve, Direct and Pass both proved 20 of 87 statements. Buy reached 24 and kept all 20. Three new proofs cite the purchased rule. In run 2 Buy lost 50,425.431 against Direct and 45,635.175 against Pass. Removing just the compactness file changes those figures to **−3,412.061** and **+1,370.947**. It matters both which attempt failed and which search would otherwise have run.

* The [determinantal ideal file](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/DeterminantalIdeal.lean#L33) supplied the identity expressing a minor as a determinant. Checking it cost 38.290. Both subsequent proofs cite it. The Direct-based model forecast −1,610.616 and declined it. The actual gain over Direct was +2,891.561. The Pass-based model bought it.
* In [primitive recursion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Primrec/Basic.lean#L190) just the first request benefited. Both models bought. It earned +484.346 against Direct, +690.240 against Pass. The Pass-based model gave exactly the same forecast here and on the compactness file, **+393.991**. Both begin with signal 7. The [paid inspection study](LOGICAL_INSPECTION.md) asks what it could be worth to tell them apart.
* On [harmonic numbers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Harmonic/Defs.lean#L26) the Direct-based forecast was +3,950.543. The sole request returned −64.334 relative to Direct. The largest positive score missed the sign.

Against Pass the fitted model found four of the five profitable reserve purchases. It also bought the compactness rule. The 18 decisions to buy together lost 46,131.294 against Pass on the fixed bills. The gain from guessing more signs correctly (18 against 5) did not compensate for the size of the losses.

### What did the forecasts earn inside Lean?

The **Direct-based policy** on reserve added the primitive-recursion proof. It beat its matched control by 178.449 in run 1 and 178.025 in run 2. That control pays to compute the same forecast and tries Pass exactly where the policy buys. The comparison stays positive even with the worst pairing of rotations in run 2 (+174.452). The cost of choosing the extra search over Direct was larger. The matched control itself lost 663.481 to Direct. The policy thus ended **485.456 behind**. Its 33 decisions cost 16.755. The margin against Direct was negative under every pairing of rotations in both measurements.

Removing RingTheory was the only one of 14 directory deletions to give this policy a gain in both runs (+89.936 and +90.258). That directory includes [a single costly decision](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Int/Basic.lean) worth −551.597 in run 2. Both models predicted a gain for that file.

The **Pass-based policy** added the primitive-recursion proof and both determinantal ideal proofs. Against its own fallback it lost 46,138.443 and 46,137.815 respectively. It too lost to Direct.

Here are the live results for all three panels. Direct won among the fixed plans at 1,000 on each panel. The reference is the fallback used to train that predictor. “Equal misses” leaves the bill intact except for equalizing command work where both the policy and its reference failed. This is a diagnostic. The work was spent. The last three columns use run 2.

| Panel | Reference | Purchases | Proofs added / lost | Net vs Direct, run 1 | Run 2 | Net vs reference | Equal misses vs reference |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Screened | Direct | 15 | 7 / 0 | −6,646.842 | −6,647.186 | −6,647.186 | +6,946.248 |
| Screened | Pass | 22 | 8 / 0 | −25,029.069 | −25,028.193 | +814.803 | +6,355.776 |
| First | Direct | 23 | 2 / 0 | −7,350.937 | −7,351.034 | −7,351.034 | −1,595.982 |
| First | Pass | 40 | 8 / 0 | −18,325.173 | −18,325.494 | −2,752.237 | +6,360.684 |
| Reserve | Direct | 12 | 1 / 0 | −485.836 | −485.456 | −485.456 | +377.114 |
| Reserve | Pass | 18 | 3 / 0 | −50,928.645 | −50,928.071 | −46,137.815 | +2,153.209 |

**The two forecasts found different proofs.** On the first offers the Direct-based policy picked up [two proofs about finite orders](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SuccPred/Fin.lean#L42). Neither cites the purchased lemma. The Pass-based policy picked up the other eight proofs that Buy had added. Five cite the lemma. It spent an extra 9,112.921 on the 176 requests it and Pass both missed. The price of choosing the wrong search on those misses exceeded the credit for all eight successes.

The matched control helps separate two effects. With decisions held fixed, buying instead of trying Pass on the chosen files earned 2,544.597 on screened files, lost 2,681.072 on first offers and earned 178.025 on reserve. The choice to try an additional search in the first place cost more than those gains. Both forecasts stayed below Direct even under the most favorable pairing of rotations on every panel in both runs.

### Did selective activation avoid the large loss?

The original policies are independent controls for the numerical forecasts. Both of the triggers that earned a profit on the screened files activated the helper on the compactness requests. All figures below include selection work. The price remains 1,000 per proof. Each plan retained the same 20 Direct proofs.

| Reserve plan | Files paid | Proved | Gain over Direct, run 1 | Run 2 |
| --- | ---: | ---: | ---: | ---: |
| Pass | 0 | 20 | −4,790.202 | −4,790.256 |
| Buy | 33 | 24 | −50,425.708 | −50,425.431 |
| Rescue | 26 | 24 | −63,900.857 | −63,900.576 |
| Portfolio | 12 | 20 | −52,411.037 | −52,410.487 |
| Binary | 24 | 23 | −51,163.913 | −51,163.736 |
| Gate | 3 | 20 | −7,300.002 | −7,299.803 |
| Shared | 11 | 21 | −51,539.849 | −51,539.630 |
| Repeated | 9 | 21 | −50,646.750 | −50,646.544 |
| Sunk | 18 | 24 | −48,176.967 | −48,176.466 |
| Shared with Pass | 0 | 20 | −2,661.927 | −2,662.111 |

Shared tried assisted search 35 times, Repeated 25 times and Sunk 46 times. Shared and Repeated added the same one proof in primitive recursion. Sunk added all four proofs that Buy added. Even **without the compactness file**, the three rules remained behind Direct by 4,525.887, 3,632.801 and 1,162.723 respectively in run 2. No single group deletion reversed any of these three conclusions in either measurement.

All four [training optima](#four-training-optima) induce exactly the same decisions on these 87 reserve requests. The failure here is within the support of the training signals. The omitted signals 4 and 12 never occur here.

### Which earlier files move a forecast?

The regression on counts made a large error on [`Data/ENat/Monoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/ENat/Monoid.lean#L256). This prompted an exploratory [influence analysis](LOGICAL_ACTIVATION.md#can-raising-the-reward-for-a-proof-discourage-a-purchase) after seeing screened predictions and returns. We kept all fits and deployments fixed. The example uses run 1 so it can be reproduced with the compact ledger.

* The offer cancels a natural cast from both sides of an equation over `WithBot ℕ∞`. The first request asks to cancel 1. The model forecasts **+4,061.767** over Direct. Buy earns **−2,152.720**. Both searches miss all eight statements. Setup costs only 88.639 of the difference.
* The largest contribution, +3,055.756, comes from [`Algebra/Field/Basic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/Basic.lean#L32). There, `add_div` rewrites a sum divided by a common denominator. Six proofs use the rule and the gain is +7,229.409. With the other training targets fixed, one extra heartbeat of gain on that file moves the new forecast by about +0.423. This is an exact linear decomposition at fixed design. Removing a file or retraining the selector would change the design itself.
* A uniform bound on training label errors can be amplified by a factor of 4.750 in this forecast. Moving it down to zero requires allowing changes of at least 855.047 per training file, attained by choosing directions to align their effects. The large error on the new file does not require any error in the training data.

All 103 training files gain or keep the same **number** of proofs on buying, relative to each reference. On the 16 files with a strict increase, paying more for each proof raises the training label. We held the selected features and penalty fixed and asked whether a refit at the higher reward can make buying **less** attractive. The [unit fits](../examples/acquisition_influence.py) recover every prediction as a signed sum of training gains. The same weights applied to proof count differences give the change per unit of proof reward.

**78 of 161 forecasts against Direct fall as the value of each proof rises.** There are 27 on screened files, 31 on first offers and 20 on reserve. Both measurements give the same counts. In four cases a positive forecast at 1,000 becomes negative by 5,000. Here are all four in the first measurement. Each entry compares buying with Direct before paying to make the decision.

| File | Forecast at 1,000 | Actual at 1,000 | Forecast at 5,000 | Actual at 5,000 |
| --- | ---: | ---: | ---: | ---: |
| `Basic/ENNReal/Real` | +60.730 | −709.975 | −3,802.180 | −709.975 |
| `SetTheory/Cardinal/Regular` | +1,440.217 | −5,697.975 | −448.231 | −5,697.975 |
| `Order/Types/Defs` | +58.361 | −32.372 | −330.441 | −32.372 |
| `Computability/Primrec/Basic` | +15.932 | +484.357 | −393.129 | +4,484.357 |

On the first three, Buy adds no proof. Raising the price leaves their realized return unchanged and the refit avoids losing money on them. On primitive recursion the change **turns off the only profitable purchase the model had found in the reserve**. One more unit of reward raises the actual return by one and lowers the forecast by about 0.102. This is an error in how the model transfers changes across files. Its behavior cannot be inferred from the sign of the training changes alone.

Every forecast against Pass rises. All its training weights are strictly positive, including those on files with extra successes. The [pooling calculation](LOGICAL_ACTIVATION.md#can-raising-the-reward-for-a-proof-discourage-a-purchase) explains why. Avoiding the reversal still leaves the model unable to distinguish primitive recursion from compactness at the first request. Both present the same coarse signal.

## Is there one price that would have worked?

Keep every measured decision fixed. In each panel ask for a common proof reward at which the deployed policy beats **all four fixed plans**, in both measurements. A comparison is affine in the reward. Intersect the strict inequalities directly, including rewards between the grid points.

* On the screened and first-offer panels together, five policies have a nonempty interval. Repeated wins for prices between about 1,932 and 3,613. Shared wins between 2,700 and 3,421. Option, Pooled and Sunk also have such intervals. Only Sunk retains a common interval after requiring the same price to survive every individual evaluation-group deletion.
* On reserve only two policies ever win. Sunk requires more than 13,044, whereas its screened advantage disappears by 5,072. The Direct-based numerical policy needs a price between about 1,486 and 17,647 on reserve and has no winning interval on the first offers.
* **No single measured policy with a common nonnegative price beats the fixed plans across all three original panels.** This statement quantifies over deployed choices available on those three panels. It leaves open whether a different trigger, a mixture of triggers or retraining at each reward could work.

### How much could better use of the signals recover?

Allow training on the very panel being scored. Use the trigger measurements of Buy and Direct, pay setup on first use and omit dispatch. The table gives upper bounds on the gain over Direct in run 2 at the original price, rounded to configured heartbeats.

| Observation available to the rule | Screened | First | Reserve |
| --- | ---: | ---: | ---: |
| No distinction, or four token-overlap categories | 0 | 0 | 0 |
| Also offer relation and relative length, 16 signals | 2,648 | 4,887 | 3,363 |
| Also request position ≤ 2 and request relation, 64 signals | 4,990 | 7,717 | 3,363 |
| Whole history of 16-way signals and ownership | 9,509 | 8,710 | 3,604 |
| Unrestricted choice on every individual request | 13,352 | 11,776 | 5,043 |

The first three rows use a [shared-cost certificate](LOGICAL_ACTIVATION.md#sharing-setup-creates-complementarity) at each resolution. The history row uses [backward induction](LOGICAL_ACTIVATION.md#what-is-a-lemma-worth-after-this-request). It need not dominate the 64-way rule, which has a different observation. A complete history is often almost a file name. Of 264 different prefixes on the screened files, 201 occur only once. The corresponding counts are 116 of 144 on first offers and 37 of 53 on reserve.

Even the 16-way rule could have made a gain **separately** on each panel. The [workload mixture test](LOGICAL_ROBUSTNESS.md) asks whether the *same* rule can do this on several panels and how much the prover gives up by having to choose early. It uses a new rotation of the fixed commands that also includes definition lookup.

## How often does the hidden horizon matter?

Keep the [known path and hidden endpoint](LOGICAL_ACTIVATION.md#what-if-the-horizon-stays-hidden) model. Use the same command medians and every pair of rotations as in the [first-action calculation](#can-the-prover-wait). These are **minimax regrets**, in configured heartbeats per file. They measure the cost of uncertainty about when requests end if the buyer knows what each request could earn. None of the trained models had this information.

Of the original 281 files, including development, the following five have positive risk for an unknown fixed endpoint in both measurements. The other 276 have zero risk. A fixed endpoint here means fixed privately by the opponent before seeing the buyer's choice. An adaptive endpoint may end a file the moment it detects a purchase. The table uses run 2.

| File | Split | Reveal after first action | Hidden | Adaptive | Hidden, equal work on same outcomes |
| --- | --- | ---: | ---: | ---: | ---: |
| `Order/SymmDiff` | Train | 10.021 | 10.021 | 13.208 | 0 |
| `Data/Set/Sigma` | Train | 0.648 | 0.648 | 0.663 | 0 |
| `Analysis/LocallyConvex/BalancedCoreHull` | Screened | 68.908 | 71.905 | 134.309 | 0 |
| `Dynamics/TopologicalEntropy/DynamicalEntourage` | First | 78.572 | 78.572 | 95.411 | 78.572 |
| `Analysis/LocallyConvex/WeakOperatorTopology` | Reserve | 52.052 | 52.052 | 91.775 | 0 |

Every listed reversal held on every pair of rotations. Keeping the horizon hidden after the first decision increased the median-based risk only for the balanced core example. Both routes missed **every** request there. In the weak operator file, the first three attempts all succeeded on both routes. Buy saved 120.258, 120.151 and 120.099 before a single fee of 212.033. The other two requests failed. Equalizing the shared successes removes the uncertainty.

There were eight reversals under **commitment** to a whole plan on the 161 deployment files. Three remained with flexible use. Only one remained with equal work for matching outcomes. In [that file](#could-an-existing-definition-do-the-job), two successes depend on using the lemma within this particular menu.

On the [second-ranked panel](LOGICAL_INSPECTION.md#did-inspection-transfer) two of 50 files had positive risk. On `Data/Nat/Hyperoperation` the three timing models above gave 18.314, 26.174 and 57.064. Equalizing work on shared misses erased that conflict. On `Data/PNat/Interval` they gave 15.335, 15.335 and 23.067. Equalizing work on all matching outcomes erased it too. Both conflicts held on every pair of rotations. Across all **331** files so far, seven have a positive hidden-horizon value and only the dynamical example survives the strict control. The [online replay](../examples/acquisition_online.py) checks 9,030 purchase lotteries per measurement.

### Could an existing definition do the job?

In [Mathlib's dynamical entourages](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/TopologicalEntropy/DynamicalEntourage.lean#L49), two points are close up to time $n$ if their images at **every** earlier iterate are close. A lemma rewrites this condition as an intersection over a bounded interval. The next two questions ask about membership in this relation and in its ball. The other two concern uniformity and neighborhoods.

The first two paid commands earn 586.678 and 540.600 before a setup fee of 682.089 in the earlier run 2. Buying therefore loses **95.411** if only the first question arrives and earns **445.189** if both arrive. Both proofs cite the helper. Deferring the purchase to the second question would leave just 540.600 to repay setup. Committing to assisted search on the two later misses would spend another 1,210.703 over Direct. The choice to **use** a purchased lemma matters as much as the purchase itself.

The source proof on line 60 already suggests a different action. We supplied the name `dynEntourage` by hand, after seeing this example. [Replay](../examples/EntourageBenchmark.lean) all nine plans at the source boundary before line 55. The prover never gets the first membership proof as a premise for the second. Each order uses nine rotations. The two online policies run the same original [Sunk trigger](#which-requests-should-see-the-lemma), which is active for the first two questions and inactive on the others. Results below include their decision costs. The first four numerical columns show **cumulative** gain over Direct in the forward measurement. The last uses reversed order.

| Extra attempt or policy | Proved | After 1 | After 2 | After 3 | After 4 | Reverse, after 4 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| No extra attempt | 0 | 0 | 0 | 0 | 0 | 0 |
| Pass | 0 | −54.552 | −221.816 | −229.785 | −241.553 | −241.599 |
| Buy | 2 | −95.399 | +445.212 | −171.114 | −765.515 | −765.557 |
| Pay, omit name | 0 | −729.928 | −890.554 | −898.534 | −910.378 | −910.457 |
| `simp_all [dynEntourage]` | 2 | +801.093 | +1,556.430 | +1,317.144 | +1,099.408 | +1,099.374 |
| `simp [dynEntourage]` | 2 | +849.898 | +1,658.826 | +1,516.488 | +1,389.396 | +1,389.352 |
| `simp_all [dynEntourage, SetRel.mem_ball]` | 2 | +797.750 | +1,549.516 | +1,306.947 | +1,085.861 | +1,085.808 |
| Sunk using the lemma | 2 | −95.656 | +444.680 | +444.390 | +444.014 | +443.989 |
| Sunk using `simp_all [dynEntourage]` | 2 | +800.836 | +1,555.898 | +1,555.599 | +1,555.228 | +1,555.195 |

The helper mattered compared with paying for the same declaration and withholding its name. Against **any** of the three definition hints the first purchase was worse at every endpoint, with or without equalizing work on identical outcomes. The horizon reversal has disappeared. This is a single case chosen in hindsight. The next [automatic retrieval experiment](LOGICAL_ALTERNATIVES.md) charges for finding a definition and caches even a failed search.

## Do generated rules earn their cost?

**With this generator, they did not.** All eight plans that scanned for rules proved the same 95 of 172 requests. They retained all 82 that Direct could prove. None of the 13 additional proofs required a purchase. Buying every proposal put fresh names into 54 accepted proofs and still lost more than 7,200 configured heartbeats against Pass. Even taking the cheapest rotation for All and the most expensive one for Pass separately on each file would leave All behind by over 7,200 in either run.

The [13 source prefixes](../examples/transfer_streams.py) cover eight topics. The panel came from a scan for bound operations in 3,035 cached modules, followed by manual choice of usable sections. It includes eight requests from earlier proof or stopping experiments, with no exact request overlap with prior purchases. On the seven previously unused files alone, Direct proved 2 of 71 and every scanned plan proved **the same 6**. These rates reflect the selected searches and statements.

| Frozen plan | Proofs | Proofs citing a fresh rule | Work in run 1 | Work in run 2 |
| --- | ---: | ---: | ---: | ---: |
| Direct | 82 | 0 | 38,174.651 | 38,174.631 |
| Pass | 95 | 0 | 93,381.720 | 93,381.154 |
| Retrieve | 95 | 0 | 94,263.734 | 94,263.665 |
| Learned | 95 | 0 | 96,364.324 | 96,363.774 |
| First | 95 | 47 | 97,219.867 | 97,219.252 |
| Complete | 95 | 0 | 98,731.465 | 98,731.172 |
| After | 95 | 50 | 98,948.919 | 98,948.466 |
| Notation | 95 | 54 | 100,206.853 | 100,206.725 |
| All | 95 | 54 | 100,605.507 | 100,605.140 |
| Each | 95 | 54 | 101,227.846 | 101,227.596 |

The [learned selector](../examples/bound_purchase.py) chose Pass on six files and Retrieve on seven. It never chose generation. At the 1,000 price it finished 2,982.604 below Pass and 45,189.673 below Direct in the first run. It cannot beat Pass at any price per proof. Estimating individual returns also proved hard. For six of the seven nontrivial scanned actions, predicting with a single training mean in each held-out fold gave smaller root mean squared error than using the learned leaves. For All the two errors were 570.01 and 649.34 per file. Only First improved, from 580.16 to 537.42.

**When does additional search pay?** In the first run Pass breaks even with Direct at about 4,247 per proof. The scan itself cost only 39.029 in total. Direct also omits the extra simplification and the guided search where available. Perfect hindsight over the nine controls at 1,000 would improve on Direct by 4,385.445, all from two order-theory files. Of that, just 0.008 remains after allowing the hindsight chooser to use Direct, Pass and Retrieve. The repeat gives 0.045. Both differences are tiny relative to rotation variation.

A separate [exploratory replay](../examples/acquisition_review.py) let the tree select Direct **before** the scan. It used the same folds, depth and minimum topic support, masked the unavailable candidate count and gave the decision away for free. It chose Retrieve on the set and cardinal files and Direct on every other file. This lost 11,857.696 against Direct and missed both profitable order files. Withholding their common topic removes both examples at once. A new study should ask whether a cheap pre-search observation can identify the need for a particular proof step.

### What did supplying the names change?

A separate [three-way experiment](../examples/BoundMechanism.lean) opens Pass and All for each rotation. **Blinded** starts from the very same All account, with the same setup charge and declarations. It empties the list of fresh names offered to the simplifier, which also changes the work of checking list membership. Independently inspect the resulting proof terms for those names. Rotate the three searches and reverse the order on the second measurement.

| Savings in configured heartbeats | Run 1 | Run 2 |
| --- | ---: | ---: |
| Pass to Blinded, search alone | 307.654 | 308.584 |
| Blinded to All, search alone | 1,260.659 | 1,260.683 |
| Pass to All, search alone | 1,568.313 | 1,569.267 |
| Pass to All, including acquisition | −7,223.905 | −7,223.145 |

All three solved exactly the same 95 statements. The count of proofs referencing fresh helpers dropped from 54 to zero under blinding, yet **19.6% of the gross search saving remained**. In the Boolean file, Blinded saved 192.386 and 192.231 over Pass. Adding names changed those savings by −0.028 and +0.013. This comparison isolates the effect of offering the names with the paid state held fixed. The particular change in that state behind the remaining savings is unknown.

The linear-order file alone saved 1,529.244 and 1,529.284 from explicit names. On the other twelve files together, naming the lemmas **increased** search costs by 268.585 and 268.601. In particular, four multiset proofs mentioned fresh helpers and the search on that file cost an additional 523.816 and 523.869. A citation tells us how a solution was obtained. To estimate the value of the concept we also need the solution or failure without it.

### What failed in the generator?

The fixed generator made 24 proposals. It established 18. A limited [catalogue search](../examples/BoundRetrieval.lean) found 16 already available equivalents, including 14 of the 18 established rules. Retrieve used an identified prior name in 49 proofs. The dependency count tracks a preferred equivalent per proposal in newly added proof terms. It can miss a different equivalent, an implicit derivation or a search that benefits without mentioning the helper.

Six unsuccessful establishment attempts consumed 2,796.741 of All's 8,792.527 setup bill in the first run. [Separate Lean proofs](../examples/GeneratedRuleAudit.lean) replayed at the original prefixes settle every rejected proposition. The filter product converse follows from the projections. Four divisibility converses follow from transitivity. **The cardinal multiplication converse is false.** With an infinite upper bound $c$, $a=0$ and $b>c$, the product is small although $b$ is large. The exact corrected statement is

$$
a b\le c\quad\Longleftrightarrow\quad a=0\ \lor\ b=0\ \lor\ (a\le c\ \land\ b\le c).
$$

The simpler proposed equivalence holds exactly when $(a=0\Rightarrow b\le c)\land(b=0\Rightarrow a\le c)$. This is weaker than demanding two nonzero factors. These proofs diagnose the frozen generator. The measurement still charges the original attempts.

## Running it

Use the repository's Lean 4.36.0 toolchain and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The Python scripts use the standard library on Python 3.11 or later. Run from the repository root. To train on the [compact development ledger](../examples/value_training.csv) extracted from measurement 1, run

```sh
python3 -B examples/value_demo.py fit
python3 -B examples/value_demo.py run --family Data/Nat/PrimeFin
python3 -B examples/acquisition_influence.py why --family Data/ENat/Monoid
```

The first command rebuilds all inputs from the pinned Mathlib sources, fits the 32 candidates, selects two and checks optimality in Lean. The second does the same and deploys the two sign decisions, their matched control and the original block plans on a validation file. Change `--family` to any file in the supplied-proof experiments. The third command explains each prediction for the specified file with the most positive and most negative training contributions and the smallest uniform label change required to reach zero. It uses the compact ledger alone. The [short driver](../examples/value_demo.py) also accepts `check /path/to/replay1` to verify the compact targets, coefficients and certificates against the original run.

On the validation example `Data/Nat/PrimeFin` the two forecasts differ in sign. Buy is predicted to lose 496.739 to Direct and earn 394.032 over Pass. All three fixed plans proved the same three of eight statements in the demonstration. Buy actually lost 243.431 to Direct and 40.185 to Pass. The first model correctly stayed with Direct. Its decision cost 0.457, and it finished 0.504 behind that control. The second model paid for a helper and missed the sign. This example shows what each printed number means. The timing totals can vary on a fresh run.

For a replay of just the original trees try

```sh
python3 -B examples/acquisition_study.py demo --family Data/Nat/PrimeFin
```

This compiles the needed imports, reads [the fitted policies](../examples/purchase_policy.json), runs all seven block arms in Lean on one validation file and checks the receipts and statement types. Change `--family` to another file in either panel, omitting `Mathlib/` and `.lean`. The demo uses a temporary directory. The example illustrates how to inspect a deployment. It is a single development file.

For both measurements, all comparisons and the certificates, use a new output directory. A complete run can take many hours. The example drivers also accept individual phases to resume a measurement. Use a single worker for large imports unless memory permits more.

```sh
python3 -B examples/acquisition_study.py build
python3 -B examples/acquisition_study.py run /tmp/acquisition-study
```

To recheck saved data in an existing directory, including every reported proof identity, decision and charge, run

```sh
python3 -B examples/acquisition_study.py verify /tmp/acquisition-study
```

The verifier reconstructs the numerical results from the saved traces, checks source hashes and rechecks the Lean optimality certificates. Repeating the tactics themselves requires a fresh measurement. The [full driver](../examples/acquisition_study.py) spells out the order. If running `value_experiment.py` separately, also run `lake build examples.ThresholdCertificate` before `report`. The full build includes that target. The training phases save the source manifest, fitting cells, policy, code hashes and input hashes before their test phase. This is a reproducibility check, with no cryptographic timestamp. The exploratory notation fit is separate.

* `offers.csv` pairs each lemma with the Binary leaf’s original Buy minus Pass prediction and the two numerical forecasts. `requests.csv` tracks each assisted command against Pass and Direct, including misses and running balances after one setup charge. In `offers.csv`, `signal_training_files` counts earlier training files with the same first signal and `vector_training_files` uses all 46 first-request counts. The `_hb` columns use **configured** heartbeats, with predictions rounded to 0.001. Add `after_first_hb` and `later_hb`, then subtract `overhead_hb`, to recover `buy_minus_pass_hb`. `first_positive` gives the first positive balance before that overhead. It may become negative again. `net_equal_misses_hb` gives no credit for changing the search bill when neither route solved the goal.
* `review.csv` compares the live policies through the inspection trial with the original fixed bills at each price. Setup and decision columns use separate medians and need not add to the median total with other components. The additive breakdowns in `review.json` and the paired search diagnostics use the rotations at the center of the **whole-block** bill, with equal weights on the two middle ones for an even count. Rows for subpanels overlap. Do not add the two repetitions or treat rotations as extra samples.
* `review.json` contains [cost decompositions](../examples/acquisition_returns.py), predictors, forecasts of unchosen actions and the additional pre-scan comparison. Numeric work is in **raw** heartbeats. Divide by 1,000 for the units in the tables. A grid label such as `1000` already denotes a configured price per proof.
* Each `replay*/value/forecasts.csv` gives the actual incremental gain (`target`), the four corresponding forecasts, and what the fitted decision earned in the live trial. Monetary columns use configured heartbeats with six decimals. The `constant` is the training mean. The `tree` uses the Portfolio cell for the Direct comparison and Binary for Pass. `alternative` keeps the best nonconstant model by validation error even if a constant would have won. `selected` is the deployed forecast. `replay` uses fixed bills and `live` uses the whole paid run. Their difference includes variation between measurements as well as decision cost. Exact rational forecasts, squared losses and group deletions are in `value/results.json` in raw units. The area diagnostics under `thresholds` are a separate analysis of those forecasts.
* `influence.json` gives the largest signed training contributions, sensitivity to label errors, and the response to changing the proof reward **in training** with the model family and penalty fixed. Its `start` is a zero-based offset into `influence-cases.json`, followed by one unit problem per training file in the order recorded in `train`. All monetary values are in raw units. The slope counts proofs.
* `feedback-1.json` and `feedback-2.json` contain the expected scores over all assignments of the earlier routes. `transfer` uses screened files for the update. `disjoint` excludes the target directory. `screen` and `first` are the two within-panel checks. `mse` is in squared raw units. `subsets` records every potentially profitable precommitted audit within each leaf and counts all sets excluded by the [symmetry bound](LOGICAL_ACTIVATION.md#could-a-smaller-fixed-audit-pay-for-itself).
* `horizon-1.json` and `horizon-2.json` give the first-decision bounds, by file. `equal_misses` gives no credit for differences in command cost when both routes fail. `equal_outcomes` also equalizes the cost of shared successes. `horizon-cases-*.json` contains the corresponding inputs to the [Lean checker](../examples/HorizonCertificate.lean), including every pair of rotations.
* `online-1.json` and `online-2.json` compare [three ways to reveal the horizon](#how-often-does-the-hidden-horizon-matter). The matching `online-cases-*.json` files supply optimal lotteries to the [checker](../examples/OnlineCertificate.lean). `entourage` holds the [hand-supplied definition control](#could-an-existing-definition-do-the-job).
* `ceilings-*.json` supplies hindsight allocations for all four vocabularies to the [Lean checker](../examples/ActivationCertificate.lean). A prefix seen once can identify the rest of its file in hindsight. Treat the values as opportunity bounds.
* In `review.json`, `credit` gives each possible switch under fractional credit, its exact threshold and supporting files. In the screened and first-offer panels, `returns.advance` records the first and later attempts Option made in addition to Myopic. `common` measures variation on identical actions. Subtract both the setup difference and remaining `charges` to recover the net comparison.
* `review.json` also intersects the open price intervals for strict improvement over the four original fixed plans. `prices` uses the same price across the two repetitions and, for `both`, across the two panels. `all` covers the three original supplied-offer panels. `second` covers the inspection study and `four` includes Shared and Repeated across all four panels. `robust` requires the same price to survive every single evaluation group deletion as well. These checks reprice the original choices.
* For the additional inspection files, see the [query ledger](LOGICAL_INSPECTION.md#reproducing-the-experiment) and the rows labeled `second` in `review.csv`. The earlier `offers.csv` and `requests.csv` cover the three original panels.
* For the third-ranked files and definition retrieval, see [the alternative plans](LOGICAL_ALTERNATIVES.md) and [the tests across workloads](LOGICAL_ROBUSTNESS.md). Those follow-ups use their own `alternative` and `robust` subdirectories. A separate [`lottery` experiment](LOGICAL_ROBUSTNESS.md#does-the-gain-survive-a-real-decision) charges for drawing a rule and routing the requests. It includes the original draws and a comparison that disables buying on those same draws.
* `replay1` and `replay2` contain the supplied-offer study and its subdirectories. `bound1` and `bound2` contain the generated-rule measurements. `mechanism1` and `mechanism2` isolate the effect of passing names. `presentation` records the kernel-checked changes in wording. The raw traces preserve individual rotations and all ordinary misses.

The [screened selection](../examples/acquisition_selection.py), [first-offer selection](../examples/prospective_blocks.py) and [reserve selection](../examples/value_blocks.py) can also run the prefix eligibility checks without timing target tactics. Discovery depends on the local cache. The measurements use pinned manifests. Search excludes compilation, source reading, offline fitting and the independent source and receipt checks. Offer discovery for the supplied-proof panels remains unpriced. In the generated-rule measurements, scanning the visible proof environment and retrieving hints are in the charged work.

## 🔴 ALSO FAILING ON MASTER

On a clean archive of master `265b6aaa9eb9ca974e358ba36ad872a36261c6c6` the standalone probes reproduced **49 recursion-limit failures on 38 goals**. These counts describe tactic probes at specific Mathlib source boundaries, outside the repository test suite. A repeated policy execution of the same failing command does not count again.

* The earlier `toIcoMod` probe gave 4 failures on the unassisted route and 3 on the paid route. Locally removing `self_sub_toIcoDiv_zsmul` from the unfolding attempt eliminated all seven recursion failures and left two ordinary unsolved goals per route.
* Expand uses a different tactic order and puts `simp_all [_root_.toIcoMod]` after `rfl` and `simp`. It reproduced 3 recursion failures on lines 720, 724 and 732 of `Algebra/Order/ToIntervalMod`, all among those same four goals. Disabling the inverse rewrite locally removed all three errors and left two ordinary misses.
* Expand triggered another 6 on lines 65, 66, 68, 71, 82 and 91 of `Data/Nat/PrimeFin`. The definition of `Nat.primeFactors` unfolds to a list converted to a finite set, while `Nat.toFinset_factors` folds it back. Disabling just that rewrite locally removed all six recursion failures and left three ordinary misses.
* On `Basic/Real/ENatENNReal` lines 80, 82, 83, 86, 89, 93 and 100, expanding `ENat.toENNReal` put the map back in a form that `ENat.map_coe_nnreal` rewrites to the coercion. Disabling the latter removed all seven recursion failures. The seven targets remained unsolved.
* Expanding `Cardinal.univ` recreates `#Ordinal`, which `Cardinal.mk_ordinal` rewrites back to a universal cardinal. All eight attempts at `SetTheory/Ordinal/Univ` lines 119, 122, 127, 133, 137, 140, 144 and 148 failed by recursion. Excluding `Cardinal.mk_ordinal` locally recovered line 144 and left seven ordinary misses.
* In `SetTheory/Ordinal/Veblen` line 72, expanding the recursive definition `Ordinal.veblenWith` inside `simp_all` gave one recursion failure. A single rewrite and the nonzero hypothesis recovered the proof.
* The same pattern applies to `OrdinalApprox.lfpApprox` on lines 89, 93, 98, 105, 127 and 140 of `SetTheory/Ordinal/FixedPointApproximants`. A single rewrite followed by ordinary `simp_all` removed all six recursion failures and proved line 89. Five ordinary misses remained.
* The scanned proof plan for `SetTheory/Cardinal/Arithmetic` line 178 gave 1 failure. Removing the extra `grind` hints still reproduced it. Omitting the explicit `le_antisymm_iff` expansion removed the recursion but left the goal unsolved. Direct also left it unsolved.
* At `Analysis/Normed/Module/MStructure` lines 100, 134 and 151, the L-projection complement equivalence rewrites a projection into its complement. Applying it forwards in `simp_all` produced three recursion failures in Buy and three on retry. Reversing the equivalence removed all six recursion failures. Each route then left all three goals unsolved.
* At `Topology/Compactness/CountablyCompact` lines 214 and 217 the rule replaces a set by the full set in its subtype. Forward rewriting creates another instance of the same pattern. Buy and retry each reached the recursion limit on both goals. Reversing the rule removed all four errors and left both goals unsolved on each route.

The benchmark retains the original attempts and charges, including these failures. The diagnostic variants are separate controls.
