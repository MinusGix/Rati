# When should the prover look up a definition?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Supplied offers](LOGICAL_ACQUISITION.md) · [Inspection](LOGICAL_INSPECTION.md) · [Trigger theory](LOGICAL_ACTIVATION.md) · [Workload mixtures](LOGICAL_ROBUSTNESS.md)

A lemma that earns its fee against one fallback can become worthless if the prover has a better alternative. [Two proofs about dynamical systems](LOGICAL_ACQUISITION.md#could-an-existing-definition-do-the-job) made the problem concrete. Both cited a newly established lemma. Giving the simplifier the underlying definition instead got both proofs for less work. We had read that definition's name in the source. Could the prover itself find it in time? Which other lemmas would it still need?

## What the prover can see and buy

Use the same supplied proofs, anonymous requests, [cheap signals](LOGICAL_ACQUISITION.md#which-requests-should-see-the-lemma) and proof price as in the original acquisition experiment. On each request the policy sees a signal $j$ between 0 and 15. It can choose one of three actions.

| Action | First charge in this file | Command on this request |
| --- | --- | --- |
| Direct | None | Try `rfl`, `simp`, then `grind` with rollback. |
| Expand | Elaborate the offer and look up a definition. Cache success or failure. | If a name was found, add `simp_all [name]` just before `grind`. On a failed lookup run Direct. |
| Buy | Check the supplied proof as a fresh declaration. Keep the paid environment. | Add `simp_all [ratiSourceHelper]` just before `grind`. |

Choosing Expand does not oblige the prover to use it on later requests. Choosing Buy leaves Expand available. If it uses both resources it pays both fees, each once. A failed lookup is charged. Only the Buy route can see the new declaration. Each proof attempt begins at the same boundary of the original source file, with that single change for the paid route. Later requests never inherit an earlier solution.

[Retrieval](../examples/AlternativeCore.lean) inspects the elaborated offer in the original environment. It does not read the supplied proof. Skip outer binders and hypotheses, take the left operand of an equation or equivalence, and visit its expression tree in order, including implicit arguments. Visit the function before its argument. The older weak inequality offer uses the whole proposition. Select the **first public, safe definition introduced in the current file** whose fully qualified name parses back to the same identifier. Skip instances, projections, private and internal names, matchers and auxiliary eliminators. This is a deterministic search rule. It need not pick the part of the expression a mathematician would expand.

The [executable tests](../examples/AlternativeExamples.lean) include a right-side decoy, a premise decoy, a private head, a projection and an escaped identifier. They try an invalid statement on the second call to verify that a cached miss is actually reused. A small development check on two files found `Nat.stirlingFirst` and no eligible name on `Basic/Nontrivial/Defs`.

## What has to be remembered?

Start with a single file and **known** command outcomes. A new request can choose independently among the available resources. Let $e_i$ and $b_i$ be the value of expansion and lemma use relative to Direct on request $i$, before setup. Each includes the proof reward and the difference in command cost. Define three numbers

$$
E = \sum_i \max(0,e_i), \qquad
B = \sum_i \max(0,b_i), \qquad
O = \sum_i \min\{\max(0,e_i),\max(0,b_i)\}.
$$

The overlap $O$ is the saving counted twice if one adds the two gross returns. At lookup price $d$ and lemma price $c$, write $u=E-d$ and $v=B-c$. The best total return above Direct is

$$
V(d,c) = \max(0,u,v,u+v-O).
$$

It is possible to pay both fees and earn strictly more than any smaller menu exactly when $O < \min(u,v)$. The extra opportunity a lemma adds **after** admitting definition lookup is

$$
V(d,c)-\max(0,u) = \max\big(0,v-\min(O,\max(0,u))\big).
$$

For example, two requests can each offer value four above Direct. If both resources help only on request one, the gains are $(4,0)$ and $(4,0)$. With each fee one, either resource earns three. The second adds nothing. Move the definition's saving to request two. Each individual value is unchanged, yet paying for both now earns six.

[AcquisitionSubstitution](../Rati/Bridge/AcquisitionSubstitution.lean) proves these formulas and a converse. Any two files, even of different lengths, give the same value at **every pair of nonnegative fees** exactly when their triples $(E,B,O)$ agree. To recover $E$, make expansion free and lemma setup prohibitively expensive. Reverse the fees to recover $B$. Making both free gives $E+B-O$. This is a minimal record in the sense of distinguishing files. It need not be the most compact encoding in bits. Recovering which command should run at a particular position can require more information.

These comparisons permit full hindsight, as if a separate signal identified each request. Learning one choice that generalizes to other files needs a different calculation.

## How to train the two choices together

A policy assigns disjoint sets of signals $A$ and $T$ to Expand and Buy. It takes Direct elsewhere. Let $p_{Ej}$ and $p_{Bj}$ be the **sums** of the signed command gains over all training requests with signal $j$. For each training file $f$, let $S_f$ be the set of its signals. Charge a fee $d_f$ for using Expand and $c_f$ for Buy. The objective is

$$
\sum_{j\in A}p_{Ej}+\sum_{j\in T}p_{Bj}
-\sum_{f:S_f\cap A\ne\emptyset}d_f
-\sum_{f:S_f\cap T\ne\emptyset}c_f .
$$

One cannot simply optimize two independent triggers. They can both ask for the same request. The [solver](../examples/alternative_policy.py) reuses the original shared-setup algorithm to handle all $3^{16}=43{,}046{,}721$ assignments.

1. Begin by allowing expansion at every signal with positive expansion gain. Budget all the lookup fees. This gives a constant offset.
2. Offer to save the lookup fee of any chosen file. For that saving, give up the right to expand on **every** signal in the file.
3. Offer to choose Buy on a signal. For that purchase, give up the right to expand there and pay the setup of every file with that signal.
4. Giving up expansion on a signal costs its positive gain once, even when many saved fees or purchases require that choice. Paying for the same lemma several times in one file likewise costs just one fee.

These changes form another [single shared-setup problem](LOGICAL_ACTIVATION.md#sharing-setup-creates-complementarity). A solution determines a policy. Conversely, an optimal policy can give up all expansions with nonpositive gain and collect every unused lookup fee. The solver checks the offset against the resulting two-resource bill.

### A certificate that also explains the conflicts

Allocate nonnegative amounts $x_{fj}$ from file $f$’s lookup budget to its signals, summing to at most $d_f$. Do the same with $y_{fj}$ for lemma setup, summing to at most $c_f$. A signal absent from the file receives no allocation from it. Then **every** policy earns at most

$$
\sum_j \max\left(0,\ p_{Ej}-\sum_f x_{fj},\ p_{Bj}-\sum_f y_{fj}\right).
$$

For each action, deducting only the allocations on selected signals charges no more than the actual setup bill. Now a signal simply chooses its largest remaining margin. [ActivationAlternatives](../Rati/Bridge/ActivationAlternatives.lean) proves that this upper bound is **tight for every optimum**, including ties, for all finite tables with rational gains and nonnegative fees. The proof reduces the dual problem to [one-resource coverage](../Rati/Bridge/Activation.lean). A matching bound certifies a learned policy without trusting the optimization code.

With three competing paid actions the same certificate can leave a gap. Take one file with three signals. Each action costs one, earns one on two signals and earns nothing on the third. Choose the three different pairs. The best disjoint assignment earns one. For each action, the remaining margins on its pair must sum to at least one. Summing over the three pairs counts each signal twice, so the sum of maximum margins is at least $3/2$. Splitting each fee equally on its pair attains $3/2$. [ActivationTriangle](../Rati/Bridge/ActivationTriangle.lean) proves both optima. Certifying a richer menu calls for a stronger bound.

## Design before testing

The [benchmark](../examples/AlternativeBenchmark.lean) measures the three fixed actions in three cyclic orders on the original 103 training files and 17 validation files. Use command and setup medians for fitting. Count 1,000 configured heartbeats per extra proof. Fit the full menu and each restricted menu independently. Use validation as a diagnostic. Break ties by using the fewest signals outside Direct, then take the first action list in lexicographic order with Direct before Expand before Buy. To check the tie break, multiply the integer objective by $17\cdot3^{16}$ and subtract $3^{16}$ per active signal plus the action list as a base-three integer. The entire penalty is less than the multiplier. [Lean](../examples/AlternativeCertificate.lean) checks both the original optimum and the perturbed optimum.

| Policy | Allowed choices |
| --- | --- |
| Joint | Train with all three actions. |
| Lookup | Train with Direct and Expand. |
| Purchase | Train with Direct and Buy. |
| Replace | Keep Joint’s selected requests. Substitute Expand wherever it would have bought. |
| Shared | Reuse the original trigger, which chooses Buy on signals 6, 7 and 15. |

The earlier four deployment panels are exploratory. Replay all three fixed commands. Simulate each rule on their medians, excluding the cost of routing. The [fresh sample](../examples/alternative_blocks.py) takes every third-ranked candidate in the fixed directory inventory. It counts all earlier nominations, including exclusions, when assigning rank. Do not substitute another file. Technical preflight uses the earlier criteria. Freeze both fits before measuring the new deployments.

There were 49 such candidates, with 132 requests in 14 top-level groups before eligibility checks. Every bucket was sampled earlier. No earlier file or header repeats. No earlier import reaches these modules. In the other direction, 48 of the 49 import development modules.

**32 files with 84 requests in 12 top-level groups passed preflight.** Fifteen have only one request. There were nine mismatched helper types, three mismatched target types, three proof premises, one source replay error and one syntax error. We kept all 17 exclusions. No file, anonymous header or full first-request feature vector repeats an earlier one. Of the eligible files, 31 import development modules and 28 share a directory bucket with an earlier eligible offer. These are fresh files in largely familiar directories.

On eligible fresh files, rotate Direct, Expand and Buy with the five learned or matched choices. Keep all eight rotations. Also rotate the original four fixed plans and check that Direct and Buy agree between measurements, including use of the helper. Compare with the strongest fixed plan over all five options including Pass and Rescue. Count search work, failed lookups, both setup charges and the cost of reading signals and choosing actions. Check every statement type and compare the decisions, outcomes and uses across two measurements. Inspect individual directory deletions. Require strict gains over the strongest fixed plan and both single-resource fits in both measurements before recommending a switch. Report lost proofs separately. The cost to discover the offered lemma and its supplied proof remains outside the experiment.

## What changed when lookup became available?

**The fitted choice changes on signal 6.** Both independent fits chose Expand on 0, 3, 6 and 8, Buy on 7 and 15, and Direct elsewhere. For an equivalence whose request is no longer than the offer, 6 means that only some of the selected tokens reappear and 7 that all do. Signal 15 is the longer-request version of 7. These are literal text features. Without access to definitions the best rule buys on 6, 7 and 15, matching Shared. Without access to lemmas it expands on 0, 3, 6, 7 and 8. Both fits were frozen before collecting any deployment costs for this experiment.

| Trained choice | Training additions / losses | Net on 103 training files | Validation additions / losses | Net on 17 validation files |
| --- | ---: | ---: | ---: | ---: |
| Joint | 50 / 0 | +33,510 | 5 / 0 | +3,176 |
| Lookup | 30 / 0 | +22,263 | 4 / 2 | +456 |
| Purchase or Shared | 25 / 0 | +13,540 | 3 / 0 | +901 |
| Replace | 40 / 0 | +14,737 | 4 / 2 | +23 |

Net is the first measurement's total in configured heartbeats over Direct at 1,000 per proof, with command medians and both setup charges. The second fit had the same decisions and proof counts. Each net changed by less than one heartbeat. These are simulations before dispatch. On 770 training requests Joint chose 539 direct attempts, 133 expansions and 98 lemma uses. It paid for 44 definition searches and 25 lemmas, including 13 files where it paid for both. Lookup found a name in 34 of those 44 files. On validation, Joint paid 11 lookup fees and five proof fees on 120 requests.

How much do the two resources overlap? On training data, among new proofs over Direct, **66 came only from expansion, 23 only from Buy and 12 from either**. With full information and a separate decision per request, adding lemma use to Direct was worth 34,974 in total. Adding it when expansion was already available was worth 23,648. Both fees were strictly necessary for the maximum on just `Data/Finset/Erase` and `Algebra/FreeAbelianGroup/Finsupp`. Joint's fitted decisions can incur both charges more often because they cannot condition on the actual file and request.

Validation illustrates how a choice can be valuable even when it rarely adds a new proof. The pure lookup rule lost two proofs in `Data/Nat/PrimeFin`, lines 65 and 66. Both have signal 7. Buy and Direct kept them. Line 78, with signal 6, needed expansion. Joint made these three choices correctly. Expanding on both signals triggers a [rewriting loop](LOGICAL_ACQUISITION.md#-also-failing-on-master) on six requests. Avoiding the loop explains part of the value of the wider menu.

The two ways to price an extra choice answer different questions. Allow one action for each signal, give two requests the **same** signal, and suppose Direct solves only the second, Expand only the first, and Buy both. Give each resource a setup fee of one raw heartbeat and all attempts equal costs. A prover allowed to target individual requests can take Expand then Direct. Adding Buy contributes zero. A policy constrained by the signal must repeat its action. Adding Buy now earns a whole extra proof less one fee. [The tests](../examples/test_alternative_policy.py) check this distinction. The difference of two full-information optima need not bound the difference between two restricted optima.

### Did automatic lookup find the dynamical definition?

Yes. In a [separate live demonstration](../examples/alternative_demo.py), the original motivating file had four requests. Direct proved none. The finder returned `Dynamics.dynEntourage` for 72.013. Joint and Lookup expanded it on lines 59 and 62, then used Direct on 66 and 79. Both gained about **1,483** after dispatch and proved the first two statements. Always expanding earned 1,027. Always buying the supplied proof solved the same two statements but lost 766. The purchase-only fit never activated on this file. We selected this example because of the earlier result. It is a check of retrieval and accounting.

One edge case in the protocol deserves mention. The search over the whole proposition for the inequality at `Algebra/Order/Kleene` line 172 is broader than the left-side search described in the initial plan. It retrieved no eligible name. The measured code and both fits retain this behavior.

## Which extra proofs required a purchase?

The first thing to check is what each command could do on its own. For each request keep Direct and [Pass](LOGICAL_ACQUISITION.md#the-broad-offer) available. Pass adds an unaided `simp_all` attempt. On the earlier four panels it solved no requests beyond Direct. Among the remaining requests count those that Expand solves alone, Buy solves alone, or both solve. Count whether a proof actually cites the new declaration separately.

| Earlier panel | Requests | Direct or Pass | Only Expand | Either | Only Buy | Of these, cite lemma | Only Buy found by Joint |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Screened | 436 | 41 | 29 | 3 | 11 | 10 | 4 |
| First | 228 | 44 | 14 | 4 | 6 | 3 | 2 |
| Reserve | 87 | 20 | 3 | 3 | 1 | 1 | 1 |
| Second | 180 | 38 | 14 | 1 | 0 | 0 | 0 |

**Four of the 18 successes unique to the Buy command did not cite the lemma**. These were `Probability/ProbabilityMassFunction/Monad` line 118, `Data/Pi/Interval` line 41 and `Order/SuccPred/Fin` lines 42 and 47. Adding a rule can change the course of simplification without surviving into the accepted proof. Conversely, a citation is evidence of use in this particular proof. On `Analysis/Normed/Lp/lpSpace` line 84 the only second-panel Buy addition cited the helper. Lookup found `Memℓp` and also proved line 84, plus line 90. These comparisons are relative to the specified search plans. They cannot establish mathematical necessity.

### How much of the opportunity survives?

Give a hypothetical prover every command result in advance. It pays both fees if it uses both resources. The columns below give the value of adding Buy to Direct, then the **additional** value of Buy when expansion is already available. The next column repeats that last calculation with zero benefit from changing work on a request whose outcome matches Direct. The final column counts files where paying both fees strictly improves on either resource alone with the measured work.

| Earlier panel | Buy over Direct | Buy after expansion | After matching costs on identical outcomes | Both required |
| --- | ---: | ---: | ---: | ---: |
| Screened | +13,352 | +9,206 | +8,931 | 1 |
| First | +11,776 | +8,491 | +8,491 | 0 |
| Reserve | +5,043 | +877 | +729 | 0 |
| Second | +1,453 | +88 | 0 | 1 |

The last 88 on the second panel came from `Data/PNat/Interval` (+23) and `Data/Nat/Hyperoperation` (+65). It disappeared after equalizing work. The latter file and `Probability/ProbabilityMassFunction/Constructions` on the screened panel were the only two where both resources were strictly necessary for the highest return. On reserve, the remaining proof at `Computability/Primrec/Basic` line 195 earned 729 after setup. Both a precise price and the alternative action matter if we want to explain what was acquired.

### Could the trained policy find the profitable cases?

The first measurement gives these totals over Direct **before dispatch**, at 1,000 configured heartbeats per proof. All policies pay for lookup and setup. The last column is the best rule in hindsight with one action per signal for that panel, a tighter comparison than assigning a different command to every request.

| Panel | Joint additions / losses | Joint | Lookup | Purchase | Replace | Best rule |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Screened | 9 / 0 | −1,380 | −4,794 | +249 | −12,273 | +2,754 |
| First | 13 / 0 | +2,894 | +2,748 | −3,357 | +87 | +13,835 |
| Reserve | 6 / 0 | −43,992 | +4,516 | −51,522 | −1,883 | +6,709 |
| Second | 6 / 0 | +2,600 | +4,322 | −2,254 | −323 | +4,909 |

The definitions, decisions and proof outcomes repeated. Each of the four reported plans on each of these panels moved by less than half a configured heartbeat between measurements.

**Joint added proofs on every panel, yet earned less than Direct on two.** The screened gain of 249 for Purchase uses three-command medians before routing. The [original live Shared estimate](LOGICAL_ACQUISITION.md#which-requests-should-see-the-lemma) includes dispatch and comes from a different rotation. On reserve, the Buy attempt on `Topology/Compactness/CountablyCompact` cost Joint 47,013 relative to Direct without solving an extra goal. Omitting that single file changes the sign. This is why we also tested [one rule against all four panels](LOGICAL_ROBUSTNESS.md#what-did-randomization-buy).

## Did the trained choice work on fresh files?

**Keep Direct.** Joint solved four more of the 84 goals, lost none, and spent about 6,999 more configured heartbeats. At the agreed reward of 1,000 per proof it lost about 2,999. It beat the rule trained only for lookup but trailed the purchase-only rule by 2,451. Both passes gave the same result on every proof, decision, retrieved name and citation.

These are the **live** totals on 32 files. Each plan pays its own search bill, including failed commands, and all applicable setup and decision fees. The range takes the least and most favorable costs independently on each file across the measured rotations and spans both repetitions. It measures sensitivity to order. It has no confidence level. The baseline compared with itself is defined to be zero.

| Plan | Proved | Extra over Direct | First net | Repeat net | Rotation range |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct | 14 | 0 | 0 | 0 | 0 |
| Pass | 14 | 0 | −4,494 | −4,494 | −4,505 to −4,490 |
| Buy | 18 | 4 | −7,970 | −7,970 | −7,988 to −7,966 |
| Rescue | 18 | 4 | −15,433 | −15,433 | −15,435 to −15,429 |
| Expand | 22 | 8 | −6,468 | −6,468 | −6,742 to −6,464 |
| Joint | 18 | 4 | −2,999 | −2,999 | −3,014 to −2,995 |
| Lookup | 18 | 4 | −3,842 | −3,842 | −3,846 to −3,839 |
| Purchase | 15 | 1 | −548 | −548 | −552 to −544 |
| Replace | 19 | 5 | −3,110 | −3,110 | −3,113 to −3,106 |
| Shared | 15 | 1 | −548 | −548 | −551 to −544 |

Joint chose Direct on 54 requests, Expand on 20 and Buy on 10. It paid for ten lookups, of which seven returned a definition, and purchased five lemmas. No file incurred both charges. The first pass spent 452 on lookup, 650 on lemma setup and 16 on choosing actions. **None of the accepted Joint proofs cited a purchased lemma.** The four additions all came through Expand. Lookup recovered exactly the same proofs. Its higher cost came from other attempts.

Removing any single top-level directory left Joint behind Direct on both passes. The closest case was dropping `Data`, leaving losses of 39.8 and 39.6. Equal weighting of the twelve directories gave a loss of about 62 per file. Joint beat Lookup under 11 of the 12 deletions and beat Purchase under only one. The rule failed its [deployment criterion](#design-before-testing) on both the fixed comparison and the purchase comparison.

Repricing the recorded attempts leaves a narrow interval where Joint would beat every fixed plan and both single-resource fits in both passes. It must beat Purchase above 1,816.942 and Expand below 1,867.36975. But Replace already beats Joint above 1,110.973 in the first pass. **No proof price makes Joint beat both Direct and Replace** in that pass. This calculation concerns repricing, without retraining.

A [separate comparison](LOGICAL_ROBUSTNESS.md#does-the-gain-survive-a-real-decision) asks whether drawing one rule privately at the start of each file changes the result. It distinguishes expected value from what happened on the recorded draws.

### Which proofs did each method add?

Every plan retained all 14 Direct proofs. There were ten further successes across the available actions. Pass added none. Rescue and Buy reached the same four. The two training passes chose identical Purchase and Shared tables. The table lists all ten goals by file and source line at the pinned Mathlib revision.

| File | Line | Successful resource | Cited on Buy | Learned or matched policies that got it |
| --- | ---: | --- | --- | --- |
| `Data/List/TakeWhile` | 96 | Buy | Yes | None |
| `Data/Finsupp/NeLocus` | 47 | Buy | Yes | Purchase, Shared |
| `Data/Finsupp/NeLocus` | 69 | Expand | — | Joint, Lookup, Replace |
| `Algebra/Polynomial/SumIteratedDerivative` | 81 | Both | Yes | Joint, Lookup, Replace |
| `Analysis/ODE/PicardLindelof` | 111 | Both | No | Joint, Lookup, Replace |
| `Combinatorics/Additive/Energy` | 103 | Expand | — | Joint, Lookup, Replace |
| `Combinatorics/Enumerative/Catalan/Basic` | 61, 70 | Expand | — | None |
| `Topology/MetricSpace/Congruence` | 102 | Expand | — | None |
| `Topology/MetricSpace/Congruence` | 120 | Expand | — | Replace |

The supplied `takeWhile` lemma composes two filters on an initial segment. It proves idempotence when the two predicates coincide. The finder had no eligible local definition and spent 30.486 to find that out. On the Picard iteration, simplifying the integral from the initial time to itself sufficed once lookup found `ODE.picard`. The accepted Buy proof there did not cite the helper.

With full hindsight on individual commands the two Buy-only successes account for **all** of the 1,727.601 that lemma access adds to lookup. Idempotence contributed 787.200 and nonmembership 940.401. The best value over Direct grew from 6,725.900 to 8,453.501. In contrast, constraining decisions to one action per signal reduced the best hindsight value to 3,028.588, just 575.455 above the best such lookup rule. The measured Joint fit lost 2,982.778 in this same comparison before dispatch. There is room for better decisions within the original representation as well as room for a better representation.

## Two requests the learner cannot tell apart

The seven anonymous requests in `Data/Finsupp/NeLocus` all have signal **6**. For two finitely supported functions $f,g$, `f.neLocus g` is the finite set where their values differ. The offer is a membership equivalence. Two later questions require opposite actions under this search protocol.

| Line | Request | Successful action | Gain before setup |
| --- | --- | --- | ---: |
| 47 | `a ∉ f.neLocus g ↔ f a = g a` | Buy | +1,026.413 |
| 69 | `f.neLocus 0 = f.support` | Expand | +1,048.791 |

Any deterministic rule on the 16 signals must give them the same answer. Even a randomized rule with the same marginal action probabilities at both requests gets at most one of these two proofs **in expectation**. The chance of solving line 47 is the probability of Buy and the chance of solving 69 is the probability of Expand. Their sum is at most one. Correlating the draws can save fees but cannot fix this missing distinction. This obstruction no longer applies if the policy observes position or history, or can try both routes on one request.

With perfect information, pay 86.012 to establish the lemma and 35.263 to look up `Finsupp.neLocus`. Use Direct on the five other requests. This earns 1,953.929 over Direct. Buying on all seven earns just 762.557. Expanding on all seven costs 1,095.689 more than Direct net of its one new proof.

### What distinction helps?

This [diagnostic](../examples/alternative_conflicts.py) was chosen **after seeing the fresh results**. Among 1,905 requests on 363 files there are three files with a collision of this kind, four pairs in all. Within each pair, Direct and Pass fail on both requests, one is solvable only by Buy and the other only by Expand. Every pair shares signal 6.

| File | Buy only | Expand only | Panel |
| --- | ---: | --- | --- |
| `Data/Finset/Erase` | 59 | 74 | Training |
| `Algebra/FreeAbelianGroup/Finsupp` | 111 | 120 and 124 | Training |
| `Data/Finsupp/NeLocus` | 47 | 69 | Third |

Start with two bits already used in the [64-signal vocabulary](LOGICAL_ACQUISITION.md#which-requests-should-see-the-lemma). Is this one of the first two requests? Does the request header contain `↔`? Reading the collisions also suggested a more specific distinction. All three Buy-only requests ask about **nonmembership**. Compare checking for `∉` anywhere with checking for it only in the left part of the conclusion. The latter uses the [existing textual proxy](../examples/activation_policy.py), which skips binders and stops before the first spaced equality or equivalence. It does not parse negation in general.

First allow a separate optimal trigger on each file. The *Individual* column gives every request its own signal. All entries are gains above Direct on the fixed command medians, with fees and before routing.

| File | Original | Early | `↔` | Both bits | Any `∉` | Left `∉` | Individual |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Erase | 4,921 | 5,904 | 4,944 | 5,954 | 4,921 | 5,904 | 5,954 |
| Free abelian group | 2,032 | 3,063 | 3,063 | 3,063 | 3,063 | 3,063 | 3,063 |
| NeLocus | 763 | 851 | 895 | 1,158 | 940 | 940 | 1,954 |

On NeLocus all five refinements distinguish 47 from 69. **Only the two-bit optimum gets both** among those refinements. It buys on 47 and expands on 65, 69 and 74. Using just the nonmembership distinction would group 69 with five other requests on which expansion is expensive. The best policy for that file then leaves all six alone. Separating two profitable requests need not separate either from its costly neighbors.

### Does the distinction help a fitted policy?

Return to the 103 training files and keep Joint fixed except at signal 6. For each refinement learn the action on each part of 6 by maximizing training return. If an unchanged action already activates a resource on a file, its fee in the variable part is zero. Otherwise charge it once. This reduction works even when the changed action happens first, because it preserves the total file bill. The [certificate checker](../examples/AlternativeCertificate.lean) checks the optimum, the tie break and the restricted fits. Across the two repetitions 28 tables were checked in each, including the original optimum and the separate file comparisons.

The following entries are **changes over the original Joint rule**. Feature extraction and dispatch are excluded. The file `conflicts.json` also lists every added and lost proof.

| Split of signal 6 | Train | Validation | Screened | First | Reserve | Second | Third |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Early | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `↔` | +546 | +575 | −227 | −540 | −821 | −164 | +1,852 |
| Both bits | +810 | +625 | +459 | −540 | −277 | −164 | +1,898 |
| Any `∉` | +1,179 | 0 | 0 | 0 | 0 | 0 | +1,204 |
| Left `∉` | +2,059 | 0 | 0 | 0 | 0 | 0 | +1,204 |

The early bit alone did not change either choice. The two bits together switched early equivalences to Buy and later equivalences to Direct. They added `FreeAbelianGroup/Finsupp` line 111 but lost `Data/Multiset/Sum` line 62 on training. Literal `∉` gained two training proofs but lost `Finset/Erase` line 74. Its premise says `a ∉ s`. The goal says `erase s a = s`, where expanding the definition works.

The conclusion check kept that proof and added both missing training proofs. It bought on the two nonmembership cases among 66 training requests with signal 6 and expanded elsewhere on 6. This rule also recovered line 47 without losing line 69. Compared with training the same split while forbidding purchase on signal 6, it gained 940.401 on the third panel. Compared with the original trained Joint, it gained 1,203.723 by also avoiding the wasted expansion. **The only later activation was the very request that suggested this test.** Even with that improvement the resulting third-panel total was −1,779.055 before dispatch. The two-bit version also remained negative at −1,084.966. Neither result justifies changing the deployed rule.

The next test needs new nonmembership conclusions paired with lookalike premises. Freeze the distinction first, include alternative spellings and compare with the cheaper position and relation bits. A result would matter if it pays for reading the feature, keeps the old proofs and improves the whole file's bill on previously unexamined families.

## Reproducing the comparison

Start at the root of the [patched repository](LOGICAL_ACQUISITION.md#running-it) with its pinned Lean and Mathlib dependencies. These commands fit from the [development ledger](../examples/alternative_training.csv), check the optimum and run the four dynamical entourage goals. Use `--family Data/Nat/PrimeFin` on the second command to investigate the two lost validation proofs instead.

```sh
python3 -B examples/alternative_demo.py fit
python3 -B examples/alternative_demo.py run
```

For a [quick numerical replay](../examples/alternative_replay.py) of the training, transfer and [workload comparison](LOGICAL_ROBUSTNESS.md#reproduction), pass the `alternative/requests.csv` file from either measurement. This needs Python 3.10 or newer and no Lean build. It uses fixed command costs before dispatch. For the fully metered results read `alternative/live.csv`.

```sh
python3 -B examples/alternative_replay.py /path/to/replay1/alternative/requests.csv
```

[The complete study](../examples/acquisition_study.py) measures both passes. To compare two saved runs and recheck the Lean certificates against the numerical tables, use

```sh
python3 -B examples/alternative_experiment.py compare /path/to/replay1 /path/to/replay2
```

Each `replay*/alternative` directory contains the following records.

* `manifest.json` and `lock.json` identify the supplied files, code and training inputs. `fit.json` includes both the objective and tie-breaking certificates. `policy.json` gives the five choices in the order Joint, Lookup, Purchase, Replace and Shared. The 16 entries for each use 0 for Direct, 1 for Expand and 2 for Buy.
* `requests.csv` pairs the fixed command outcomes and bills with the decisions. `beyond_direct_pass` is `free` when either unassisted method succeeds. Otherwise it is `expand`, `buy`, `both` or `neither`. `cites_helper` records whether the Buy proof uses the new declaration. A file's two setup prices repeat on each row. Charge each price **at most once per file**. The control columns for Pass and Rescue come from the original four methods.
* `live.csv` counts setup charges in files, activations in requests and retry attempts separately. `work` includes the searches and any applicable setup, lookup and decision charges. Most cost fields in these two CSVs are **raw heartbeats**, so divide by 1,000 for the units in these tables. The suffix of `net_vs_fixed_at_1000` gives the price **per proof**, already in configured units.
* `results.json` includes added and lost proof identities, per-file simulations, within-panel opportunities, every deletion and all price comparisons. `ceilings.json` gives the checked hindsight optima under the 16-signal restriction. `develop`, `earlier`, `controls` and `test` retain the original rotations, costs and proof outcomes. The [collector](../examples/alternative_experiment.py) checks the live proof on every request against the corresponding fixed action.

For the retrospective refinements, `python3 -B examples/alternative_conflicts.py verify /path/to/replay1` rechecks all label splits and aligns every request to its original header. The `certificate` fields in `alternative/conflicts.json` are zero-based indices into `alternative/conflict-cases.json`.
