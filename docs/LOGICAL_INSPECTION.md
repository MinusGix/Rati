# Should the prover check whether a lemma fits?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Original acquisition experiment](LOGICAL_ACQUISITION.md) · [Sharing setup](LOGICAL_ACTIVATION.md#sharing-setup-creates-complementarity)

A prover can examine a theorem's statement before paying to establish it. That examination can be expensive. It has value only if some possible answer changes what the prover will do.

**On 50 new files the trained policy never asked.** The [live experiment](#did-inspection-transfer) found one additional proof at too high a cost. Even in hindsight the measured bit added nothing there at zero price. Perfect selection at the observed fees could have earned 794 configured heartbeats. [Five requests](#why-the-right-match-was-insufficient) explain why recognizing a match can leave the key purchase unresolved.

## The two prices

Use the [original Direct and Buy commands](LOGICAL_ACQUISITION.md#the-broad-offer). A decision to buy sends this request through the assisted search, paying setup if it is the first activation in this file. A skip sends this request through Direct, even if the lemma is already available.

First read a cheap signal $j$, one of [16 combinations of token overlap, relation and length](LOGICAL_ACQUISITION.md#which-requests-should-see-the-lemma). Then decide whether to pay for a binary test. The policy has one action per possible pair $(j,b)$ with $b$ the test result. It sees only $j$ until the test has run. Both possible answers have to work, even if the training sample contains only one of them.

**When the actions agree, skip the test. When they differ, pay for the answer.** [ActivationInspection](../Rati/Bridge/ActivationInspection.lean) proves necessity, sufficiency and optimality of this inspection schedule at every nonnegative price. This applies to a deterministic policy using just those signals. A policy with another observation or memory may know more.

Let $d_j$ total the fees for checking every occurrence of $j$. In the [trigger optimization problem](../Rati/Bridge/Activation.lean), give **each** of the two possible answers an extra $d_j$ of gross gain. Add one virtual block containing just these two signals with setup $2d_j$. Keep the original blocks, their fees and the occurrences of each signal.

| Actions that activate the helper | Extra gross | Virtual setup | Change to value |
| --- | ---: | ---: | ---: |
| Neither | 0 | 0 | 0 |
| Only one | $d_j$ | $2d_j$ | $-d_j$ |
| Both | $2d_j$ | $2d_j$ | 0 |

This prices the decision to ask the question exactly. Every trigger on the cheap signals embeds with unchanged value by using the same action for both answers. The best training value cannot fall. The result covers an extra test that is billed per request. Caching a partly computed answer across a file would change the cost model.

## Can a more valuable proof justify fewer checks?

[ActivationPrice](../Rati/Bridge/ActivationPrice.lean) gives a comparative test. Keep setup and inspection fees fixed. Suppose every signal's gross gain rises or stays the same. This holds for a higher reward per proof if the extra proofs per signal are all nonnegative. The intersection of any old and new optimum remains an old optimum. The union is a new optimum. A signal that drops out must have unchanged gross gain. Ties can still yield two incomparable choices.

For a finite vocabulary there is a **least** optimal trigger under inclusion. It can only grow in this experiment. A signal can move from buying on neither answer, through buying on just one, to buying on both. Only the middle stage requires an inspection. Consequently prices requiring a given check form a single interval, possibly empty. See `requests_interval`. This differs from [refitting a regression with signed weights](LOGICAL_ACTIVATION.md#can-raising-the-reward-for-a-proof-discourage-a-purchase).

The [optimizer](../examples/inspection_policy.py) keeps proof counts separate from extra work. Each trigger is a line in price. Intersect the two lines winning at the ends of an interval. If a third line wins strictly at the crossing, subdivide there. Otherwise the two endpoint winners cover the interval. This yields exact rational breakpoints, including any tie at zero. At a crossing pick the smaller trigger.

The [Lean checker](../examples/InspectionCertificate.lean) reconstructs the virtual blocks from the original counts and charges and checks two cost allocations at every endpoint. The second check multiplies integer values by 33 and subtracts one per selected signal. There are 32 possible signals, so this cannot reverse a strict comparison. The two equalities together certify least optimality. They also check the fitted decisions at 1,000 with inspections charged and with inspections free in training. For the price path from 0 to 5,000 configured heartbeats per proof, the same trigger has to be optimal at both ends of each segment. Affinity then proves optimality throughout. The Lean checker covers the supplied endpoint witnesses. Python separately reconstructs the bills, segments and policy and checks the actual choices against the fit.

## Which distinctions could ever pay?

The trigger experiment spreads one fee over a sequence. For a separate question, fix a single moment of choice. Within one cheap signal, the prover must commit to one of two whole-file plans. The hidden state $i$ is which file arrived. Let $g_i$ be the advantage of buying over the fallback, including the entire bill, and $c_i$ the cost of an additional observation. Both are measured afterward. Only the signal is available when deciding whether to inspect.

**An informative observation can have zero decision value under every prior.** [InspectionChannel](../Rati/Bridge/InspectionChannel.lean) characterizes exactly when the observation could help. It links the prover's two actions to the library's [finite channels](../Rati/Learning/Channel.lean) and [total variation distance](../Rati/Learning/Minimax.lean).

Consider two files with the same cheap signal. Buying earns $v>0$ on file $i$ and loses $u>0$ on file $j$. The observations on those files have distributions $K_i$ and $K_j$. **Some distribution of files makes inspection profitable if and only if at least one such pair satisfies**

$$
\operatorname{TV}(K_i,K_j)>\frac{c_i}{v}+\frac{c_j}{u}.
$$

For an exact binary test the left side is one for different answers and zero for the same answer. Under independent symmetric bit errors of probability $e\le 1/2$ the left side for different answers falls to $1-2e$. Postprocessing the observation alone cannot overcome a failed test at the same charges.

**Why only pairs?** Fix any way of using the answer, even a randomized one. Let $q_i$ be its probability of buying in state $i$. A prover that declines to inspect and buys with one probability $p$ matches or beats it on every file if

* $p\ge q_i-c_i/v$ for every positive gain $v$,
* $p\le q_j+c_j/u$ for every loss of size $u$.

Zero-gain files add no constraints. Either all intervals meet or one lower bound exceeds one upper bound. For a given pair the biggest possible $q_i-q_j$ equals total variation. Buy on those observations more probable on the profitable file. [InspectionValue](../Rati/Bridge/InspectionValue.lean) proves the interval argument and the exact bound on the gain, including the zero and one-sided cases. A different way of using the answer can require a different uninformed coin.

For a violating pair, assign probability $u/(u+v)$ to the profitable file. Buying and declining now tie. The optimal observation earns

$$
\frac{uv\,\operatorname{TV}(K_i,K_j)-u c_i-v c_j}{u+v}.
$$

The maximum over pairs and zero is the **largest possible improvement**, allowing the choice to skip inspection, over all distributions on these files. To see the upper bound, add that maximum as a surcharge in every state. Every pair now fails the strict test. This is `InspectionChannel.margin_iff`. The argument assumes finite state and observation spaces, rational probabilities and charges, and nonnegative inspection costs. It fixes the conditional observation laws and payoffs while changing the prior.

The [numerical audit](../examples/inspection_value.py) asks about **committing to Buy versus Direct**, once, at the first request. It computes the best pair per signal. The [Lean checker](../examples/InspectionPair.lean) checks the two uninformed probabilities after the common surcharge, every opposing pair count, and any attaining prior and error threshold. For one motivating example we also use Pass as the fallback. We then compare with the equal-weight empirical value and replay what a policy learned on training files actually did. Each cheap bin can decline, buy, inspect and buy on yes, or inspect and buy on no, with ties settled in this order. The equal-weight gain in `empirical.gain` is the total across files. Divide by the panel size to obtain a mean per file. This replay prices one inspection but omits the cheap decision. The live per-request experiment has a different action space and charges for the cheap decision too.

## How much could a better test earn?

Suppose a more careful matcher costs twice as much. Even if it could tell the prover exactly which requests deserve the helper, would that justify its fee? This question differs from the [single commitment](#which-distinctions-could-ever-pay). Here the prover can make a new choice on each request, **setup is shared** and we keep the observed mix of files fixed.

Start with a cheap signal. On a given file and request $i$ let $g_i$ be the signed benefit of the assisted command over Direct. For any set $A$ of requests where the prover activates the helper, let $U(A)$ be the sum of those gains less setup once on each file used. A signal is **split** when two requests with that signal get different actions. Let $D(A)$ be the sum, over split signals, of the fees for inspecting **every request** with that signal.

Any test scheduled solely by cheap signal and implemented using that signal and the reply has to inspect at least these requests. [`InspectionOracle.necessary`](../Rati/Bridge/InspectionOracle.lean) proves this. Imagine a bit that directly encodes membership in $A$. Asking for it only on split signals attains the cost. This bit can depend on the future and even on proof outcomes. It is an upper bound on what better matching could deliver, with no presumption that the bit can be predicted.

Let $C$ be the best return of any trigger on just the cheap signals, in hindsight on these files. With positive fees on every request, the break-even multiplier on observed fees is

$$
r_*=\max\left(\{0\}\cup\left\{\frac{U(A)-C}{D(A)}:D(A)>0\right\}\right).
$$

A strict improvement is possible in this ideal model precisely for $0\le r<r_*$. To ask about one **uniform price per call**, replace each observed fee by one and compute the same threshold. The two maximizing sets need not coincide.

### How to check the ceiling

The [optimizer](../examples/inspection_oracle.py) adds two vertices for each cheap signal to a network with one vertex per request and one per file. Choosing any request forces that signal's entrance vertex and its file. Choosing the signal's exit forces all its requests. The edge from entrance to exit charges the full fee for that signal if its requests are split. For a fixed price this gives a minimum cut problem. To find the threshold, start at price zero. While the best return beats $C$, raise the price to the witnessed ratio above. The price increases strictly among finitely many ratios.

The [Lean checker](../examples/OracleCertificate.lean) needs no trust in the flow algorithm. At a proposed price it verifies just two numbers per request.

* Assign nonnegative setup charges $a_i$ summing to at most the fee of each file.
* Assign signed amounts $t_i$ summing to zero within each cheap signal. Within that signal the total of the positive amounts cannot exceed the cost of inspecting the entire signal at that price.

On an unsplit signal the selected transfers sum to zero. On a split signal they cannot exceed the actual fee. Consequently **every assignment** has net return at most $\sum_i\max(0,g_i-a_i-t_i)$. One assignment attaining the bound proves optimality. At a positive break-even price the checker requires both a cheap trigger and a splitting assignment attaining that very same bound. [`above` and `below`](../Rati/Bridge/InspectionOracle.lean) justify every other price. At a threshold of zero, a cheap optimum even with free information suffices.

For the actual structural bit restrict $A$ to be constant on each of the 32 pairs $(j,b)$. At each proposed price use the [virtual blocks](#the-two-prices) and the same ratio update. This gives a second pair of sharp thresholds. The checker reconstructs the signal table from the individual requests, then verifies the two optimal assignments against a common allocation. If only one reply ever occurs at a signal, the optimum can always give the absent reply the same action for free. A positive threshold therefore needs a genuine distinction.

These are exploratory calculations on command and setup medians. They omit dispatch and allow hindsight for both sides of the comparison. They do not cover a cache, a query schedule using ownership or previous answers, or actions that change later requests.

## A structural test in Lean

The [inspector](../examples/InspectionCore.lean) elaborates both anonymous statements in the pre-purchase environment on **every** call. It looks for an instance of the left side of the offered equation or equivalence in the current request, including hypotheses. Quantified variables in the pattern may stand for expressions. Repeated occurrences must agree. Binders inside the pattern cannot be captured. The test compares constants without universe levels and ignores metadata. It does no simplification or definitional reduction. One further check rejects a match if an instance of that left side occurs in the right side of the rule. The bounds apply to the **single bit** that says a match survived this check. The policy sees neither the two flags separately nor how long the test took.

One of the 21 older training offers is a weak inequality, `1 ≤ a∗` in `Algebra/Order/Kleene`. It predates the equation-or-equivalence restriction. The first attempt to measure development costs stopped here. We added a case for an inequality $P$ by treating it as $P \leftrightarrow \mathrm{True}$, with the entire inequality as the pattern, and restarted both measurements from scratch before fitting or testing on new files. [Two regression cases](../examples/InspectionExamples.lean) distinguish matching the proposition from matching just one operand.

This follow-up was designed after observing two [recursion failures](LOGICAL_ACQUISITION.md#-also-failing-on-master). All five affected goals across the projection and compactness files lit up the warning. A forward rewrite creates another occurrence. The warning alone is no proof that `simp` will follow it.

There is also a cost to rejecting a match. The inspector misses all three additional proofs on [nilpotency](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Nilpotent/Defs.lean#L103). The acquired rule talks about equality to `k + 1`. The requests have equality to `1`. Lean can use `k = 0` there. The [executable examples](../examples/InspectionExamples.lean) check the same distinction on a small rule. A literal occurrence, an available instance, actual use in a proof and a profitable purchase are four separate events.

## Design before deployment

Train on the earlier 103 files. Use the 17 previous validation files for diagnosis. They already helped choose the inherited 16-signal vocabulary. Use command medians from the earlier Buy and Direct controls, charge each activated file once, and measure the median cost of three calls to the inspector in the same process at each request. Fit the least trigger twice on separate measurements. Inspect all the earlier test panels for an exploratory replay using the same command accounting. Those simulations omit evaluating the cheap signal and routing.

The [new panel](../examples/inspection_blocks.py) takes the **second** candidate in each of the original [first-offer directory buckets](LOGICAL_ACQUISITION.md#how-unfamiliar-are-the-offers) where one exists. This yielded 70 files with 254 adjacent requests in 16 top-level directories before eligibility checks. Freeze identities and check source availability, statement types and the supplied proof. Never substitute the third file. The proposed files have no reused headers or files and no earlier imports reaching them. All import some development modules. Forty share a bucket with a first-ranked offer that passed eligibility. The original hash order and source syntax still condition this sample.

Of the 70 candidates, **50 files with 180 requests across 15 directories** passed preflight. Sixteen have just one request. Nine offers and seven targets failed type comparisons, three offers required a proof premise and one predicate was unavailable. All 50 files import development modules. Of those, 26 share a directory bucket with an eligible first offer and four more with an eligible reserve offer. None repeat their files or headers. The complete list includes every excluded candidate and reason.

The [live trial](../examples/InspectionBenchmark.lean) charges for everything from reading the signal to finishing the current search, including every failed call. Rotate the original four fixed plans together, then rotate seven policies together. Require every decision, outcome and tracked proof dependency to agree with independent controls. Verify original source types even for missed goals. Keep the 1,000 price in configured heartbeats, retain all attempts at the original command cap and repeat the measurements.

| Policy | What changes |
| --- | --- |
| Shared and Repeated | The earlier cheap triggers with their original training charges. |
| Inspect | Train with the price of inspection. Pay on every split. |
| Free | Train as though inspection cost zero. Still pay on every split at deployment. |
| Eager | Execute Inspect's choices but pay for the test on every request. |
| Matched | Follow Inspect and replace Buy by Pass on its activations. |
| Rule | Always inspect. Use assisted search on exactly the positive test results. |

Require a strictly positive net gain over Direct, the best fixed plan and the original Shared trigger in both measurements before recommending a switch. Report the effect of removing each evaluation group, the range over rotations, the change in proof identities and the price of making the decision. The offer and its proof are supplied. Discovering them is outside this account.

### What if the prover remembers just the warning?

Consider a different observation. The repetition warning depends only on the offer. At the **first** request where Shared would buy, pay to inspect both statements as usual. Retain only the warning. If it fires, keep using Direct for the rest of the file. Otherwise keep following Shared, including at the current request. Do the same with Repeated.

This follow-up uses the known first-offer and reserve failures as motivation. We specified the calculation during development, before fitting the inspection policy and before trying the second-ranked goals. It exposes a different flag from the primary test. It also uses memory. Consequently the [earlier ceiling](#how-much-could-a-better-test-earn) need not apply.

[Simulate](../examples/inspection_oracle.py) both choices on the same command medians. The gain is exactly the negative of the original return on warned files, less the query bills on **all** files that would have bought. The query fee is the measured cost at the first proposed activation in each such file. This charges for the full test even on a clear answer. It leaves dispatch and storing the answer unpriced. We never look ahead to decide whether to check.

## What did training buy?

At the chosen reward of 1,000 configured heartbeats per proof, **Inspect never asks**. On signals 6, 7 and 15 it buys regardless of the answer. On every other signal it declines. This is exactly Shared. Both runs give the same choices.

The effect is easiest to see by pretending checks are free in training, then paying the measured price. The following are training totals from measurement 2 on 770 requests. All amounts here and below are in configured heartbeats, relative to Direct, unless marked otherwise. These command simulations include setup and the stated inspection bill but omit the cheap decision.

| Policy | Checks | Assisted requests | Paid files | Extra proofs | Net before inspection | Inspection | Net |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Repeated | 0 | 98 | 25 | 23 | +13,354 | 0 | +13,354 |
| Shared or Inspect | 0 | 164 | 31 | 25 | +13,540 | 0 | +13,540 |
| Free | 338 | 82 | 26 | 31 | +19,760 | 24,667 | −4,907 |
| Eager | 770 | 164 | 31 | 25 | +13,540 | 61,064 | −47,524 |
| Rule | 770 | 83 | 27 | 31 | +19,669 | 61,064 | −41,395 |

The extra six proofs are real. The 6,220 gained before charging for the test cannot cover 24,667 in fees. Free pays for 338 answers because the answer changes its action on signals 3, 6, 7, 11 and 15. On the 120 validation requests, it adds five proofs over Direct and loses 1,062 after 82 checks. Inspect adds three and earns 901. These totals also explain why simply counting successful matches gives a misleading training target.

### Changing what a proof is worth

The fitted price path has seven intervals in both measurements. These are the lower breakpoints from measurement 2, rounded. At an exact tie use the smaller trigger. Each change adds to the last row. The final interval was checked through 5,000.

| Reward just above | Additional purchases | Signals checked | Extra training proofs |
| ---: | --- | --- | ---: |
| 0 | None | None | 0 |
| 401.156 | All of 7 | None | 8 |
| 429.085 | All of 15 | None | 23 |
| 907.372 | All of 6 | None | 25 |
| 1,261.562 | Positive matches in 3 | 3 | 29 |
| 1,967.997 | All of 14 | 3 | 30 |
| 3,610.038 | Positive matches in 11 | 3 and 11 | 34 |

This path refits purchases as well as the decision to ask. Holding the reward at 1,000 and varying the inspection fee instead answers a different question. On the training ledger the first split could improve on Shared only for a fee below **77.2% of the measured price**, or below about **60 configured heartbeats per call** if all calls have one common price. This comparison allows the best response to the subsidy. The break-even point for the single frozen Free policy is lower.

## Did inspection transfer?

**Keep Direct as the default.** On the 50 second-ranked files, Direct proved 38 of 180 requests. Every plan that used the lemma added exactly one proof, [line 84 of `lpSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/lpSpace.lean#L84). No plan lost a proof. That additional proof was also the only one to cite the helper. It cost too much to obtain across the panel.

| Live plan | Files charged setup | Test calls | Decision work, run 1 | Proofs | Gain over Direct, run 1 | Run 2 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Direct | 0 | 0 | 0 | 38 | 0 | 0 |
| Pass | 0 | 0 | 0 | 38 | −11,392 | −11,392 |
| Buy | 50 | 0 | 0 | 39 | −26,353 | −26,352 |
| Rescue | 44 | 0 | 0 | 39 | −44,514 | −44,514 |
| Shared | 8 | 0 | 37.5 | 39 | −2,291 | −2,291 |
| Repeated | 4 | 0 | 37.5 | 39 | **−1,846** | **−1,846** |
| Inspect | 8 | 0 | 37.5 | 39 | −2,291 | −2,291 |
| Free | 10 | 64 | 5,040.2 | 39 | −9,312 | −9,312 |
| Eager | 8 | 180 | 14,119.5 | 39 | −16,373 | −16,373 |
| Matched | 0 | 0 | 37.5 | 38 | −1,925 | −1,925 |
| Rule | 11 | 180 | 14,082.5 | 39 | −18,373 | −18,374 |

All amounts here are in **configured heartbeats**, including the reward of 1,000 for a proof. Decision work includes paid tests. Gain already deducts all charges. Inspect made exactly the same decisions as Shared. Its run 1 difference from Shared was −0.100, within a rotation range of −8.194 to +7.261. Against Direct the entire range was negative, from −2,298.910 to −2,284.669. Run 2 gave −2,297.906 to −2,284.395. These ranges compare extreme rotations within files. They measure timing sensitivity only.

Removing any one top-level group still left every live policy behind Direct at this price, as did weighting groups equally. Even the most favorable deletion for Inspect, Topology, left a loss of 650. Holding actions fixed, Repeated first beats all four fixed plans **above 2,845.548** per proof in run 1 and 2,845.831 in run 2. Inspect needs more than 3,290.893 and 3,291.174. Removing Analysis removes the only extra proof. No reward works across all deletions.

### Why the right match was insufficient

Rule reported 19 matches among 180 requests. One was the additional proof. The decisive request at `lpSpace` had signal 15 and a positive answer. Its command saved 405.007, added a proof worth 1,000 and required setup of 93.537. In isolation it earned **1,311.470**. Four other requests had exactly the same observed pair.

| Requests with signal 15 and a positive answer | Gross gain | Setup | Net if activated alone as a group |
| --- | ---: | ---: | ---: |
| `Analysis/Normed/Lp/lpSpace` line 84 | +1,405.007 | 93.537 | +1,311.470 |
| `Topology/ContinuousMap/BoundedCompactlySupported` lines 41, 54, 62 | −768.976 | 918.571 | −1,687.547 |
| `GroupTheory/GroupAction/SubMulAction/Closure` line 44 | −60.868 | 79.646 | −140.514 |

The five together lose **516.591 before paying to observe the bit**. The signs of the other opportunities and shared fees matter too. The exact optimization below shows that no combination of these observed pairs earns a positive return here, even with free answers. A different bit that selected only the useful request could pay for all eight checks on signal 15. Those checks cost 517.439, leaving **794.031**.

### How much room was there for improvement?

These are separate **hindsight optima** on each panel, in configured heartbeats over Direct. Choose the best policy *within* each panel, with the same setup fees and command medians. Only the signal may schedule a check. “Perfect” lets each inspected request receive whichever binary answer makes the chosen action optimal for that file and the rest of the panel. The uninspected signals still commit to an action. All fees are charged unless marked free. Cheap dispatch is omitted in these simulations.

| Panel | Cheap | Structural | Structural free | Perfect | Perfect free |
| --- | ---: | ---: | ---: | ---: | ---: |
| Train | 13,540 | 13,540 | 19,760 | 17,738 | 34,974 |
| Validation | 2,452 | 2,452 | 4,069 | 2,509 | 5,464 |
| Screened | 2,648 | 3,846 | 9,247 | 4,671 | 13,352 |
| First | 4,887 | 4,887 | 7,595 | 8,397 | 11,776 |
| Reserve | 3,363 | 3,708 | 4,841 | 3,761 | 5,043 |
| Second | 0 | 0 | 0 | 794 | 1,453 |

The best structural rule at actual prices helps on two of the six panels. It can gain **1,198** on screened files and **346** on reserve files over their own cheap optima. It never helps on second-ranked files. On first offers the same fee could support a substantially better test. On validation even a perfect test can add only 57 at the measured fee.

| Break-even limit | Structural fee multiplier | Structural flat price | Perfect fee multiplier | Perfect flat price |
| --- | ---: | ---: | ---: | ---: |
| Train | 0.772 | 59.961 | 1.776 | 88.654 |
| Validation | 0.608 | 36.293 | 1.101 | 88.153 |
| Screened | 1.476 | 112.665 | 1.531 | 114.350 |
| First | 0.858 | 48.204 | 2.329 | 130.874 |
| Reserve | 2.045 | 72.952 | 2.205 | 72.995 |
| Second | 0 | 0 | 2.535 | 163.934 |

A positive limit means a strict improvement over Cheap is possible **below** the unrounded limit. A zero here means no improvement even with a full subsidy. The multiplier rescales each observed fee. The flat price replaces every fee by the same number of configured heartbeats. These are alternative assumptions. Both tables use measurement 1. The second measurement gave the same strict comparisons, with every multiplier within 0.001. [Lean checks](../examples/OracleCertificate.lean) the allocations and attaining decisions.

### Did any earlier workload justify the trained checks?

With the same component accounting, the trained Free policy gained 9, 9, 4 and 1 proofs on screened, first, reserve and second files. No proof was lost. After inspection bills of 11,986, 9,516, 3,512 and 5,003, it lost **5,005, 6,064, 21 and 9,274** respectively against Direct. Its near break-even reserve performance still falls short. The separate live measurements above include decision overhead. Choosing a policy in hindsight on the new workload can overstate the value of the available bit to a learner.

The [cached warning](#what-if-the-prover-remembers-just-the-warning) had a different effect. The following costs include a complete inspection at the first intended activation and free storage. Repeated follows the same convention. No veto changed the set of solved requests in these simulations.

| Panel | Shared checks | Warnings | Avoided loss | Shared fees | Shared before → after | Repeated before → after |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Train | 31 | 0 | 0 | 1,799 | +13,540 → +11,741 | +13,355 → +11,941 |
| Validation | 5 | 0 | 0 | 213 | +901 → +688 | +1,200 → +993 |
| Screened | 12 | 0 | 0 | 771 | +249 → −521 | +1,386 → +748 |
| First | 15 | 1 | 5,347 | 1,275 | −3,357 → +716 | −1,822 → +2,534 |
| Reserve | 11 | 2 | 47,325 | 585 | −51,522 → −4,782 | −50,629 → −3,746 |
| Second | 8 | 1 | 229 | 668 | −2,253 → −2,693 | −1,808 → −1,916 |

The warning prevents the costly recursion on `MStructure` and `CountablyCompact`. Those cases motivated the simulation. On the later second-ranked sample it flagged `Analysis/InnerProductSpace/Affine`, saving less than the combined cost of checking. The table therefore gives a reason to investigate a **cheap warning computed once per offer**. It gives no evidence of a universal gain from the measured check.

### Can two files justify buying a distinction?

Consider the separate first-request decision to commit to Buy or Direct for the **whole file**. The table counts pairs with opposite signs at the same cheap signal, pairs with different answers, and those that pass the strict cost test. The last three columns use equal file weights and show total gains over the panel, in configured heartbeats. “Hindsight lift” is the best optional policy minus the best cheap one on that panel. The final two columns are the two policies fitted once on training, both relative to Direct.

| Panel | Opposed | Separated | Affordable | Hindsight lift | Fitted cheap | Fitted optional |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Train | 99 | 54 | 50 | 9,612 | +12,174 | +21,786 |
| Validation | 7 | 4 | 3 | 1,310 | +900 | +302 |
| Screened | 55 | 27 | 25 | 4,897 | −5,835 | −718 |
| First | 49 | 35 | 13 | 0 | −6,903 | −5,325 |
| Reserve | 13 | 7 | 4 | 356 | −51,343 | −46,984 |
| Second | 4 | 1 | 1 | 0 | −5,785 | −7,541 |

For the motivating pair at signal 7, Buy gains **484.357** in `Computability/Primrec/Basic` and loses **47,013.395** in `Topology/Compactness/CountablyCompact` versus Direct. A first inspection costs 31.298 and 42.959 respectively and separates them. At the prior making the two plans tie, about 98.98% on the profitable file, the information is worth **448.001 per file after fees**. The threshold for independent symmetric answer errors is about 46.72%. Against Pass the corresponding value is 648.768 and the limit is about 47.69%. These priors deliberately balance the stakes. Even when an affordable pair exists, more observations can have zero value at the actual file frequencies. On the second-ranked files both fitted commitments add the same single proof.

Lean checked the 65 occupied signal cells and the two motivating comparisons in each measurement. The second run gave the same counts and signs. The archive keeps the exact rational witnesses, the earlier analysis plans and both original inspection locks. Fixing two references to a reused variable in the final aggregate report left the development fits, choices and inspection outputs byte-identical.

## Reproducing the experiment

Use the same checkout as the [acquisition demo](LOGICAL_ACQUISITION.md#running-it). From the repository root, train from the compact measurement 1 ledger, check the optimality certificates and optionally replay one validation file.

```sh
python3 -B examples/inspection_demo.py fit
python3 -B examples/inspection_demo.py run --family Data/Nat/PrimeFin
python3 -B examples/inspection_oracle.py demo
```

The third command computes the best cheap trigger and the ceiling for an ideal test on the development files. It checks the two price thresholds with Lean. The [compact ledger](../examples/inspection_training.csv) has one row per development file. The five list columns follow source order. `fees` contains the cost of each structural test. `proofs` and `work` are Buy minus Direct before setup. `uses` records whether the paid declaration occurs in the assisted proof. The demo reconstructs all cheap signals from the source. Run `python3 -B examples/inspection_demo.py check /path/to/replay1` to check the ledger and recover the fit from the complete logs.

The [full driver](../examples/acquisition_study.py) includes both measurements. See [inspection_experiment.py](../examples/inspection_experiment.py) for the individual phases. Each `replay*/inspection` directory contains the following.

* `fit.json` records the price intervals, certificates and training decisions. `observe` contains the three diagnostic calls at each development position. `earlier` contains the same calls on the three previous deployment panels.
* `controls` and `test` record the four fixed and seven live plans on the new files. Work and rewards in the JSON reports are in **raw heartbeats**. Divide by 1,000 for the units used here. The price coordinates of the fitted segments are already in configured heartbeats per proof.
* `results.json` gives live comparisons, group exclusions, simulated returns and information values. `opposed.json` carries the numerical evidence for the value bound. Within each signal, `best` is a rational upper bound in raw units per file. `witness`, when present, uses zero-based indices into `offers`. The threshold `noise_below` refers to that pair under independent symmetric bit errors. A different pair may be best at higher noise.
* `decisions.csv` gives the counterfactual return of Inspect on every request, including the original three panels. `fee_if_checked` is the measured cost of asking whether or not the policy asked. `inspection` charges that amount only when asked. `setup_if_paid` repeats the file fee at each position. `setup` charges it just once, on the first activation. `balance` restarts at each new file. These simulated rows use medians for each component and exclude cheap dispatch. The live ledger is authoritative for deployment costs.
* `oracle.json` contains the best hindsight returns on the cheap signal, with the paid structural bit, with a perfect answer at measured cost and with a perfect answer for free. `multiplier.at` is dimensionless. `per_call.at` is in raw heartbeats per inspection. `oracle-cases.json` contains the allocations and attaining request sets, indexed from zero in panel order. The checker multiplies through by the denominator of each rational price. The separate `warning` replay in `oracle.json` records each first intended activation and the benefit of vetoing later uses, net of the query fee. `break_even` gives the nonnegative fee multiplier for indifference if there is one and at least one charge.
