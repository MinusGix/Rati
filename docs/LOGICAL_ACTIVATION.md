# Which facts about future demand justify buying a lemma?

[Experiment and results](LOGICAL_ACQUISITION.md) · [Paid inspection](LOGICAL_INSPECTION.md) · [Research tree](LOGICAL_INDUCTION_TREE.md) · [Adaptive critics](LOGICAL_INDUCTION_FRONTIERS.md#b1-choice-from-the-past)

A prover knows how to check a lemma once, then reuse it in many proofs. How much of the future must it predict? The answer changes with the decision. A fixed trigger only needs to know which kinds of requests occur together, their gross gains and the fees. A buyer that remembers earlier requests can also exploit their order. A market can check the consistency of these values without knowing which workload will arrive.

## What the guarantees cover

### Sharing setup creates complementarity

Take a finite set of signal values. An activation set $T$ chooses the paid route on a request exactly when its signal belongs to $T$. Let $p_s$ be total signed gain before setup from all requests with signal $s$. Block $b$ contains a set of signals $S_b$ and charges $c_b$ once on first use. The [aggregation theorem](../Rati/Bridge/Activation.lean) derives the objective

$$
F(T)=\sum_{s \in T}p_s - \sum_{b \;:\; T\cap S_b\ne\varnothing} c_b .
$$

All quantities can already include the probability of the block. Repeated requests contribute repeatedly to the first sum. Repeating a signal leaves the second sum unchanged. This uses a fixed stream of questions with the same two potential proof outcomes and costs at a position whichever other questions triggered a purchase. Independent command states permit testing that assumption for outcomes. For work we check the difference between replay and live measurement.

In the [two-signal example](../examples/Activation.lean) each signal earns 2 when present. Each occurs in half the blocks for an expected gain of 1 before setup. An activated block costs 3. Either signal alone loses ½. If the signals are always together, activating both earns ½. If they occur apart, activating both loses 1 and passing is optimal. **Identical single-signal gains and frequencies call for different purchases.** The theorem `complementarity` identifies the exact missing quantity. For two trigger sets $T,U$, the difference $F(T\cup U)+F(T\cap U)-F(T)-F(U)$ is the sum of the fees for blocks reached by both sets but missed by their intersection.

The [optimizer](../examples/activation_policy.py) solves a finite minimum cut. Send positive gain from a source to each signal, connect signals to incident blocks with capacity greater than the sum of positive gains, and send the block fees to a sink. Choose the signals reachable from the source after maximizing flow. Zero or negative gross gain can always be skipped.

A separate [Lean program](../examples/ActivationCertificate.lean) checks an allocation of setup fees. Nonnegative $x_{bs}$ may be assigned only to signals present in block $b$, with $\sum_s x_{bs}\le c_b$. Every trigger has value at most

$$
\sum_s \max\left(0,p_s-\sum_b x_{bs}\right).
$$

`check_sound` proves equality certifies a global optimum over **all subsets** of the vocabulary. `check_complete` proves that every optimum has such a certificate for nonnegative fees over finite rational tables. The executable evaluates this proved checker. The bridge does not assume that the Python solver is correct. Ledger reconstruction, the measurement clock and the link between a Lean receipt and the input table still need independent checks.

The four vocabularies have 1, 4, 16 and 64 bins. After leading binders, take the text before a literal spaced equality or biconditional. Count distinct ASCII words of at least two letters or underscores, and individual operator symbols from a fixed list. Four cases distinguish an empty list of tokens, no match, a partial match and a complete match in the request. The 16-bin vocabulary adds two bits for a biconditional in the offer and a request longer than the offer. The 64-bin vocabulary adds two bits for the first two positions and a biconditional in the request. The [Lean controller](../examples/ActivationBenchmark.lean) computes the signal afresh. The counts approximate syntactic applicability. They cannot decide whether rewriting will work.

### What if the fit never sees a signal?

Fix the trained set $T$ of signals. Let $U$ be additional signals, disjoint from $T$, which the development workload never exercises. Adding any subset $C\subseteq U$ to $T$ makes exactly the same decisions on that workload. All charges and gross gains in the trigger objective agree, even after changing the weights of the observed blocks. A choice among such extensions is an assumption about a different workload.

On a new workload, cancel the charges already incurred by $T$. Give each file residual setup cost zero if it meets $T$, otherwise its original cost. The change in return from adding $C$ equals the value of $C$ alone with those residual fees. [ActivationSupport](../Rati/Bridge/ActivationSupport.lean) shows how to tell if **every extension still has the same value** when fees are nonnegative.

1. Each additional signal on its own must break even at the residual fees.
2. No two distinct additional signals may share a strictly positive residual fee.

Both are necessary. A shared fee is saved once when two extensions are combined, so two individually neutral signals sharing it make a profitable pair. They also suffice. If no residual fee can be shared, the value of every extension is the sum of the individual increments. This is a test for **constancy**. It does not recover arbitrary prices from pairs. Different decisions can have equal value on the new workload. See the [four tied optima](LOGICAL_ACQUISITION.md#four-training-optima).

### A minimal record for all trigger prices

The optimization starts from one row per proof file. Which distinctions between files are necessary? Let $S$ be the vocabulary. Group fees by **exactly** the set $M$ of signals that occur together. A sufficient record has just one signed number per nonempty set.

* For $\{s\}$ keep the gross gain $p_s$ minus all fees on blocks where only $s$ appears.
* For every larger $M$ keep the negative sum of the fees of blocks with precisely that set.
* An empty block can never be activated.

Write these numbers as $w(M)$ and set $w(\varnothing)=0$. Start from the trigger that always buys and drop a set $T$ of signals. The difference is

$$
F(S)-F(S\setminus T)=\sum_{M\subseteq T} w(M).
$$

Dropping $T$ loses all its gross gains but saves setup only on files covered entirely by $T$. Subtracting the entries already recovered on smaller sets determines $w(T)$. Thus [`same_iff` and `sufficient_iff`](../Rati/Bridge/ActivationRecord.lean) show the record is necessary for answering **all** trigger queries, even if the original files and weights are completely different. The signed entry for a singleton can hide how much was earned and how much was spent. This is a statement about information, with no claim of a compact encoding in the worst case.

The inverse characterization `representable_iff` is exact. A proposed table is achievable with arbitrary signed gross gains and nonnegative fees iff it vanishes at the empty trigger and all recovered entries for sets of size at least two are nonpositive. One block per set suffices to build such a population.

**Knowing every pair can still leave the best purchase undecided.** In [this example](../examples/ActivationRecord.lean) each of three signals has gross gain 7 and each file costs 6. Compare four files containing the empty set and the three pairs with four files containing the three singletons and the full set. Every signal occurs twice and every pair once. The prices agree on every singleton (−5) and every pair (−4). Buying on all three earns 3 in the first population and loses 3 in the second. The unique optima are all three and none.

### What if we need just one more decision?

Let $T$ be an existing set of triggers. A new signal $x$ has gross gain $g$ and would incur setup $A$ by itself. The files that $T$ reaches already account for $K$ in setup out of a total $M$. Then

$$
g-\min(A,M-K)\ \le\ F(T\cup\{x\})-F(T)\ \le\ g-\max(0,A-K).
$$

At most $M-K$ of the fee can fall on uncovered files. At least $A-K$ must fall there if $A>K$. [`sharp`](../Rati/Bridge/ActivationMarginal.lean) proves every rational value in this interval is achievable if a file can be split into two weighted copies and we vary only the occurrence of $x$ between them. Every other incidence and every trigger price excluding $x$ stays fixed. The result allows any such split of fee mass. Indivisible files or known dependencies between signals can narrow the interval.

Apply this to the [pilot data](../examples/activation_overlap.py). Signal 6 is a partial match to a biconditional with a short request. Signals 7 and 15 are complete matches of either length. With this vocabulary a file cannot mix equality and biconditional signals. Restrict to the biconditional files and start with $T=\{7,15\}$. Each of those two is already profitable by itself.

| Setup or gain in configured heartbeats | Pilot |
| --- | ---: |
| Total setup $M$ | 3,184.465 |
| Setup on 7 alone and 15 alone | 1,830.735 and 1,582.733 |
| Setup shared by 7 and 15 | 988.465 |
| Covered setup $K$ | 2,425.003 |
| Gross gain $g$ on 6 | 944.479 |
| Setup $A$ on 6 alone | 2,172.918 |
| Extra value of adding 6 | **185.017 to 944.479** |

The realized margin is the lower endpoint. [`strict_iff`](../examples/ActivationMarginal.lean) proves that **one additional price**, the overlap between 7 and 15, guarantees a strict gain for every admissible placement of 6 exactly when it is below 1,173.482. More overlap between the two existing signals leaves more fees uncovered, which makes the third signal riskier.

To test the need for this price, move 200 of fee mass out of each of $\{6,7,14\}$ and $\{6,14,15\}$ and into each of $\{6,14\}$ and $\{6,7,14,15\}$. All four sets occur in training. Every individual fee and every pair price **except** that for 7 and 15 stays fixed. The new overlap is 1,188.465, the realized gain becomes −14.983 and the optimizer drops 6. This is a change to the abstract fee table at fixed gross gains. It illustrates a distinction that changes the decision without asserting those alternative fees were measured on real proofs.

In validation the original pair already covers the entire sector. Adding 6 costs no further setup, but the gross gain itself is −299.512. Even a perfect forecast of co-occurrence would leave that change in the value of using the rule to explain.

### What is a lemma worth after this request?

Fix the stream of signals independently of the proof choices. At a given history add up the gains $G$ over Direct on the current request and the one-time fees $C$ across the training blocks that got here. Use consistent weights at every step. Among those blocks, some end here, others have a next request. Let $p$ and $u$ be the summed optimal future values with the helper already owned and still unowned. The [backward pass](../Rati/Bridge/AcquisitionOption.lean) computes both values at this history.

$$
P=p+\max(G,0), \qquad U=\max(u,G-C+p).
$$

The [policy](../examples/OptionPolicy.lean) buys exactly when $G+(p-u)>C$ and reuses exactly when $G>0$. It skips ties. Dividing all of these totals by the mass at this history gives the same test in conditional expectations. Waiting retains the option to buy later. That is why the credit is **the difference** between the two future values.

`Forest.optimal` proves optimality against every plan that sees this history and the ownership bit. The sum of the fees of continuing blocks cannot exceed $C$. Induction gives

$$
0 \le P-U=\min(C,\max(G,0)+p-u)\le C.
$$

The equality alone needs less. [`Request.capped_iff`](../Rati/Bridge/AcquisitionOption.lean) identifies the exact local condition $G\ge 0$ or $p-u\le C$. [Two small examples](../examples/AcquisitionOption.lean) separate the optimizer from buying myopically and from every static set of triggers. The [Lean checker](../examples/OptionCertificate.lean) rebuilds the history tree from every training path, recomputes the optimum and checks both actions at every history. Neither the theorem nor this checker accounts for changing the future stream by proving a goal, or for learning the correct distribution from a small sample. Fitting uses command work and setup. Deployment also pays for policy decisions.

**A counterintuitive pilot purchase.** The pilot's 103 training blocks give 433 distinct histories. Just one unowned decision changes when the future credit is added. On the first `Order/SymmDiff` request the helper `a ∆ a = ⊥` costs 70.054 configured heartbeats. The paid proof attempt saves 28.500 now. Owning the lemma is worth 54.791 more on the next two requests. The remaining five calls have negative gains and the policy skips them. The predicted margin is 13.237 and an independent four-way run saves 13.136 over Myopic.

**Both plans fail on all three of those requests.** A positive return can mean failing faster. We therefore [split search costs](../examples/purchase_diagnostics.py) by whether both plans succeeded, both failed or exactly one proved the statement. The breakdown follows the central whole-block rotations, including associated setup and retry work. With even counts each central rotation gets half weight. We report the effect of equalizing attempt costs on shared failures separately, leaving the purchase fee, decision work and the rest of the bill in place. This is an accounting check on fixed decisions.

The full-history policy takes 98 paid attempts in training. In validation 56 of 120 requests have a history outside the tree. The policy and Myopic make identical choices on all 120. The 13.237 gain alone is weak evidence for anticipating future demand.

### What if we give only partial credit for later use?

An apparent remedy for overvaluing future demand is to discount it. Freeze the fitted continuation values. Replace $p-u$ by $a(p-u)$ at every unowned history for one fraction $0\le a\le1$. Keep every reuse decision fixed. Myopic has $a=0$ and Option has $a=1$. This experiment holds the future values fixed throughout. Re-solving a new planning problem with time discounts could change them.

[`Forest.scaled_eq_iff`](../Rati/Bridge/AcquisitionCredit.lean) characterizes equality of the **entire plans**, including histories that the chosen plan never reaches. For each history satisfying $G\le C<G+p-u$, record the cut

$$
x=\frac{C-G}{p-u}.
$$

Every cut lies in $[0,1)$. At that history the policy buys for $a>x$. Two fractions give exactly the same plan if and only if the same cuts lie strictly below them. In particular, if all the cuts coincide, **there is no intermediate strategy**. With no cuts the two endpoints already agree. This result concerns the fitted history tree. To carry equality to new files, use the same fallback from identical ownership states when a prefix has never appeared in training.

[In both fits](LOGICAL_ACQUISITION.md#what-did-the-early-purchases-earn) only the first request in `Order/SymmDiff` supported a switch. All of the other 432 learned decisions stayed fixed throughout the sweep.

### When does the first action really depend on later demand?

Separate committing to a plan for the entire file from **deciding on just the first request**. Suppose the next requests will be a prefix of a particular list. The buyer sees the same offer and first request in every case. To isolate what it must already know, grant it the remaining list in full immediately after it acts, including the endpoint and the gains. It may skip uses and buy later at the same one-time fee $c\ge 0$.

Let $g$ be the gain on this request before setup and $F$ the sum of the positive gains on the realized tail. By [backward induction](../Rati/Bridge/AcquisitionHorizon.lean) the best future values are $F$ with the lemma and $\max(0,F-c)$ without it. Thus the advantage of buying **now** is

$$
g-c+F-\max(0,F-c)=g-\max(0,c-F).
$$

This increases weakly as later requests are added. The optimal first action can reverse strictly **exactly when** $0<g<c$ and $g+F_{\rm full}>c$. A use that is already expensive before setup can wait. A use that already repays the full fee needs no later justification. Between those two cases, observing the horizon in time can matter.

What does this uncertainty cost? Let $a$ and $b$ be the smallest and largest possible advantages of buying. Set $u=\max(0,-a)$ and $v=\max(0,b)$. A buyer acting with probability $p$ has worst expected regret $\max(pu,(1-p)v)$. Choosing $p=v/(u+v)$ attains the minimum $uv/(u+v)$, taking zero in the all-tie case. A fixed lottery assigning probability $v/(u+v)$ to the lower endpoint and the rest to the upper endpoint witnesses the lower bound, independently of the buyer's coin. The two endpoints here are the shortest and longest admissible streams. For a **commitment** to always use the lemma the same interval theorem applies, but an intermediate prefix can instead be extremal.

The lower bound also applies when the buyer gets less information later. Attaining it uses the stipulated revelation after the first move. This is a per-file statement conditional on a fixed list of possible payoffs and an unknown stopping point. It is neither an estimate of how real streams end nor an assumption that the fitted buyer already knows the gains. See the [prefix diagnostic](LOGICAL_ACQUISITION.md#can-the-prover-wait).

### What if the horizon stays hidden?

The previous comparison gives away the rest of the file after the first decision. We can remove that assumption. Keep a known path of possible payoffs, with no information about where it will stop. Replace each negative gain by zero, since a prover that owns the lemma can always skip that use and other requests are unaffected. A buyer can also defer a purchase on a zero gain to the next positive use. Write $g_1,\ldots,g_n$ for the resulting gains and $S_t$ for their sum up to date $t$.

This is a finite variant of the ski rental problem with unequal use values. Consider the game in which the opponent decides on a nonempty prefix **before seeing the private random choices**. Draw a purchase date $J$, allowing $n+1$ for never. On the full path let $F_i=\Pr[J\le i]$. A policy driven by its own random choices and whether the file continues induces a lottery of this form. The reverse implementation samples once and buys at that time if reached. The opponent can take a mixture over lengths independently of this draw.

[AcquisitionOnline](../Rati/Bridge/AcquisitionOnline.lean) identifies the lottery with a nondecreasing $F$ in $[0,1]$ starting at zero. The regret at an endpoint $t$ is

$$
\max(0,S_t-c) - \sum_{i=1}^t g_i F_i + c F_t .
$$

The final term counts a single fee. To certify a minimax risk $R$, show that this quantity never exceeds $R$ and exhibit a distribution on endpoints giving expected regret **at least** $R$ for every deterministic purchase date. Swapping the two finite sums makes the second inequality hold for every randomized buyer. The two strategies attain $R$ against each other. See `check_sound` and `check_saddle`. With positive setup, `zero_iff` proves that zero risk is possible precisely if the full path never earns more than setup **or the first positive use covers setup**. Zeroes before that use matter to the earlier revelation model.

**How to find the witnesses.** Before cumulative gain reaches $c$, any risk cap $R$ requires

$$
(c-g_i)F_i\le R+\sum_{j<i}g_j F_j.
$$

After crossing, regret cannot fall as requests arrive. The [solver](../examples/acquisition_online.py) sets equalities for the early endpoints that can bind, then checks both lotteries against the full regret matrix. Specifically let $D=S_n-c$. If $D\le 0$, never buy. Otherwise let $m$ count the indices with $S_i<c$ and $S_{i-1}<D$. They are an initial segment. If $m=0$ buy at the first positive gain. In the other cases let $Q=\min(S_m,D)$ and set

$$
F_m = \frac{Q}{c-S_m+Q},\qquad
F_{i-1}=(1-g_i/c)F_i \quad(2\le i\le m).
$$

For the remaining dates move to probability one if $S_n-S_m>c$ and keep $F_m$ otherwise. Defer purchases at leading zeroes. For the opposing distribution use survival probabilities $h_i=\Pr[t\ge i]$. Start at one and set $h_{i+1}=(1-g_i/c)h_i$ for $i<m$. Set $h_{m+1}=h_m(c-g_m)/\min(c,S_n-S_m)$ and keep that probability through the last possible use. This construction suggests witnesses. The [Lean checker](../examples/OnlineCertificate.lean) verifies the inequalities for the actual inputs. The proof of optimality is conditional on successful checks and does not require correctness of a general solver.

**Now allow the endpoint to respond to purchases.** There is a single worst stopping rule for every buyer. End the file upon observing a purchase and otherwise continue to the end. For a pure purchase at $j$, regret before purchase is at most $S_{j-1}$. At and after purchase it is $S_{j-1}+\max(0,c-S_t)$, greatest when $t=j$. For never buying it is greatest at the last request. Thus this stopping rule extracts each date's worst regret without knowing the buyer's coin in advance. No mixture can beat the best single date. See `pure_worst` and `adaptive_minimax`.

For setup three and six unit gains, revealing the horizon after one decision gives risk $2/3$. Hiding it until the end gives $8/9$. Buy at dates one, two and three with probabilities $4/9,2/9,3/9$. The opposite lottery stops at one, two and six with probabilities $3/9,2/9,4/9$. Letting the endpoint see the purchase raises the value to two. Reproduce all three results with `python3 -B examples/acquisition_online.py demo`. The [real sequences](LOGICAL_ACQUISITION.md#how-often-does-the-hidden-horizon-matter) provide a test of how frequently this distinction arises.

### When does the fitted choice survive a change in demand?

[AcquisitionTransfer](../Rati/Bridge/AcquisitionTransfer.lean) compares a policy with the deployment optimum using **the same signal**. Given a signal $s$, predict the value $p_s(a)$ of every action. Set $e_s(a)$ equal to its deployment conditional mean minus that forecast. For the predicted winner $d$ and actual winner $a^*$ the conditional regret is

$$
e_s(a^*) - e_s(d) - (p_s(d) - p_s(a^*)).
$$

A common error across actions cancels. Weight the range of errors in each cell by deployment frequency to bound overall regret. For any nonnegative radius on that range, the chosen action is robust exactly when its lead over **every other action** covers the radius. In the buy/pass case only a wrong sign costs value, by exactly the absolute net gain in that cell. A [checked example](../examples/AcquisitionTransfer.lean) reverses a purchase from $+k$ to $-k$ by changing hit frequency alone, with positive probability on every workload in both populations. This rules out inferring robustness from perfect optimization on training data.

### What does squared error pay for?

Let $y$ be Buy's advantage over a specified alternative **after** the original setup bill. Let $p$ be the forecast. Consider a further charge $t$ for buying. This changes the cost of the purchase while holding the reward per proof and the subsequent commands fixed. With ties resolved by passing, buy exactly when $p>t$. Before the cost of deciding, the regret against knowing $y$ is

$$
R(t)=\max(0,y-t)-\mathbf{1}_{p>t}(y-t).
$$

Only a wrong sign relative to the threshold costs anything. It costs $|y-t|$, bounded by $|p-y|$. There is a second interpretation of the [training objective](../examples/acquisition_value.py). Think of the **area** swept out by that regret as the extra charge varies.

| Allowed change in price | Twice the area |
| --- | --- |
| Surcharge or subsidy | $(p-y)^2$ |
| Surcharge only | $(\max(0,p)-y)^2-\max(0,-y)^2$ |

[AcquisitionThreshold](../Rati/Bridge/AcquisitionThreshold.lean) proves both identities for rational inputs. Outside the interval between $p$ and $y$ the loss vanishes. Within each open piece separated by those points it is affine. Measure each piece by width times its midpoint value. Splitting at every interior breakpoint makes the area independent of the remaining grid choices. Taking endpoint values can give the wrong answer at the forecast. No probability distribution over possible charges is assumed.

**The two rankings can disagree even with a single offer.** Suppose buying earns 1. A forecast of 0 misses the purchase at the original price. A forecast of 3 gets it right. The former has smaller squared error, 1 versus 4. If instead buying loses 2, a forecast of 0 has squared error 4 but loses nothing at *any* nonnegative surcharge. [Both examples](../examples/AcquisitionThreshold.lean) are checked by the kernel.

[AcquisitionValue](../Rati/Bridge/AcquisitionValue.lean) defines regularized least squares. For a normal-equation solution $w$ and a rival $v$, the exact excess loss is

$$
L(v)-L(w)=m\sum_i (x_i\cdot(v-w))^2+\sum_j d_j(v_j-w_j)^2.
$$

For nonnegative multiplier $m$ and penalties $d_j$ this certifies a global optimum over rational competitors. When $m>0$, equality requires the same fitted predictions and the same positively penalized coefficients. A single unpenalized intercept is identified by one nonzero entry in its column. The [integer checker](../examples/ValueCertificate.lean) clears a common positive denominator. It checks each coordinate against the original design and target. Thus the returned model minimizes twice the weighted **all-price** area plus the penalty. It need not win at zero extra charge, on nonnegative charges alone, or on another sample.

The [deployment audit](../examples/value_thresholds.py) independently evaluates both areas per forecast with [Lean](../examples/ThresholdCertificate.lean). It also compares two policies at every nonnegative surcharge. Between consecutive predictions the difference of their returns is affine. Check every breakpoint and its limit from below, as well as zero. These are hypothetical adjustments of the existing two-plan decision on fixed bills. The actual live trials still pay for deciding at $t=0$.

### Can raising the reward for a proof discourage a purchase?

Fix the selected features and penalty. Replace all training gains by zero except the one for file $i$, which becomes 1. Write $h_i$ for this fit's prediction on a new file. [AcquisitionInfluence](../Rati/Bridge/AcquisitionInfluence.lean) proves that solving these unit problems suffices for every new training target $y$. The fitted forecast is $\sum_i h_i y_i$. With an unpenalized unit intercept the weights sum to 1.

Let $N$ be the absolute mass on negative weights. Three exact tests follow.

* For arbitrary training gains in $[0,1]$, the full interval of possible predictions is $[-N,1+N]$. A weighted fit preserves every pointwise ranking of gains precisely when **all weights are nonnegative**.
* Let $A=\sum_i |h_i|=1+2N$. If each training gain may move independently by at most $\epsilon$, the prediction $p$ can move to **any** rational point in $[p-A\epsilon,p+A\epsilon]$ and no further. The distance to the zero boundary in training labels is $|p|/A$. Reaching zero turns off a strict purchase. Turning a refusal into a purchase requires crossing zero. This is a sensitivity calculation with a fixed training design. It makes no assumption that real measurement errors independently fill the box.
* Let $d_i$ be the number of additional proofs on training file $i$. Increase the prize per proof by $t$ and refit on the new gains $y_i+t d_i$. The new prediction is exactly $p+t\sum_i h_i d_i$. A negative weight permits some reversal. For this specific change it is the **weighted proof count** that must be negative for the forecast to fall.

For the model using one indicator per signal there is a stronger result. Let $m>0$ multiply the training squared error, let $d_s'>0$ penalize the coefficient of signal $s$, and let $n_s$ be the number of training files with that first signal. Write $s_i$ for the signal in file $i$ and $a_s=d_s'/(m n_s+d_s')$. With a free intercept $\beta_0$, the equations give

$$
\beta_0=\frac{\sum_i a_{s_i} y_i}{\sum_i a_{s_i}},\qquad
p_s=\frac{m\sum_{i:s_i=s}y_i}{m n_s+d_s'}+a_s\beta_0.
$$

Thus the intercept is a weighted mean of training gains. Each observed signal mixes its own mean with the intercept. A signal absent from training receives the intercept alone. [AcquisitionPooling](../Rati/Bridge/AcquisitionPooling.lean) gives the range and monotonicity consequences. Every training observation receives **strictly positive** weight. Increasing one gain and lowering none raises the forecast in every class, even a previously unobserved one. A partition of the requests has a useful mathematical property here, even if the partition groups together problems with quite different payoffs.

The [diagnostic](../examples/acquisition_influence.py) solves each unit problem and uses the same Lean checker as for the original coefficients. It recovers every forecast from the training weights, checks the slopes against a separate fit to proof counts, and checks the indicator formula for all 16 possible signals. These are changes to the labels used for fitting. Repricing **fixed** choices leaves them fixed. Adding a uniform setup charge instead changes the threshold in the [area calculation](#what-does-squared-error-pay-for).

### Can the prover learn from just one route?

Normally a prover sees the bill and the result of the proof plan it ran. What can it learn about Buy minus Pass without trying the other plan? [AcquisitionFeedback](../Rati/Bridge/AcquisitionFeedback.lean) conditions on **fixed** potential utilities $b_i,p_i$ for each source file. Use an independent fair coin for each file. Before observing its outcome fix a number $c_i$, for example a prediction of the average utility of the two plans. Record

$$
Z_i=\begin{cases}
  2(b_i-c_i) & \text{after Buy},\\
  2(c_i-p_i) & \text{after Pass}.
\end{cases}
$$

This is the difference $g_i=b_i-p_i$ plus or minus $a_i=b_i+p_i-2c_i$, with equal probability. Among deterministic functions of the route and its utility, `unbiased_iff` shows that **every** such estimator unbiased for all pairs $b_i,p_i$ has this form. It can be arbitrarily noisy at any fixed difference. Shifting both utilities by the same amount changes the noise. A center close to their midpoint removes most of it.

For one leaf let $x$ be its earlier forecast with weight one. With $n$ new files, predict $M=(x+\sum_i Z_i)/(n+1)$. If both plans were observed we would use $m=(x+\sum_i g_i)/(n+1)$. The `risk` theorem gives the exact squared error on **any** new value $t$,

$$
\mathbb E[(M-t)^2]=(m-t)^2+\frac{\sum_i a_i^2}{(n+1)^2}.
$$

Now buy precisely when the forecast is positive. Pair each assignment of routes with its opposite. The two forecasts average to $m$, so at least one member always agrees with the paired decision, including when $m=0$. If $d$ is the **sum** of Buy minus Pass on the target files in this leaf, the difference in expected utility between observing both routes and observing one therefore has magnitude at most $|d|/2$. Add these bounds over leaves. The target distribution can shift arbitrarily. Files can be related. Independence here refers to the investigator's coins.

**The bound is sharp, in both directions.** With $x=c_1=0$, $b_1=1$ and $p_1=0$, paired feedback gives $1/2$. One observation gives either 1 or 0. On a target with gain 1, pairing earns an extra $1/2$. On a target with gain −1, pairing [loses that much](../examples/AcquisitionFeedback.lean) despite reducing the expected squared error from $5/2$ to $9/4$.

The [feedback replay](../examples/acquisition_feedback.py) counts assignments exactly. Split the noise terms in two, enumerate the signed sums on each side with multiplicities, then count how many on the right exceed the threshold for each sum on the left. This includes ties in the Pass count. `avg_append` justifies the split. The implementation is checked by independent exhaustive tests on small instances. The two methods compared here use the same earlier tree. None of these results allows learning a new tree for free, or replacing the randomized observations with a deterministic log when some actions are never observed.

### Could a smaller fixed audit pay for itself?

Choose any subset of the source files **before** the random assignments. Replace only their observations by the exact paired differences. They now contribute zero noise and the same paired numerator. Let $b$ be the full-pair decision in a leaf, 1 for Buy, 0 for Pass. Write $p$ for the probability of buying with no second observations. For any fixed subset, the remaining independent signs give a purchase probability between $b/2$ and $(1+b)/2$. Apply the same reflection argument to the remaining observations, adding the paired gains to the starting numerator.

For aggregate target gain $d$ in this leaf, the [`partial_audit` bound](../Rati/Bridge/AcquisitionFeedback.lean) on the improvement before charging the extra routes is

$$
\left(\frac{b+\mathbf{1}_{d>0}}{2}-p\right)d.
$$

For positive $d$ use the highest possible purchase probability. For a loss use the lowest. If the expected cost of a subset exceeds this bound, every superset loses as well when the remaining audits cost nonnegative amounts. The [search](../examples/acquisition_feedback.py) orders the source files by increasing cost, discards such branches, counts the survivors exactly and adds the optima of the separate leaves. A hindsight optimum over all precommitted choices also bounds any randomized mixture selected independently of the assignments.

**Conditional inspection changes the problem.** In a [checked example](../examples/AcquisitionFeedback.lean) both sources earn 1 on either route and the prior numerator is 1. With center zero, each source contributes +2 or −2. The target loses 1 on buying. The unaudited learner buys with probability 3/4 and every fixed audit buys with probability at least 1/2. Paying 3/10 per audited file is too expensive. Instead audit exactly the Buy assignments. Each +2 becomes zero and each −2 stays. Only two Buy assignments together cause a purchase. Its probability is 1/4, and the expected fee is 3/10. Expected utility rises from −3/4 to −11/20. This selection changes the expected estimate. It cannot claim the unbiasedness of the original log.

### What would justify spending on a new population?

[AcquisitionValidation](../Rati/Bridge/AcquisitionValidation.lean) freezes a finite collection of policies before validation. Measure paired gains against every fixed plan on each of $n$ independent, identically distributed groups. Dependence inside a group is unrestricted. For candidate $c$, let $v_c$ bound each single-group contrast variance and let $h_{ca}$ bound how much the population validation mean can exceed the deployment mean against fixed action $a$. With $\epsilon_c>0$, approve only when the price is at most

$$
\min_a(\text{sample gain}_{ca}-h_{ca})-\epsilon_c .
$$

The choice of policy and price can depend on the validation panel. The probability of approving **and** failing to beat the best fixed plan after paying is at most $\sum_c v_c/(v_c+n\epsilon_c^2)$. The one-sided variance bound needs only one fixed population maximizer as a witness, even with many alternatives. This is a probability across panels. It does not bound the conditional probability of a loss given purchase.

The [checked example](../examples/AcquisitionValidation.lean) gives $98/2145$ with 256 groups. The Mathlib selections are purposive, provide no external population variance or shift bounds and share imports. We use group deletion as a sensitivity check. We make no confidence claim from the example.

## Can a critic repair the prices?

The development pilot supplies a small test where ignoring a shared fee reverses a decision. We chose it after observing the training data. For a biconditional helper, let **A** be signal 6, a partial token match to a request no longer than the offer. Let **B** include signals 7 and 15, complete matches at either length. The chosen 16-bin table accepts A and B. [Reconstruct the inputs](../examples/activation_quotes.py) from the 103 training blocks and 17 validation blocks. The entries are total gains over Direct in configured heartbeats before charging for observing the signal.

| Workload | A alone | B alone | A or B | Shared setup | Increment from adding A |
| --- | ---: | ---: | ---: | ---: | ---: |
| Training | −1,228.439 | 13,354.682 | 13,539.699 | 1,413.456 | +185.017 |
| Validation | −656.668 | 1,200.131 | 900.619 | 357.156 | −299.512 |

[ActivationMarket](../Rati/Bridge/ActivationMarket.lean) turns the shared fee into a traded claim. For disjoint triggers, a consistent valuation must obey

$$
Q(A\cup B)+Q(\varnothing)=Q(A)+Q(B)+Q(\text{shared setup}).
$$

For intersecting triggers, use the intersection in place of the empty set. Subtract only the setup fees of blocks reached by both triggers without reaching the intersection. The theorem covers adaptive selections based on earlier prices. When both signs are registered, protection bounds the cumulative squared discrepancy on a live stream. For this statement the identity must hold **pointwise** in plausible worlds. The [incompatible scenarios](../examples/ActivationMarket.lean) illustrate why separate, individually plausible prices need not satisfy it.

### An error every other day

The [executed market](../examples/ActivationQuotes.lean) has two possible worlds corresponding to the two rows. Divide by the number of blocks and by 500 configured heartbeats, then add ½ to each trigger quote. The shared credit receives no offset. Each price lies in $[0,1]$. The proposer starts from the training quotes, but values the union by adding the separate net gains. Whenever the check rejects that vector, it restores the shared fee. Leverage 1,024 makes the positive violation's loss strictly between ½ and 1. That scaling was chosen to exhibit the change from day zero's allowance to day one's.

| Registered critics | Day 0 | Day 1 | Day 2 | Day 3 | Day 4 | Day 5 |
| --- | --- | --- | --- | --- | --- | --- |
| Test the sign observed yesterday, negative on a tie | B | A or B | B | A or B | B | A or B |
| Keep both directions available | B | A or B | A or B | A or B | A or B | A or B |

Both markets are logical inductors for their registered policies. In the first, correcting the price leaves a tie. This resets the critic to the wrong side, so the proposer can omit the shared fee again. `alternating` proves the cycle persists at every date. `unregistered` proves a trader permanently challenging the omitted credit earns more than ½ every even day and never loses. `corrected` proves the second bank keeps the repaired vector from day one. The code runs both six-day traces and checks the unbounded statements in Lean.

[AdaptiveIdentity](../Rati/LogicalInduction/AdaptiveIdentity.lean) makes the check executable without enumerating the budget copies. If every active critic tests an exact identity on every plausible world on its trading date, its profit equals its loss function, a nonnegative weighted squared violation. No budget is damped. `accepts_iff` equates the full firm check with computing one such loss per active critic and checking their weighted sum. This shortcut needs the whole active class to satisfy the hypothesis.

**The price correction helps on training and hurts on validation.** The critics enforce an accounting constraint. They do not infer a future workload mix or promise that the first row will repeat. These two abstract worlds are derived from the receipts. No claim that the live theorem prover traded in this market is needed.

### Can a trader detect every inconsistency in these prices?

For a fixed workload, put one claim on each trigger set. Quote $v(T)$, with $v(\varnothing)$ a common offset. Recover the signed entries from [complement differences](#a-minimal-record-for-all-trigger-prices). Each entry is a linear combination of quotes, so it can be traded. [`all_tests`](../Rati/Bridge/ActivationAudit.lean) proves equivalence between passing every nonsingleton test and fitting **some** abstract table of signed gains and nonnegative fees.

Pair tests alone leave a gap even when applied to every pair of *sets*. Give the full trigger on three signals price 1 and every smaller trigger price 0. Every supermodular inequality holds. The [full-set portfolio](../examples/ActivationAudit.lean) has price 1 against an upper bound of 0 in every fee model.

A registered critic may use past prices to choose the workload and signal set for the next test. With a nonempty set of plausible worlds each day, protection against that critic bounds the cumulative squared positive violation. If a critic is registered for each signal set on a common adaptive sequence of workloads, [`bounded_repair`](../Rati/Bridge/ActivationAudit.lean) gives more. Clip the positive nonsingleton coefficients to zero, rebuild, translate and rescale into the unit interval. If their total positive excess is $V$, no individual price moves more than $V/(1+V)$. The cumulative squared change is bounded even for a trigger chosen **after seeing each day's quotes**. This describes closeness to an abstract fee model. It does not show the corrected prices arise from a specified population of files, or that publishing the corrections would preserve the original market guarantee.

### What if we also know the gross gains?

The full table determines a minimum gross gain for every signal. Removing $s$ from the full trigger saves setup only on files where $s$ was the sole signal. If gains $p_s$ are supplied in the same units, [`given_tests`](../Rati/Bridge/ActivationAudit.lean) proves that the extra conditions are exactly

$$
v(S)-v(S\setminus\{s\})\le p_s \qquad(s\in S).
$$

These cost just two quotes each. Any slack is realizable by adding fees on singleton sets. [`bounded_gross`](../Rati/Bridge/ActivationAudit.lean) also lets a registered critic select a workload, a signal and an upper bound on its gain from earlier quotes. The bound must be valid in each world still plausible on that day. A training mean alone cannot justify it.

The [executable audit](../examples/activation_prices.py) priced all 65,536 trigger sets on the 16-signal pilot and inverted the subset sums. The quantities below are raw utility differences converted to configured heartbeats. Subtracting the empty price and applying a common positive scale preserves the comparison. These are offline computations before decision costs.

| Information used to fill in prices | Selected signals | Forecast on training | Actual on training | Actual on validation |
| --- | --- | ---: | ---: | ---: |
| Add individual net gains | 7, 15 | 12,366.217 | 13,354.682 | 1,200.131 |
| Also add each pair's shared fee | 5, 6, 7, 13, 14, 15 | 14,561.440 | 12,174.297 | 900.619 |
| Cap that model's implied gains at the observed gains | 7, 15 | 10,391.846 | 13,354.682 | 1,200.131 |
| Use the full file records | 6, 7, 15 | 13,539.699 | 13,539.699 | 900.619 |

The second row prices all singletons and pairs correctly. It counts savings several times on files hit by three or more signals. Its prices differ from the originals on 53,472 sets. They pass every abstract fee test because one fictitious two-signal file per pair and larger gross gains can generate exactly these prices. The independent gross checks detect 12 violations. Reducing those implied gains removes the violations but leaves 65,520 prices wrong. **Making prices consistent with partial information can move them farther from the real table.** This audit uses a small finite vocabulary. Its full enumeration would require $2^{64}$ entries at the finest vocabulary, where the optimizer instead uses [a cut certificate](#sharing-setup-creates-complementarity).

### Can one comparison cover all alternatives?

Suppose the workload, proposed trigger $T$ and rival $U$ are fixed using only earlier prices. The incidence of signals in each block is public and fixed across possible worlds. In addition to trigger quotes $Q$, quote positive and negative gross gains separately and one fee for each block. Write $V$ for the net values rebuilt from those primitives. Use the same normalization for both price systems.

[ActivationDecision](../Rati/Bridge/ActivationDecision.lean) constructs one critic with $2+2|S|+|B|$ terms, counting zero coefficients. Its excess before clipping is

$$
e = q - (V(T)-V(U)),\qquad q=Q(T)-Q(U).
$$

The portfolio balances in every consistent world. Once today's prices are published a prover can supply any feasible allocation with dual value $D$. Weak duality gives a bound against **every** alternative,

$$
\max_R V(R)-V(T)\le \max(0,e)+\max(0,D-V(U)-q).
$$

Suppose plausible worlds remain nonempty every day, the price identities hold in every initially plausible world and the market is protected against the registered comparison. On days when the proposal wins or ties in trigger quotes **and** the allocation certifies that the rival is optimal at the primitive quotes, the last term vanishes. `bounded_checked` bounds cumulative squared regret on just these days. With loose certificates `bounded_approx` charges twice the sum of squares of the second term in addition to twice the bound for the first. The certificate and its cost are separate from the trader. This guarantee controls decisions relative to the quoted primitives. It gives no bound on the error of those primitives as forecasts of realized gains.

**Why commit both triggers in advance?** In the [checked two-signal example](../examples/ActivationDecision.lean), one signal gains $1/3$, the other gains zero, and a single shared fee costs $1/6$. Buying for both ties with buying for the useful signal alone. The monitored comparison passes every day. On a new workload each day, the price for buying only for the useless signal jumps to 1. Selecting that newly quoted winner incurs regret $1/3$ every day. The proof establishes protection for the registered bank, which only repeats the monitored comparison. The broader bank's `bounded_repair` allows a trigger to be chosen after publication when measuring the **price change needed to fit some fee model**. It supplies no corresponding regret guarantee against a fixed set of primitive quotes.

The [numerical comparison](../examples/acquisition_review.py) in `review.json` applies the inequality **after settlement**. Having chosen the vocabulary on validation data, give $T=\{7,15\}$ a hypothetical lead over $U=\{6,7,15\}$ equal to the standalone loss on 6 in training, rescaled from mean per block to total over the new panel. Compute the incidence, fees and gross gains from the realized requests, with a hindsight optimum for $D$. This checks the arithmetic in raw units. A live critic would need the incidence in advance, normalized claims, a market and protection. The pilot reversal that suggested this comparison is a development diagnostic.

On the 57 screened files in measurement 2 this takes 91 terms. In configured heartbeats the predicted lead was 679.671. The measured lead on the fixed commands was even greater at 1,136.461. Thus the positive excess is zero. Nevertheless the proposal leaves 1,262.412 on the table, all from a [signal absent in training](LOGICAL_ACQUISITION.md#four-training-optima). The rival is 2,398.873 short of optimal, so the second term still permits 1,719.202 of regret. Correctly favoring one plan over another is compatible with missing a third plan.

## Sensitivity to the mix of blocks

Fix the 16-bin vocabulary and the fitted set of active signals. Retain a fraction $1-r$ of the uniform distribution over training blocks. Allow the other fraction $r$ to be any distribution on those blocks. This is a deterministic test of the model at a specified perturbation, independent of the group-sampling result.

[ActivationShift](../Rati/Bridge/ActivationShift.lean) proves it suffices to test putting all movable weight on each single block in turn. If the existing trigger has a reference margin $m$ over a challenger and the challenger would gain $g>0$ on that block, the challenger first ties at $r=m/(m+g)$. The largest safe fraction is the smallest such threshold, or 1 in the absence of any challenger. This allows a challenger to change the **entire** set of signals.

The [sensitivity calculation](../examples/activation_sensitivity.py) uses the optimizer to find a violating challenger, tightens the fraction to its exact crossing, then checks again. For each fixed destination there are finitely many trigger sets and the fraction decreases strictly on each update. The [endpoint checker](../examples/ActivationCertificate.lean) reconstructs the scaled mixtures and validates every allocation, along with a challenger that ties at the claimed boundary and wins strictly on its destination block.

In the development pilot the exact limit was $1633839/531718292$, about **0.307%**. At that fraction directed toward `Algebra/Field/Basic`, adding signal 3 ties. Its extra payoff on that block is 5,146.451 configured heartbeats. Across all training blocks the alternative loses 1,633.839 in total. The chosen trigger survives deleting 42 of 44 training groups one at a time, yet assigning each group equal weight would select signals 3, 7, 14 and 15. These are different perturbations. None includes a previously unseen file.

## Reconstructing the numerical examples

From the patched checkout, set `r` to the unpacked evidence directory. The first command in each iteration checks the pilot, including exact Lean inputs where applicable. Use `--remeasured` for a fresh measurement, where small changes in the bills are expected. The overlap and price studies read the completed deployment reports in that mode.

```sh
for check in quotes overlap prices; do
  python3 -B "examples/activation_$check.py" "$r/learn1"
  for i in 1 2; do
    python3 -B "examples/activation_$check.py" "$r/replay$i" --remeasured
  done
done
```
