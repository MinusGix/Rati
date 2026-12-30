# Can one buying rule cover different workloads?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Acquisition results](LOGICAL_ACQUISITION.md#is-there-one-price-that-would-have-worked) · [Definition lookup](LOGICAL_ALTERNATIVES.md) · [Sharing a setup bill](LOGICAL_ACTIVATION.md#sharing-setup-creates-complementarity)

A good rule exists on each of three earlier sets of proof files when we choose its actions in hindsight. This raises a question about information. **How much does the prover lose if it must fix a single rule before learning which workload to expect?**

## Two different goals

Use the [16 cheap signals](LOGICAL_ACQUISITION.md#which-requests-should-see-the-lemma). A pure rule chooses Direct, lookup of an existing definition (Expand), or establishment of the offered lemma (Buy) on each signal. Also examine the restriction to Direct and Buy. At the start of a file the prover can draw one such rule at random. Keep that rule until the end. The workload can be chosen adversarially, without access to the private draw.

Write $v_i(a)$ for the mean saving over Direct **per file** of a rule $a$ on panel $i$. It includes credit for the change in proofs and debits both lookup and setup at most once each per file. A new file starts with both resources absent. Choose a lottery $p$ and a floor $z$ to maximize

$$
z \quad\text{subject to}\quad
\sum_a p_a v_i(a) - r_i \ge z \qquad \text{for every }i.
$$

* For **guaranteed gain**, take $r_i = 0$. Playing Direct throughout guarantees zero. A positive floor covers every mixture of these panels in expectation.
* For **worst regret**, take $r_i = \max_a v_i(a)$, allowing a separate pure rule on each panel. The best floor is nonpositive. Its negative is the smallest possible worst expected loss to a prover that knows the panel in advance. That prover still sees only the same signals during a file.

For example, suppose there is just one signal. Lookup earns three on the first workload and zero on the second. Buying earns zero on the first and one on the second. Direct always earns zero. With probability $t$ of lookup and $1-t$ of buying, expected earnings are $3t$ and $1-t$.

| Goal | Probability of lookup | Expected gains | Worst regret |
| --- | ---: | --- | ---: |
| Maximize the minimum gain | ¼ | ¾ and ¾ | 9/4 |
| Minimize the maximum regret | ¾ | 9/4 and ¼ | ¾ |

A mixture giving the first workload probability ¼ and the second probability ¾ makes both pure choices earn ¾. This proves that no lottery can improve the first floor. The expected panel-specific optimum under that same mixture is 3/2, so the least possible worst regret is at least ¾. The second rule attains it. If the workload could respond to the realized action, it could make either action earn zero. The order of choices matters, just as it does for an [unknown file length](LOGICAL_ACTIVATION.md#what-if-the-horizon-stays-hidden).

## How to randomize without wasting setup

Randomize **once**. Drawing a new independent coin for each label can increase setup work without changing how often any request gets assisted. With two labels, each calling for the same resource half the time, independent coins pay for setup with probability ¾. One shared coin brings it down to ½.

Let $e_s$ and $b_s$ be the probabilities of Expand and Buy on signal $s$, with $e_s+b_s\le 1$. Draw a common threshold $t$ uniformly on $(0,1]$ and use the following rule on every label.

* Expand if $t\le e_s$.
* Buy if $1-t < b_s$.
* Use Direct otherwise.

This preserves every marginal action. The two inequalities cannot hold together. On a block with signals $W$, the probability of having to pay for lookup is $\max_{s\in W} e_s$. For buying it is $\max_{s\in W} b_s$. Use zero for the empty set. No rule with these marginals can lower either probability. It has to pay whenever *any particular one* of the signals activates the resource.

[ActivationLottery](../Rati/Bridge/ActivationLottery.lean) proves the construction **simultaneously for all blocks**, with arbitrary signed per-signal gains and nonnegative fees. In Lean the distribution is finite and rational. Sort the breakpoints $e_s$, $1-b_s$ and 1, and put each interval's length on its right endpoint. There are at most $2|S|+1$ outcomes, just 33 here. The same draw works for every possible panel, even an infinite family. The theorem `guarantee_iff` characterizes achievable floors using only the two marginal vectors. It requires additive billing by resource and linear utility in the realized outcome.

## A certificate against every trigger

There are $3^{16}=43,046,721$ pure rules in the wider menu. It suffices to check two objects.

1. Check every panel's mean under the proposed lottery. This gives the lower bound $z$.
2. Supply weights $w_i$ adding to one and two allocations of the lookup and lemma fees. On the table weighted by $w_i$, these allocations must [bound every pure rule](LOGICAL_ALTERNATIVES.md#a-certificate-that-also-explains-the-conflicts) by $z+\sum_i w_i r_i$. Extend each panel's incidence table by including the other panels' files with zero cost. This permits a common index for the blocks. Divide each panel's totals by its own file count before weighting.

Every rival lottery is an average of pure rules, so it meets that upper bound as well. Its excess over the reference must be at most $z$ on some panel with positive weight. [ActivationRobust](../Rati/Bridge/ActivationRobust.lean) proves this for any finite competing support. It also proves that **every** panel given positive weight attains the floor and every rule played with positive probability is optimal under the adverse mixture. This gives two ways to interpret a numerical answer.

The [solver](../examples/activation_robust.py) starts with Direct alone. On the current list of rules, solve a finite matrix game by exact simplex arithmetic. Use the opponent's panel weights to find the best pure response by a [minimum cut](LOGICAL_ALTERNATIVES.md#how-to-train-the-two-choices-together). A strict improvement adds a previously absent rule. At equality stop and couple the resulting lotteries by the shared threshold. The original panel weights still give an upper bound. The [Lean checker](../examples/RobustCertificate.lean) checks each panel-specific reference, the best pooled rule, and both inequalities on the final lottery. It requires no trust in simplex pivots or cut selection. The [small tests](../examples/test_activation_robust.py) also compare with exhaustively enumerated pairs of rules and every crossing of their payoff lines.

### Why a certificate always exists

[Finite rational minimax](../Rati/Math/RationalMinimax.lean) gives both lotteries with no approximation parameter. The proof eliminates one variable at a time in rational linear inequalities. It first solves a game in which swapping the players reverses the sign of the score. A separating witness there would have to lose against itself. For an arbitrary payoff $u(a,i)$ form the symmetric game on pairs with payoff $u(a,j)-u(b,i)$ between $(a,i)$ and $(b,j)$. The two marginals of its solution give the desired policies.

[`certificate_exists`](../Rati/Bridge/ActivationMinimax.lean) applies this result to disjoint pairs of trigger sets. Compress the policy to at most 33 outcomes in our application. Its payoff cannot decrease on any panel. On the other side of the game, replace the whole list of pure-action inequalities by the two allocations. This proves existence of a certificate of exactly the form the checker uses, for arbitrary signed gains, nonnegative setup fees, finite signals and blocks, and any finite nonempty list of workloads.

In particular, [`improves_iff`](../Rati/Bridge/ActivationMinimax.lean) gives a useful test for impossibility. **A single randomized rule strictly beats the reference on every workload if and only if every mixture of workloads admits a pure rule beating the reference in expectation.** That pure rule may depend on the mixture. Testing only one pure workload at a time would miss a mixture on which no action pays.

The same rational theorem gives [exact equality of the two values](../Rati/LogicalInduction/ExactInfra.lean) for the library's finite infra-Bayesian decisions, including affine offsets. In the purchasing problem the offset can encode a workload-dependent reference bill. Neither the existence proof nor the numerical solver supplies a distribution of future research problems.

## Can a deterministic trigger match the lottery?

A choice of workload weights before seeing the action bounds **both** kinds of policy. To rule out a deterministic rule that beats this bound's best known pure competitor, one may need to choose **different workloads against different actions**.

Consider a partial table. Some signals have an action, the rest are undecided. On a chosen panel, compute the exact net gain on assigned signals, including both setup bills already incurred. For each unassigned signal credit its best nonnegative gross gain and waive any further setup. This optimistic sum bounds every completion because activated sets can only grow and setup charges are nonnegative.

* A leaf names one panel where this total is at most the proposed cap. The cap for gain is the panel's file count times the proposed floor. For regret, subtract the proposed per-file regret times the file count from the best total gain on that panel.
* A split names an undecided signal. Certify the Direct, Expand and Buy branches separately. Never split twice on the same signal along a path.
* Supply one complete rule that attains or exceeds the cap on **every** panel. Together with the tree this proves optimality.

[ActivationPure](../Rati/Bridge/ActivationPure.lean) proves `check_sound` and `check_complete`. Every true bound has such a tree, possibly exponential in size. The [search](../examples/robust_pure.py) updates the best attainable floor whenever a partial table completed by Direct improves it. Earlier upper bounds stay valid as the floor rises. The [Lean checker](../examples/PureCertificate.lean) reads the same tables and panel optima as the randomized study and checks both attainment and coverage. The two-workload example above has a pure gain floor of zero and optimal pure regret of one.

A separate comparison asks how much the option to buy contributes to the randomized floor. Leave incidence, lookup returns and both sets of fees unchanged. Set all gross purchase benefits to zero. Deleting a purchase can then only improve the result or leave it unchanged. Every Direct/Expand rule is still available, and we check that the optimal witnesses never buy. This gives the exact lookup-only floor.

Both diagnostics followed the first six-workload fit and preceded third-panel measurement. Neither changed the frozen choices.

## What the experiment holds fixed

This is an exploratory follow-up. We knew the first three panels' outcomes and the second-ranked fixed controls. We fixed this comparison before the full [definition experiment](LOGICAL_ALTERNATIVES.md#design-before-testing) and before measuring any third-ranked goal. Use its three command medians at 1,000 configured heartbeats per extra proof. The exact expectations include setup, failed lookups and unsuccessful commands. They omit drawing a rule, reading the signal and routing the command. These are simulations under measured costs. The [live comparison of fixed and learned rules](LOGICAL_ALTERNATIVES.md#did-the-trained-choice-work-on-fresh-files) charges for dispatch. A [separate follow-up](#does-the-gain-survive-a-real-decision) meters dispatch and sampling for the gain lottery.

First check compatibility on the three original deployment panels, then add the second-ranked files. For prediction use all **six** earlier workloads, including training and validation. Compare with the original development-only fit and the pooled optimum that gives each file equal weight. Freeze these choices in both repetitions before the third-ranked controls and apply them to the same fresh files. Finally solve the game again on the **five deployment panels** with full hindsight. Workload weights quantify uncertainty over those named empirical distributions. They have no sampling interpretation beyond the chosen family.

## What did randomization buy?

On the six earlier workloads, **a deterministic rule can guarantee at most a tie with Direct**. Lookup alone, randomized, guarantees 16.716 configured heartbeats per file in expectation. Adding the option to buy raises this to 17.215, an increment of just 0.499. These are ceilings on what can be promised before accounting for routing and sampling costs. Buying without lookup cannot guarantee a positive gain on the second-ranked workload even with hindsight about which workload it is.

| Workloads | Best deterministic gain, either menu | Randomized purchase | Randomized lookup | Randomized joint | Extra from allowing Buy after lookup |
| --- | ---: | ---: | ---: | ---: | ---: |
| Screened, first, reserve | 0 | +0.120 | +16.761 | +17.317 | +0.556 |
| Add second | 0 | 0 | +16.761 | +17.256 | +0.495 |
| Also add training and validation | 0 | 0 | +16.716 | +17.215 | +0.499 |

Here and below the tables use the first measurement unless indicated. Every menu includes Direct. All floors are per file at 1,000 per proof. The differences use the unrounded values. On the original three even the tiny purchase floor needs randomization. The optimal lottery buys on signal 0, adds signal 4 on about 0.63% of draws and adds 3 as well on just 0.12%. An average routing charge of 0.12 per file would consume the entire guarantee.

The second fit used the same support for each of the twelve lotteries in the original two menus. On the six workloads the Joint floor moved from 17.21474 to 17.21547 and the lookup-only floor from 16.71599 to 16.71695. The incremental benefit of admitting Buy changed from 0.49875 to 0.49852. This is repeatability of the cost measurement on fixed files. The generalization test needs new files.

### Four splits explain the deterministic result

For the six workloads the covering tree for gain needs just **four splits and nine leaves** to exclude all 43 million strict improvements. Its key signal is 3. All the selected left-side tokens recur, the offer lacks `↔`, and the request is no longer than the offer. The following are upper bounds on **whole-panel totals**. In each case the remaining signals can take their most favorable gross values on the specified panel without paying any new setup fees.

| Decision at 3 | Decision at 7 | Panel showing the obstruction | Optimistic total |
| --- | --- | --- | ---: |
| Direct | Any | Reserve | 0 |
| Buy | Any | Second | −3,137 |
| Expand | Buy | Reserve | −39,867 |
| Expand | Expand | Screened | −1,384 |
| Expand | Direct | Screened, after branching on 11 and if needed 15 | At most −379 |

For the last row the most favorable case leaves both 11 and 15 at Direct. Expansion on 3 already loses 2,142 on the screened workload. Even giving the rule the remaining 1,763 of potential benefit cannot save it. Changing the action at 11 or 15 makes that upper bound worse. Direct on every signal attains zero.

The second measurement illustrates the difference between a claim and one particular proof of it. With Direct on 3, expansion on 14 showed a positive gross of **0.028** on reserve. The original bound charging no further setup could no longer rule it out. Splitting on 14 settles this case. Expansion incurs 118.858 in lookup charges, Buy loses even before setup and Direct ties. Lean checks a five-split tree with the same zero floor. After seeing this difference, we shortened the search by testing all three actions whenever a panel has only one positive gross left. All 24 original decisions and values across the two fits were unchanged.

### How can a lottery escape?

Below are the five rules in the optimal gain lottery on the six earlier workloads. Omitted labels use Direct. The final three columns show what each **fixed** rule earns per file on three different panels.

| Expand | Buy | Probability | Screened | Reserve | Second |
| --- | --- | ---: | ---: | ---: | ---: |
| 3, 4, 8 | None | 8.61% | −13.56 | +203.30 | +97.81 |
| 3, 4 | None | 10.17% | −13.56 | +203.30 | +98.18 |
| 4 | None | 63.13% | +24.01 | 0 | 0 |
| 4 | 0 | 16.60% | +24.01 | 0 | −6.21 |
| 4 | 0, 7 | 1.49% | +41.60 | −1,411.39 | −10.78 |

No row wins everywhere. Their weighted mean on these three panels is +17.215 on each. On training and first it is also +17.215, and on validation +19.613. A matching adverse mixture puts about 71.93% on screened, 23.73% on first, 2.09% on reserve, 1.19% on training and 1.06% on second. Signal 4 is absent on training files. Its benefit on the screened workload could only enter this comparison after looking beyond the initial training set.

**The guarantee depends on a private draw.** If the workload can respond to the chosen rule, it can use the covering tree above and bring the gain back down to at most zero. The randomized threshold also differs from a deterministic assignment based on a file name, which could be correlated with workload.

### What if the aim is to avoid missing opportunities?

The best rule knowing the workload has more opportunities when it can look up a definition. Use a separate reference for each menu. A smaller regret in a smaller menu does not imply a higher payoff.

| Workloads | Purchase, pure | Purchase, lottery | Joint, pure | Joint, lottery |
| --- | ---: | ---: | ---: | ---: |
| Original three | 88.44 | 74.00 | 106.46 | 96.63 |
| Earlier four | 88.44 | 74.00 | 106.46 | 96.63 |
| All six | 144.21 | 133.26 | 251.20 | 190.01 |

These are the smallest possible worst expected **losses to the reference per file**, so lower is better. On the six workloads the Joint lottery optimized for regret accepts a loss of 141.69 per file against Direct on the screened panel. Giving up the positive gain guarantee lets it earn 177.42 per file on validation, where the panel-specific optimum earns 367.43. We should choose an objective before interpreting a successful fit.

### Could one actual run still lose?

Yes, even more often than it wins. Process every file on a panel once with the frozen six-workload Joint gain lottery. Draw independently between files and keep each rule fixed within a file. These probabilities are over the prover's own draws alone. They condition on every measured command outcome and cost. Gains are **totals**, with the same exclusions as before.

| Earlier panel | Expected gain | Chance of gain | Chance of tie | Chance of loss |
| --- | ---: | ---: | ---: | ---: |
| Screened | +981 | 81.61% | 0% | 18.39% |
| First | +1,222 | 67.09% | <0.01% | 32.91% |
| Reserve | +568 | 46.51% | 21.96% | 31.52% |
| Second | +861 | 34.03% | 2.39% | 63.58% |

On reserve the last rule in the lottery alone loses 47,013 on `Topology/Compactness/CountablyCompact`. If that file draws the last rule, even a best-case draw on every other file cannot offset it. At the other extreme, the second-ranked panel has a few large possible wins, enough to give a positive expectation despite the high frequency of losses.

The [calculation](../examples/robust_pure.py) combines draws giving the same return on a file and branches on the files with the widest ranges first. It stops a branch when even the most favorable or unfavorable possible remaining choices give the same sign. All counts use integer probability weights. [Direct enumeration on small cases](../examples/test_robust_pure.py) checks all three probabilities and the mean. These risk calculations use Python. The Lean certificates cover the optimal floors, references and regret bounds.

## Did the frozen lottery transfer?

On the 32 [third-ranked files](LOGICAL_ALTERNATIVES.md#did-the-trained-choice-work-on-fresh-files), the gain lottery with both resources is the only locked choice with a positive expected return. The two estimates agree to 0.01 configured heartbeat on the entire panel. **The new panel is outside the six-workload family.** Expected gain was 3.94 per file, far short of the earlier floor of 17.215. These are pre-dispatch simulations, with costs taken from the fixed actions on the new panel. No entry lost a Direct proof.

| Allowed resources | Rule | Expected additions | Net, first | Net, repeat |
| --- | --- | ---: | ---: | ---: |
| Buy | Training only | 1 | −531.91 | −531.74 |
| Buy | Pooled or gain | 0 | 0 | 0 |
| Buy | Regret | 3 | −461.17 | −461.22 |
| Both | Training only | 4 | −2,982.78 | −2,982.60 |
| Both | Pooled | 4 | −1,875.41 | −1,875.32 |
| Both | Regret | 4.103 | −2,272.83 | −2,272.72 |
| Both | Gain | 0.563 | **+126.09** | **+126.08** |

In the first measurement the 126.09 depends on just two favorable files. `Analysis/ODE/PicardLindelof` earns 165.29 in expectation and `Combinatorics/Additive/Energy` earns 161.54. Removing either makes the total negative. The chance of finishing the whole panel ahead is 33.54%, the chance of a tie 26.64% and the chance of losing 39.82% before paying for decisions. The gain lottery takes a few high-value opportunities at low frequency. Maximizing expected proof counts would be a different objective.

There is a separate question one can answer only in hindsight. Combine **the five deployment panels alone**, including the third, and let the choice depend on all their results. On this new set the exact Joint floor is 14.551 per file in both measurements. Without Buy it is 14.312. Access to the paid lemma raises the floor by 0.239. The best deterministic guaranteed gain is again zero, as is the purchase-only randomized guarantee. The minimum Joint regret remains 106.46 for deterministic rules and 96.63 for lotteries. These are different fits from the ones scored in the table.

## Does the gain survive a real decision?

The positive 126.09 prompted a **separate timing check on those same files**. None of the choices in the prediction table changed. The [driver](../examples/lottery_experiment.py) ran all five tables from each frozen gain lottery using the [original Lean runner](../examples/AlternativeBenchmark.lean), alongside Direct, Expand and Buy. That gives eight rotations per file. The chosen path pays for reading signals, dispatch, lookup, proof acquisition and the commands themselves. Before timing, we recorded one draw for each file and retained its full cost. The other branches are experimental measurements used to compute the expectation. A prover using the lottery would need to execute only the drawn branch.

Two comparisons separate the effects of adding Buy and changing frequencies. First turn every Buy decision into Direct and use the same draws. In this experiment each resulting table was already among the five measured. Second, take the lookup-only lottery fitted to the earlier six panels with buying disabled. Its three tables also occur among the five. It receives independent draws. The lookup-only fit on the six earlier panels already existed. We added both of these live comparisons after seeing the new panel's initial result.

### What distribution does the sampler use?

Give the branches positive integer weights $m_i$ totaling $M$. A word drawn uniformly from $0,\ldots,R-1$ has $R=256^k$ possibilities. Use enough bytes to represent $M$, plus four extra bytes. Accept the first $\lfloor R/M\rfloor M$ words and retry otherwise. Reduce the accepted word modulo $M$ and find the cumulative weight interval containing it.

[ActivationDraw](../Rati/Bridge/ActivationDraw.lean) proves that exactly $\lfloor R/M\rfloor m_i$ words select branch $i$, and every successful draw returns an in-range index. Conditional on acceptance, the probability of each branch is exactly $m_i/M$ for a uniform word. Independent uniform bytes are an assumption on the source. The proof checks the finite arithmetic. The [meter](../examples/LotteryDraw.lean) starts before asking Lean for bytes, handles any rejection, and stops after selecting the branch. Python independently checks every candidate and interval. The charge measures Lean heartbeats, which track allocation. It cannot price waiting on the operating system or provide a wall-clock guarantee.

The observed draw bill is charged to the sampled run. For the expectation we weight each branch by its exact probability at its measured median, then subtract the panel's observed draw bill. The sign probabilities also hold that charge fixed. This is a sensitivity calculation. It does not estimate a joint law for the draw's cost and its result. Preparing the probabilities, loading the benchmark and independent verification remain outside the bill.

### Which actions generated the return?

Only two of the [five rules' active labels](#how-can-a-lottery-escape) occur on these files. Labels 0, 4 and 8 are absent. On **3**, the first two rules expand. They have 18.78% combined probability in the first measurement. On **7**, just the last rule buys, with probability 1.49%. All other requests take Direct. That makes the arithmetic of the proof counts quite simple.

* The ten requests at 3 span six files. Expansion adds three proofs, one each in `PicardLindelof`, `Energy` and `SumIteratedDerivative`. That gives $3 \times 0.18779$ or **0.563** expected additional proofs in all 32 files. On `SumIteratedDerivative` the same decision also pays for four failed attempts.
* The nine requests at 7 span five files. Buying adds no proof on any of them. The [two goals requiring Buy](LOGICAL_ALTERNATIVES.md#which-proofs-did-each-method-add) in this menu have labels 3 and 6. No rule in the lottery can buy on either one.

No branch loses a Direct proof. The difference between keeping and removing purchases here is entirely a difference in work. The calculations below credit 1,000 configured heartbeats per extra proof and report total gains against Direct on the same rotations. Positive values mean the extra proofs paid for the extra work.

| Rule | Pass | Draw bill | Expected net | Range of expected net | Chance of gain | Recorded net | Added |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Frozen Joint | 1 | 4.266 | +105.642 | +101.129 to +109.103 | 33.121% | −20.474 | 0 |
| Frozen Joint | 2 | 4.253 | +105.720 | +100.805 to +109.120 | 33.116% | −7.600 | 2 |
| Same draws, Buy replaced by Direct | 1 | 4.266 | +121.637 | +116.874 to +125.083 | 33.311% | −20.415 | 0 |
| Same draws, Buy replaced by Direct | 2 | 4.253 | +121.697 | +116.694 to +125.109 | 33.306% | −7.636 | 2 |
| Lookup-only refit | 1 | 2.596 | +128.092 | +123.420 to +131.536 | 34.258% | −640.717 | 1 |
| Lookup-only refit | 2 | 2.596 | +128.136 | +123.224 to +131.549 | 34.253% | −244.266 | 0 |

Both net columns include the draw bill. The last two columns use the recorded draws. The range substitutes the least and most favorable observed command costs within each file, keeping the probabilities fixed. It measures sensitivity to the timing rotations. Actual draws can do much worse or much better. The first Joint distribution spans **−2,081 to +1,720** with zero chance of a tie.

**The positive expectation survives the cost of choosing.** Joint spent 15.937 on routing the 84 requests in each pass. After routing, a total sampling cost of 109.91 or 109.97 would exhaust the expected gain, about 3.44 per file. The observed average draw cost was 0.133. None of the 128 draws across the two methods and two measurements needed a retry.

**Buying reduced the return.** Removing purchases while preserving the expansion probabilities raised expected gain by 15.995 and 15.978. Even the lowest such estimate beats the highest Joint estimate in the same pass by more than 7.5. Changing the probabilities and using the cheaper three-branch draw improved it a little further. The favorable files still dominate. In the first pass `PicardLindelof` contributed +164.99 in expectation and `Energy` +161.32. Removing either file reverses the overall sign in both passes.

There is a short independent way to check the probabilities. Six files can trigger lookup and five *other* files can trigger Buy. Within a file, group all rules that activate the same resources. For each of the $2^{11}=2{,}048$ resulting patterns, sum both the smallest and the largest measured medians in each group and subtract the draw bill. In every case both bounds give the same sign. Multiply the group probabilities across files and sum over the positive patterns. In the first run, the probability of expanding on at least one of the two favorable files is 34.03%. The probability of also covering the other costs is 33.12%. The same check needs only 64 patterns when Buy is disabled.

**Both recorded Joint runs lost.** In the first, no file drew a rule that activated either resource there. In the second, expansion added one proof apiece on `Energy` and `SumIteratedDerivative`. Across those files and `OfDigits` it left too little to pay for the remaining work. Neither recorded run happened to buy. The small differences from the matched no-purchase runs reflect timing different tables that selected the same commands. Without measuring all five branches we would have learned very little about the contribution of buying.

These are two timings of the same 32 files. **Keep Direct as the default.** For a risk-neutral prover the lookup-only lottery merits a prospective test on independent files. Its live comparison was exploratory, and success on this panel depends on two files.

## Reproduction

For the empirical result use the [short replay](../examples/alternative_replay.py). It takes one CSV from the experiment, with one row per request across all seven panels. From the patched repository root run

```sh
python3 -B examples/alternative_replay.py /path/to/replay1/alternative/requests.csv
```

It uses the Python standard library. It reads the three command outcomes, bills, fees and signals. Each choice is refitted before scoring the final panel. [Tests](../examples/test_alternative_replay.py) change the final outcomes and omit the policy predictions to check that the refits stay fixed. Add `--match /path/to/replay1` to require agreement with the full experiment. Add `--lean` after building `examples.AlternativeCertificate`, `examples.RobustCertificate` and `examples.PureCertificate` to check the refitted optima. This is a replay of costs and decisions. Use the full benchmark to run Lean on the mathematical statements.

For the two-workload example, followed by the original training and validation workloads, run this from the [patched repository](LOGICAL_ACQUISITION.md#running-it) with its dependencies built.

```sh
python3 -B examples/robust_experiment.py demo
```

For the complete experiment the [driver](../examples/acquisition_study.py) invokes the [individual phases](../examples/robust_experiment.py). In each replay, `robust/fit.json` contains three games with 3, 4 and 6 panels. Each has both menus and both objectives. `robust/lock.json` records source and input hashes. `robust/policy.json` records the choices for deployment. Within a lottery, `actions` lists the action tables using 0 for Direct, 1 for Expand and 2 for Buy. Divide `mass` by its sum to get the probabilities. The same convention applies to `weights` for panels. `num/den` is the signed floor per file in **raw** heartbeats.

`robust/results.json` gives expected total gains in raw heartbeats and expected numbers of proofs added and lost. Fractions are exact. `robust/ceilings.json` is the separate calculation with access to all five deployment panels. To recompute on recorded trials use `python3 -B examples/robust_experiment.py verify /path/to/replay1` and repeat for `replay2`.

The deterministic and lookup-only checks use the same saved games. Run `lake build examples.PureCertificate examples.RobustCertificate` followed by `python3 -B examples/robust_pure.py demo` for the two-workload example and an intentionally rejected tree. The command `python3 -B examples/robust_pure.py verify /path/to/replay1` checks `robust/pure.json` and `robust/lookup.json`, then recomputes `robust/risk.json`. Each tree is either a workload index or a four-element list giving the signal and the Direct, Expand and Buy subtrees. Indices start at zero. The `joint` entries of `lookup.json` describe the comparison without purchases.

For the live cost check run `python3 -B examples/lottery_experiment.py compare /path/to/replay1 /path/to/replay2`. It reuses the tickets in `lottery/draws.json`, matches every command and reconstructs the exact five-branch expectation. Each `lottery/results.json` lists per-file bills, realized totals and expectations, all in raw units. The `average` and `risk` fields include the observed draw bill, recorded separately as `draw`. The `indices` array gives the original zero-based branch for every file in `lottery/lock.json` order. The accompanying archive includes `checks/check_lottery.py` for the independent enumeration. Run it with the unpacked directory as its only argument. The full `run` command draws new tickets. Expect the realized outcome to change from one run to another.
