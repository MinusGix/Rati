# Can learning pay for its own computation?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Limits and extensions](LOGICAL_INDUCTION_FRONTIERS.md)

## 0. The replay contract

Run from the repository root with Python 3.10+ and the pinned Lean toolchain.

```sh
lake build examples.LogicalLearningAudit examples.ProofBenchmark examples.ProofReceipts
python3 -B -m unittest discover -s examples
python3 -B examples/acquisition.py
python3 -B examples/acquisition.py --trace /tmp/uniform.json
python3 -B examples/acquisition.py --trace /tmp/focus.json --case skew --budget 8
python3 -B examples/acquisition.py --verify /tmp/uniform.json
python3 -B examples/acquisition.py --verify /tmp/focus.json
```

[The Lean audit](../examples/LogicalLearningAudit.lean) checks axiom dependencies for the formal results and runs the checked examples when it builds them. The proof-search runner is separate instrumentation. [A2 below](#reproduce-the-proof-measurements) has the full command sequence.

The runs test different parts of one protocol. A1 logs a complete purchase and forecast sequence with free inference and no critics. A2 measures the cost of obtaining a proof receipt from a saved Lean state. B1 runs a checked market with history-dependent critics on small examples. [A3 and C1](LOGICAL_DECISIONS.md) fit a stopping policy, test it under a change in demand and price reuse of checked proofs. Combining a live search, a trained buyer and a checked market under one clock remains [J](LOGICAL_INDUCTION_TREE.md#j-when-to-rejoin).

Freeze the claim, its payoff, the allowed evidence, the deadline and the charging rule before running a policy. Give each report a request time, a release time and a verifier. An outstanding search gives no answer yet.

| Order | Record for independent replay |
| --- | --- |
| 1. Observe | Public history up to this point, previously published quotes, remaining resources, available reports and their certificates. |
| 2. Choose | Policy version, seed, requested computation, cost and its earliest possible release. Mark any randomized audit and log the probability of choosing each action. |
| 3. Predict | Query, raw prediction, exact rational proposal, active claims, critic identities, their budgets and the permitted observations each used. |
| 4. Publish | Joint valuations considered, worst firm profit, bound, edits, final quote or deadline miss. Charge search, inference and checking separately. |
| 5. Reveal | Independently verified result, time and affected claims. Score the saved forecasts before training. Append the released report for subsequent decisions. |

Repeat steps 1–5 for intermediate questions. Release bought evidence before the **later** target query. During replay, substitute two incompatible futures after an identical public prefix and fix the random bits. Requests, proposals and publications up to the split must agree. Also permute symbol names and deliberately expose one future label in a separate positive control to check that the leakage test can fail.

[`passes_iff`](../Rati/LogicalInduction/FirmCheck.lean) recomputes the budgeted firm's orders at the proposed price and checks profit at most $2^{-(n+1)}$ in **every jointly plausible valuation**. [`li_of_passes`](../Rati/LogicalInduction/Proposer.lean) needs the bound every day with a covering enumeration. A sampled set of worlds or a successful finite replay establishes less. A timeout counts as a missed deadline. Report coverage and loss with an explicit fallback (initially ½ for scoring). A fallback still needs its own check to count as certified publication.

If exhaustive rational search dominates, compare warm starts and restricted solvers against the exact checker on the *same* histories. [Scalar bisection](../Rati/LogicalInduction/DefensiveLI.lean) applies under its Lipschitz assumptions. Preserve the checker as the acceptance test. [Graded execution](../Rati/LogicalInduction/GradedProposer.lean) also needs a way to decide which tuples of payoff bins are realizable together.

## A1. When nine purchases beat none

In the [eight-symbol language](LOGICAL_LEARNING.md#one-label-can-change-an-entire-language) a question is a parity vector $x$ and its answer is $b+\theta(x)$ over $\mathbb F_2$. The anchor reveals $b$. Comparing two words reveals one linear constraint on $\theta$. Start with all 512 combinations of a linear rule and an anchor bit equally likely. Offer one anchor and eight coordinate comparisons at $1/64$ apiece in squared-error units. A purchased answer arrives on the next tick. The buyer can stop at any point. Unless specified otherwise the final target arrives **after** the buyer stops.

[The executable buyer](../examples/acquisition.py) compares four policies. Abstention pays nothing. Greedy compares the next purchase with stopping. The fixed bundle buys in menu order, anchor first, until time runs out. The planner recursively compares stopping and every remaining offer, preferring to stop on a tie. All four use the [same learner](../examples/concept_training.py). Only the final target Brier loss and the reports purchased count towards the score.

Before an anchor the answer is fair. After an anchor and $r$ independent comparisons, exactly $2^r$ of 256 questions are determined. All others remain fair. Under uniform demand the net benefit over abstaining is

$$
G(r)=\frac{2^r}{1024}-\frac{r+1}{64}.
$$

A single comparison loses $1/64$ and the anchor alone loses $15/1024$. Both look useless to the greedy buyer. An anchor and seven comparisons tie abstention. The ninth purchase makes the whole bundle profitable.

### Exact results

Each cell gives mean purchases and net benefit over a forecast of ½. The abstaining policy always gives $(0,0)$.

| Demand and offers | Cap | Greedy | Fixed bundle | Planner |
| --- | ---: | ---: | ---: | ---: |
| Uniform | 8 | 0, 0 | 8, 0 | 0, 0 |
| Uniform | 9 | 0, 0 | 9, 7/64 | **9, 7/64** |
| Repeated direction | 8 | 0, 0 | 8, −63/512 | 0, 0 |
| Repeated direction | 9 | 0, 0 | 9, −71/512 | 0, 0 |
| Half uniform, half first direction | 8 | 0, 0 | 8, 1/16 | **2, 97/1024** |
| Half uniform, half first direction | 9 | 0, 0 | 9, 7/64 | **9, 7/64** |
| Uniform target disclosed early | 8 | 1/256, 15/16384 | 8, 0 | 1271/256, 2809/16384 |
| Uniform target disclosed early | 9 | 1/256, 15/16384 | 9, 7/64 | 5, 11/64 |

Each score averages over the 256 possible targets with the specified weights. A representative hidden world suffices for these policies. Translating the compatible affine space may flip known answers, yet their squared error stays zero. Every other prediction is ½. This also explains why the planner needs the **span** of purchased directions but can ignore the observed bit values when deciding what to buy.

[The tests](../examples/test_acquisition.py) independently count compatible worlds for every one of the 512 purchase subsets under uniform, repeated and skewed offers and compare against the planner for caps zero through nine. They also test conflicting futures, a deliberate leak, symbol renaming, a bad teacher, changed release times and both sides of the optimality thresholds.

### Where the optimal purchase changes

Let demand be uniform with probability $1-a$ and concentrated on the first basis vector with probability $a$. For an anchored span of positive rank $r$, the best direction set includes that vector. Its net value is

$$
(1-a)2^r/1024 + a/4 - (r+1)/64.
$$

For fixed $a$ the increments are nondecreasing, so **only the endpoints** of the affordable positive ranks need comparison. The anchor alone is unprofitable. The two-report bundle is worth $(127a-15)/512$. At the eight-report deadline it competes with $a/8$ from buying eight, and wins when $a>5/21$. At the nine-report deadline it competes with $7/64$ from buying all nine, and wins when $a>71/127$. Thus $a=1/2$ gives a genuine reversal when the deadline moves by one report.

If the target is known before purchase, include exactly the directions in its support and the anchor whenever they fit. Under uniform demand the required number is one plus a binomial variable with eight trials and probability ½. At cap eight, only the all-ones target is unaffordable. The mean purchase count is $5-9/256=1271/256$, giving net $255/1024-1271/16384=2809/16384$. This is a different information problem from a policy that chooses its reports before the target arrives.

**Scope of the proof.** [`Acquisition.net_eq`](../Rati/Bridge/Acquisition.lean) derives the formula for the actual trained readout from [`value_of_anchor`](../Rati/Bridge/ConceptTraining.lean). `at_eight` and `at_nine` prove the thresholds including the ties. `Optimal.beats_policy` bounds every affordable choice of terminal set, even a set depending on the hidden world. This comparison fixes the trained forecast, eight coordinate offers and a target distribution independent of the purchase transcript. [Lean checks examples](../examples/Acquisition.lean) for uniform and skewed demand. The repeated-direction and early-target controls are separate executable checks.

**Decision.** A credit signal based only on the next report misses the gain. Test reusable evidence across several later questions before increasing model capacity. Keep an early-target control to separate reuse from selecting a proof for a known goal.

## A2. Is there room on real proofs?

**At the four planned deadlines a fixed cascade solves all 19 of the 60 held-out tasks that anyone in this menu can solve.** The much larger opportunity concerns the cost of trying to solve the other 41.

### The experiment

The [earlier feasibility probe](../examples/proof_probe.py) found 33 successes among 87 eligible [Finset.Card](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Card.lean) statements. A fixed `rfl → grind` cascade matched the best single tactic chosen per goal. That probe motivated stronger baselines and direct cost measurements. It does not enter either split.

[The new benchmark](../examples/proof_benchmark.py) freezes ten evenly spaced eligible headers in each of ten source files at [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib). All paths end in `/Basic.lean` except `Logic/Relation.lean`.

| Split | Families | Goals |
| --- | --- | ---: |
| Development | Data/List, Data/Int, Data/Prod, Data/Bool | 40 |
| Held out | Data/Set, Data/Fin, Algebra/Group, Topology, Logic/Relation, Data/Option | 60 |

[The Lean runner](../examples/ProofBenchmark.lean) uses the [shared replay code](../examples/ProofBenchCore.lean) to process each source file in order. Immediately before a sampled declaration, each action starts from the same saved command state and receives the statement under a fresh name. It cannot use that declaration's proof or name. Earlier declarations and imports are available as in ordinary development. Acceptance requires a theorem in the kernel environment without errors or placeholders. After timing, the runner compares the parsed header with the original and every accepted type with the source theorem. An unexpected diagnostic or mismatch fails the run.

* Try `rfl`, `simp`, `grind`, `first | rfl | grind` and `first | rfl | (solve | simp) | grind`. A cascade pays for unsuccessful branches under one cap. `solve` ensures a partial simplification leaves the fallback available.
* Run three rotations of the action order per goal, one Lean worker, a 200,000 configured heartbeat limit per attempt. One configured unit is 1,000 raw heartbeats. Measure dispatch, parsing, elaboration, tactic search, kernel checking and receipt. Exclude process startup, source replay, controls, diagnostic formatting, statement comparison and logging.
* A deadline scores a receipt **already present by that cost in this run**. Use the median of three completion costs, counting misses as infinity. Reject inconsistent repeat statuses. For work, charge the median measured cost capped at the deadline, including failed searches. A cap censors eventual solve time.
* [The analysis](../examples/proof_analysis.py) picks one method separately at each deadline on development data. Maximize solved count, break ties by total charged work, then use the method order above. Save the choice before scoring the six held-out files. Compare it with three hindsight ceilings, one fixed method for the whole test split, one per file, and one per goal. All three assume knowledge of the held-out outcomes and free selection.

Each of two isolated runs contains 1,500 measured attempts and 600 controls. Controls exercise a trivial truth, `False`, an intentionally tiny cap and a failed first branch followed by successful search. Both runs passed the controls and agreed on every measured action's success or failure. This is a repeatability check on the same sample. The files share imports and the header filter is sensitive to layout and inline proof formatting. Six related files give limited evidence about future projects.

### Results and the decision about training

The planned deadlines were 2,000, 10,000, 50,000 and 200,000 configured heartbeats. At all four, the three-step cascade won on development (18/40). Held-out counts were 8 for `rfl`, 10 for `simp`, 13 for `grind`, 16 for the two-step cascade and **19** for the three-step cascade. That last count splits into 7, 2, 4, 1, 0 and 5 successes in the file order above.

The shorter budgets below are exploratory, chosen after a development pilot. Compare the score of the development winner with the best fixed method to isolate the cost of choosing the wrong fixed action. All counts are out of 60 in both runs.

| Configured heartbeats | Development choice | Its score | Best fixed | By file | By goal |
| ---: | --- | ---: | ---: | ---: | ---: |
| 10 | `simp` | 0 | 0 | 0 | 0 |
| 25 | `simp` | 2 | 6 | 6 | 6 |
| 50 | Three-step cascade | 9 | 9 | 9 | 9 |
| 100 | `grind` | 8 | 13 | 13 | 14 |
| 250 and 1,000 | Three-step cascade | 19 | 19 | 19 | 19 |
| Each planned budget | Three-step cascade | 19 | 19 | 19 | 19 |

At 100 the apparent gain is six extra goals. Five come from choosing a better fixed method. Only [Set.Basic line 599](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Basic.lean#L599) adds coverage over the best fixed baseline. The paired family bootstrap gives a descriptive 95% range of 3–9 extra goals over the development winner. It resamples six whole files with replacement and counts all $6^6$ possibilities. That interval concerns the six-goal difference. It says little about the one-goal difference.

Coverage can change only at a successful completion. Scanning every such median in raw heartbeats, the maximum gain from perfect per-goal selection over the best fixed method at the same deadline was **3/60**. Over the best per-file selection the maximum was **2/60**. Both maxima are exploratory. Wall-clock cutoffs were less stable. At 10 ms the development choice solved 10 and 12 tasks in the two runs and per-goal hindsight solved 14 and 15.

### Where the work went

Compare at the full heartbeat cap and at 100 ms, both of which give 19 successes. Separate two savings estimates. Each divides by **all 60 incoming queries** to account for a selector that must run even on the hard ones.

| Hindsight substitution | Configured heartbeats per query, runs 1 and 2 | Milliseconds per query, runs 1 and 2 |
| --- | ---: | ---: |
| On the cascade's successes, use the fastest successful action | 3.451 and 3.451 | 0.329 and 0.236 |
| On goals where all actions miss, pay for the cheapest completed or capped try | 56.750 and 56.752 | 5.304 and 5.289 |

The second line is a separate, post-hoc diagnostic. The fixed cascade spent about 4,315 of 5,892 configured heartbeats on the 41 unsolved tasks. In hindsight, a single cheap tactic on each of those would have spent about 910. This comparison charges an attempt even on every miss and leaves the successful cases untouched. Neither estimate measures a trained policy or pays for deciding which action to run. An error that abandons a solvable goal can reduce coverage.

**Can a fixed stop time recover those savings?** As a post-hoc check, tighten the three-step cascade to the smallest whole heartbeat deadline retaining all its development successes. Both runs give 152. On the held-out files this saves about 20% of the work but drops four proofs, two from Group, one from Fin and one from Set. The shortest fixed cutoff retaining all 19 held-out successes is 239 in hindsight. This reduces charged work from about 5,892 to 5,446 configured heartbeats, a saving of 7.6%. That second cutoff uses test outcomes. Both calculations truncate recorded prefixes and ignore the cost of interrupting a running process.

**Decision.** Pause A3 for extra coverage on this menu at the planned deadlines. For throughput, take a fresh split and first ask whether a cheap rule can stop an expensive continuation without losing solves. Compare with the full cascade and a fixed cutoff, charge every failed branch and the decision itself, and report lost goals explicitly. For additional successes, test [C1](LOGICAL_INDUCTION_FRONTIERS.md#c1-what-forces-a-distinction) by paying once for a reusable lemma, then comparing several later goals with and without access to it. The current experiment gives no causal evidence of lemma reuse.

### What a critic may infer

The operational event is “this search returns a checked proof by budget $h$.” A failed search supplies no refutation of the theorem. The event at $h$ implies the event at $H\ge h$ for two prefixes of the **same** run with a retained receipt. Restarting a heuristic at a larger cap can change its behavior. A union of two successful searches also differs from a cascade sharing one budget.

[`SearchDeadline.bounded_reversals`](../Rati/LogicalInduction/SearchDeadline.lean) proves a consequence for [B1](LOGICAL_INDUCTION_FRONTIERS.md#b1-choice-from-the-past). A registered critic chooses the run and both deadlines from past prices. On a protected stream with a plausible world each day, the positive part of the short-minus-long price difference has bounded cumulative square. [An executable example](../examples/SearchDeadline.lean) uses two synthetic runs to show how the first correction redirects the second test. For the geometric construction, the [finite bound](LOGICAL_INDUCTION_FRONTIERS.md#what-can-we-certify-after-a-finite-run) limits the first critic to at most 47 selected reversals of size at least ½ across any checked prefix with a plausible world at its end. With otherwise idle traders the example also has [a daily bound from day three](LOGICAL_INDUCTION_FRONTIERS.md#can-we-bound-the-date-of-the-last-large-mistake). A separate fixed enumeration with one losing buyer permits a ½ reversal arbitrarily late. The proof assumes the receipt semantics. It does not verify the Lean instrumentation or require that every daily price already respects the ordering.

[`Receipt.median_iff`](../Rati/LogicalInduction/SearchDeadline.lean) also verifies the three-repeat convention. A median receipt arrives by the deadline exactly when at least two repeats succeed in time. This is a summary statistic of three runs. A sequential execution of all three would have a different cost. [An independent Lean replay](../examples/ProofReceipts.lean) recovered the Python counts for every method and the per-goal oracle from the original observations at all sixteen deadlines, on both splits of both runs. The checker also verifies the raw clock units. Altering a coverage count or treating raw heartbeats as configured ones caused it to reject the summary.

### Reproduce the proof measurements

Use an idle machine for timings. Make a fresh output directory per run and inspect the development choices before scoring the test families.

```sh
export LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
lake build examples.ProofBenchmark examples.ProofReceipts $(python3 -c 'from examples.proof_benchmark import SOURCES; print(" ".join("Mathlib."+f.replace("/",".") for _,f,_,_ in SOURCES))')
r=$(mktemp -d)
python3 examples/proof_benchmark.py manifest > "$r/manifest.jsonl"
python3 examples/proof_benchmark.py dev --out "$r"
python3 examples/proof_analysis.py "$r/a2_dev.jsonl" --json > "$r/frozen_dev.json"
python3 examples/proof_benchmark.py test --out "$r"
python3 examples/proof_analysis.py "$r/a2_dev.jsonl" "$r/a2_test.jsonl"
python3 examples/proof_analysis.py "$r/a2_dev.jsonl" "$r/a2_test.jsonl" --json > "$r/analysis.json"
python3 examples/proof_analysis.py "$r/a2_dev.jsonl" "$r/a2_test.jsonl" --frontier > "$r/frontier.csv"
python3 examples/proof_analysis.py "$r/a2_dev.jsonl" "$r/a2_test.jsonl" --cutoffs > "$r/cutoffs.json"
lake env lean --run examples/ProofReceipts.lean "$r/a2_test.jsonl" "$r/analysis.json"
```

The JSONL rows retain source digest, line, method, repetition, position, cap, status, diagnostic, raw heartbeats and nanoseconds. Control rows are separate. The analysis checks the frozen sample against the local Mathlib source, verifies complete rotations and refuses duplicate or inconsistent outcomes. The JSON summary reports raw work units and the divisor `unit` to convert to configured heartbeats or milliseconds. The CSV contains every distinct successful median and the three hindsight coverage counts.

## A3. What to train

**First run complete.** [A3 results and reproduction](LOGICAL_DECISIONS.md#a3-results) show why matching the accepted set on the original test did not justify pruning. The [finite bound](../Rati/Bridge/Stopping.lean) distinguishes losses from merging different goals and losses from a poor rule on a given record.

Train three components separately so a gain has an identifiable cause.

| Component | Start with | Escalate when |
| --- | --- | --- |
| Probability of a checked result | Constant and family frequencies, then a linear model of syntax, available lemmas and budget | Errors persist on unseen compositions. Compare a small expression-tree encoder with the same inputs and training allowance. |
| Reusable representation | Exact elimination or a context table wherever available | Compare a frozen learned encoder plus rational readout against joint training. Hold out longer continuations and rename symbols. |
| Purchase policy | Fixed cascade, greedy information gain and short-horizon planning | Fit the value of a sequence of requests when A1-style delayed gains remain. Charge for evidence that helps only a later query. |

Use binary Brier loss on settled labels. Add a separate training term for each certified inequality $a\cdot v\le c$, namely $\lambda\max(0,a\cdot p-c)^2$. Train once with labels only, once with relations only and once with both. Compare with and without publication corrections. Count verified proofs and requests alongside raw loss, published loss, edit size, peak memory and latency. Report the results by budget and unseen family. A better score after repair alone credits the checker.

**Exact guarantee available now.** For the [fixed affine readout](../Rati/LogicalInduction/SharedFeatures.lean), project the rational update onto the parameter box. With $k$ simultaneous tests and pulled-back directions $g$, enforce $k\lambda\lVert g\rVert^2\le1$ per test. The cumulative raw relation loss is at most $2D_0+4L(r)$ for a fixed in-box comparator $r$, where $D_0$ is initial squared distance and $L(r)$ its loss. [`corrected_loss`](../Rati/LogicalInduction/CertifiedTraining.lean) adds an explicit dependence on changes to tested portfolios. Neither bound controls arbitrary neural features changing during training. A neural proposer can still submit rational candidates to the same checker.

For delayed labels compare against a [delayed-feedback baseline](https://proceedings.mlr.press/v28/joulani13.html). Audit a random subset of unchosen actions with logged nonzero probabilities and a separate, equal audit budget. Keep those outcomes hidden from the policy until the agreed release time. When full outcomes are available, check estimates against them first. If the learner steers future evidence, move to [D](LOGICAL_INDUCTION_FRONTIERS.md#d1-receipts-before-reflection) before interpreting the score.
