# When to stop a proof search and when to buy a lemma

[Investigatory tree](LOGICAL_INDUCTION_TREE.md) · [A3 results](#a3-results) · [C1 results](#c1-results) · [Run and verify](#reproduce-and-check) · [First proof experiment](LOGICAL_INDUCTION_PROTOCOL.md#a2-is-there-room-on-real-proofs) · [Inside the running search](LOGICAL_RESIDUALS.md)

## Comparisons fixed before evaluation

Both experiments use checked Lean proofs. Work is raw heartbeats, reported in thousands (configured heartbeats). Wall time is secondary. A failed tactic consumes work and establishes no mathematical negation. Compare identities of accepted goals as well as counts. Use one median of three trials per goal in the original experiments. The six-route follow-up uses six trials to balance order. A second run of the same declarations tests reproducibility.

### A3. Can a learned stop rule save work at matched coverage?

Hold out whole Mathlib source files. Fit on eight files, select on five and test on ten, with fifteen goals per file. Keep all A2 files out of this split. After the cheap prefix fails, continuing tries `grind`. A positive label means that continuing produces a checked theorem. Only counts in the statement may control the learned rule. Exclude theorem and file names, proofs, times and outcomes from the inputs.

Fit depth-one and depth-two threshold trees. Maximize continuation work avoided subject to no lost training successes. Each stop leaf needs support in at least two files. Vary the minimum numbers of examples and files per stop leaf. Select on validation by minimizing lost successes, then maximizing avoided work, then preferring a smaller tree. Freeze the best nonconstant candidate for the experiment even if validation advises against deployment. Save thresholds, training summaries and hashes before test measurements.

Run the policy inside Lean. Charge feature extraction and inference. Compare with always continuing after the same cheap prefix, always stopping, the original single-command cascade and a single cutoff retaining all development successes. The cutoff comparison truncates the measured run and assumes free interruption. Deployment requires retaining every proof of the full cascade and saving work against it. Report the staged comparison separately. No training objective here guarantees zero losses on new files.

We also test whether paying to restart Lean is necessary. The learned tree uses only the statement, so its decision can be computed before the cheap prefix runs. Charge that cost on **all** goals, including cheap successes. Emit the ordinary fused tactic if the tree would continue and the cheap prefix alone otherwise. Use exactly the same frozen tree, goals, and reference. This implementation comparison was added after fitting and before inspecting held-out results. It cannot repair a lost proof caused by the learned rule itself.

### C1. Can an early purchase pay for later proofs?

Choose one of two binomial expansion lemmas, or buy nothing. Each purchased arm must construct and check its lemma before opening the target block. Charge setup once per block. Compare subsequent work against direct proofs, including relevance checks, failed rewrites and fallbacks. As a timing control, allow a policy to wait for a relevant target before choosing its lemma. Compare dense and sparse reuse and include a block without uses. The opportunity frequencies in this controlled workload are experimental inputs.

Write $S$ for setup, $D_i$ for direct costs and $L_i$ for live costs with reuse, already including retrieval. At identical coverage, buying breaks even on the first prefix with $\sum_i(D_i-L_i)\ge S$. Later irrelevant uses can reverse that inequality. If the arms solve different goals, report the gains and losses separately before assigning any value to an extra proof.

## A3 results

**Keep the single-command implementation for comparison. Reject the fitted rule for pruning.** It saves work at identical coverage on the original test. It loses twelve proofs on new statements chosen because the rule declines to search them.

### How the rule was learned

The [sample](../examples/stop_benchmark.py) contains 345 declarations from 23 pinned Mathlib files, all outside A2. Sample fifteen evenly spaced eligible one-line headers per file. The [replay](../examples/ProofBenchCore.lean) uses the command state just before each declaration, discards every trial and compares accepted types with the original kernel declaration after measurement. Earlier declarations in the file are available. The pre-declaration cursor in `Order/Defs/PartialOrder:79` was corrected to exclude a previous inline theorem from the attribute list. The selected statements stayed fixed.

The [Lean harness](../examples/StopBenchmark.lean) tries `rfl` and `simp`. A failure leaves a choice between stopping and paying for `grind`. Development always continues, so even the examples that a later policy would skip have measured labels and costs.

The [trainer](../examples/stop_policy.py) enumerates splits at observed values of 21 character counts. For each split it optimizes both children. Identical partitions use the earliest feature and threshold. Compare depths one and two and minimum stop-leaf support of 5 goals in 2 files, 12 in 3 or 25 in 4. The selected [model](../examples/stop_policy.json) has one split. **Allow `grind` exactly when the header contains at most one opening brace or square bracket in total.** The count includes set literals and notation. It does not parse binders.

| Split | Statements | Prefix misses | Rescued by `grind` | Misses the rule skips | Rescues lost |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fit, 8 files | 120 | 107 | 40 | 14 | 0 |
| Select, 5 files | 75 | 64 | 0 | 6 | 0 |
| Test, 10 files | 150 | 126 | 2 | 8 | 0 |
| Targeted challenge, 6 further files | 45 | 26 | 12 | 26 | 12 |

The first two rows score the frozen rule against fully observed continuation bills. The last two run it in Lean. Selection had **zero positive examples** to distinguish a safe rule from one that discards rare proofs. Recollecting development trials and fitting again produced the same policy bytes and cutoff.

### What the paid comparison shows

Charge the complete command, including failures and feature computation. The full cascade is `first | rfl | (solve | simp) | grind`. Restarting means a second theorem command from the same original state. Startup, source replay, controls, diagnostic logs and independent type checks are outside the meter. The cap is 200,000 configured heartbeats. No target was censored. The [analysis](../examples/stop_analysis.py) recomputes the fit from raw development data and checks each action against the frozen model.

| Implementation | Checked / 150 | Work | Of which decision | Difference from paired full cascade |
| --- | ---: | ---: | ---: | ---: |
| Full, staged experiment reference | 26 | 26,265.45 | 0 | — |
| Always restart on a miss | 26 | 29,718.84 | 0 | +13.15% |
| Decide after a miss, restart if allowed | 26 | 28,654.54 | 5.84 | +9.10% |
| Full, single-command reference | 26 | 26,266.84 | 0 | — |
| Decide up front, run one command | 26 | 25,333.33 | 6.85 | −3.55% |
| Cheap prefix only | 24 | 9,863.88 | 0 | Loses 2 |
| Fixed cutoff of 743, free interruption | 26 | 25,892.76 | 0 | −1.42% |
| Perfect knowledge of both outcomes and costs | 26 | 10,134.81 | 0 | −61.42% |

The last two rows are offline comparisons. The cutoff is the smallest whole configured heartbeat limit covering all development successes of the full cascade. Perfect knowledge chooses the cheaper measured action separately for each goal, subject to retaining every full success.

The staged rule saves 3.58% against always restarting. That saving is too small to recover the restart cost. Running the same tree up front suppresses `grind` on nine headers, one already solved by the prefix. Six actual stops were in `Order/Cofinal` and two in `Algebra/Order/Ring/Basic`. Both rescues, `Data/Nat/Bits:172` and `Algebra/Order/Group/Abs:72`, survived. Run two again saved 3.55% in one command and spent 9.09% extra with restarts.

**How surprising is zero loss?** Uniformly skipping eight of 126 prefix misses preserves both rescues with probability $\binom{124}{8}/\binom{126}{8}=87.66\%$. Uniformly withholding permission on nine of 150 headers gives 88.32% and an expected gross saving of 984.18, compared with the rule's 940.17 before charging for routing. This is a finite-population diagnostic. The experiment gives little evidence of predictive advantage over blind skipping.

### Where the rule breaks

The [challenge](../examples/stop_challenge.py) freezes six additional files and at most nine eligible statements from each with a count of at least two. It deliberately probes the suppressed region. Of 45 targets, the full cascade proves 31 and the policy proves 19. The 12 lost proofs split 5/5/2 across `Data/Set/Insert`, `Data/Set/Image` and `Data/Set/Operations`. The other three files lose none. Work falls from 5,460.71 to 2,597.55, at different coverage. Both runs agree on every outcome. The sample cannot estimate the frequency of loss across Mathlib.

[Membership survives insertion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Insert.lean#L56) is a small counterexample. Its two implicit arguments trigger the stop. All three full trials prove it and all three short trials fail. [A cofinality statement](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Cofinal.lean#L39) has the same count, yet neither method proves it. [Lean checks the conflict](../examples/Stopping.lean) and the price of distinguishing this pair.

### What the record must retain

[Stopping](../Rati/Bridge/Stopping.lean) treats a record as all the information a policy may see. Each group of goals with the same record must receive the same decision. Require the policy to preserve every full success. In hindsight, continue on the entire group if **any** goal needs it. Otherwise take the cheaper action for the group. This also covers cases where the short script is more expensive.

* `optimal` and `affordable_iff` give the exact budget for observation and inference. The best saving must cover this bill to win for every nonnegative assignment of values to proofs.
* `separates_iff` characterizes the records that attain the per-goal optimum. No group may contain both a strict reason to continue and a strict, safe reason to stop. Ties can join either side.
* `refine_le` proves that finer records can only increase the attainable saving before observation costs.

[Independent Lean replay](../examples/DecisionReceipts.lean) applies the optimum to paired short and full bills. The combined column pools the two samples solely to expose collisions.

| Free record | Test saving | Challenge saving | Combined saving | Distinct records on 195 goals |
| --- | ---: | ---: | ---: | ---: |
| Boolean output of the fitted tree | 940.17 | 0 | 0 | 2 |
| Exact brace and bracket count | 4,066.06 | 562.17 | 3,688.05 | 6 |
| All 21 statement counts | 16,132.03 | 1,601.19 | 17,733.21 | 184 |
| Goal identity | 16,132.03 | 1,601.19 | 17,733.21 | 195 |

The gate loses every safe saving on the pooled sample because **both** branches contain rescues. Exact counts preserve some opportunities. The full vector almost identifies every goal, so its perfect hindsight performance says little about transfer. The next test should include positive continuations at validation time and reserve fresh families with substantial demand for the last tactic.

## C1 results

**Buy when the work a lemma can replace covers setup and use, at the coverage the task requires.** The number of future uses alone fails even on small algebraic examples. On real statements, two methods with similar purposes can prove different things.

### Controlling reuse

[Four blocks](../examples/reuse_benchmark.py) contain eight integer identities each. Direct search uses `ring_nf`. The [paid arm](../examples/ReuseBenchmark.lean) proves the general fourth- or fifth-power expansion with `ring_nf` before reading the targets. A left-side scan looks for the degree. On a matching slot try `rw`, otherwise fall back to direct search. In each dense block the right sides of targets 4 and 8 reverse term order, so both attempted rewrites fail. Every successful rewrite has a kernel dependency on the new theorem. No target result is carried forward.

Charge setup once per block. Include scanning, lookup, attempted rewrites and any fallback on the untouched original state. Keeping a paid declaration in that fallback state could change the bill even when it was never used. All four arms, including the one that waits, proved every target. Two fresh processes gave the same median heartbeat totals.

| Block | Purchase | Setup | Successful rewrites | Direct work | Total saving | Sustained break-even |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Dense fourth powers | Fourth | 1,012.84 | 6 | 13,647.56 | +3,712.13 (27.20%) | Target 2 |
| Dense fifth powers | Fifth | 1,393.25 | 6 | 19,551.67 | +5,246.78 (26.84%) | Target 2 |
| Sparse | Fourth | 1,012.84 | 1 | 9,761.99 | +402.42 | Target 7 |
| Sparse | Fifth | 1,393.25 | 1 | 9,761.99 | −56.02 | Never |
| Neither power | Fourth | 1,012.84 | 0 | 7,391.99 | −1,012.92 | Never |
| Neither power | Fifth | 1,393.25 | 0 | 7,391.99 | −1,393.33 | Never |

The first dense quartic rewrite saves 910.97, leaving 101.87 of setup unpaid. The single sparse quartic hit replaces a more expensive direct proof and saves 1,415.33 before setup and the other seven scans. Sparse fifth-power reuse saves only about 1,337.30 on its hit against a setup of 1,393.25. [The analysis](../examples/reuse_analysis.py) records every prefix, including later reversals, and the maximum additional fee the batch can afford.

### Buying before the targets arrive

Suppose the next block is either the matching dense block with probability $p$ or the unused block. A fourth-power purchase beats passing when $p>1{,}012.921/(3{,}712.130+1{,}012.921)$, about **21.44%**. The corresponding fifth-power threshold is **20.98%**. These probabilities describe two hypothetical demand mixtures. No frequency estimate from Mathlib is assumed.

If each of the four constructed blocks is equally likely, the best fixed choice is the fifth power. It saves 601.03 per block in expectation. Waiting and filling the slot at the first matching degree saves 2,225.70 including detection and setup. This policy commits to the fifth power too early in the sparse block. A free look at the first target, then buying a matching lemma or passing, would save 2,239.73.

**The first degree identifies the block** on these four schedules. An informed buyer who sees a square first can infer the sparse schedule and buy the fourth-power lemma. This raises the expected saving to 2,340.33, exactly the value of full announcement. The gap of 100.61 is the cost of the matching heuristic. The maximum price worth paying for this announcement over the best hidden choice is 1,739.31.

For a less informative clue, reveal the degree of one uniformly sampled future target without its index. Keep the block order unchanged. Now every signal is compatible with two blocks. Under the same uniform prior the best rule buys the matching lemma on a 4 or 5 and passes otherwise. It saves 2,250.55 on average, valuing this clue at 1,649.53. These are exact counterfactual calculations from fixed-arm bills. Neither calculation charges for computing the decision.

### A natural block of twelve Mathlib statements

Freeze the state immediately before [`List.rotate_eq_rotate'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Rotate.lean#L102). Buy the checked proof of the bridge between `rotate` and `rotate'` under a fresh name. Use the next twelve consecutive statements, with no intervening declarations, original names or proofs supplied to the tactics. [Source replay](../examples/SourceReuse.lean) independently checks every statement type against the original, even on failures. Setup of 72.94 pays for elaborating and checking a supplied derivation. The experiment does not measure finding it.

| Original protocol | Checked / 12 | Total work, run 1 | Total work, run 2 |
| --- | ---: | ---: | ---: |
| Direct cascade | 0 | 1,536.14 | 1,536.16 |
| Unfold `List.rotate` in `simp_all`, then direct on failure | 3 | 2,557.11 | 2,557.19 |
| Use the paid helper in `simp_all`, then direct on failure | 5 | 1,366.92 | 1,366.93 |

All five paid proofs reference the new lemma. Compared with direct search the purchase saves 169.23 including setup. That is also the margin left for discovery or other unpriced costs at a zero prize for extra proofs. Compared with unfolding it gains `rotate_cons_succ`, `length_rotate` and `rotate_rotate`, loses `rotate_eq_drop_append_take_mod` and keeps `rotate_length` and `rotate_length_mul`. No uniform verdict over all nonnegative values for individual proofs can ignore the loss.

### Can we retain all six?

After seeing those outcomes, [combine the tactics](../examples/source_reuse.py) in one Lean command. Give each of six routes every position once, with six trials per target, and report the sum of medians. Charge the same setup once whenever the helper is offered. Each route backtracks on failure, including the cost of that failure.

| Order in one command | Checked / 12 | Work, run 1 | Work, run 2 |
| --- | ---: | ---: | ---: |
| Direct | 0 | 1,536.23 | 1,536.24 |
| Unfold → direct | 3 | 2,406.28 | 2,406.28 |
| Helper → direct | 5 | 1,285.23 | 1,285.23 |
| Helper → unfold → direct | 6 | 1,749.06 | 1,748.97 |
| Unfold → helper → direct | 6 | 2,252.57 | 2,252.58 |
| Helper → unfold, stop | 6 | 1,184.57 | 1,184.57 |

Trying the helper first saves 22.35% against the reverse order for the same six proofs. Keeping the final direct fallback costs another 564.49 in run one. Removing it saved 32.27% on this already inspected block. This is a hindsight control. This comparison motivated the prospective transfer test below. The private lemma remains visible during backtracking in a shared command, so the cost difference from the original protocol includes a change of environment.

### Testing the stopping decision on four new blocks

After the rotation comparison, fix [four other files](../examples/reuse_transfer.py) and the next eight consecutive theorems after each proposed lemma. The files were selected deliberately by topic and available headers. Keep all six routes, pay for each supplied helper once per block, and freeze the original state before the helper. The outcomes below are from fresh trials on these 32 statements. We did not fit a new model or use the A3 character count to make these decisions.

For the purchase contrast, the baseline tries unfolding and then direct search. The buyer tries the helper first, then exactly those two steps. For the stopping contrast, remove only the last direct search from the buyer. The number of uses counts successful proofs referring to the helper, including via fresh private declarations generated by the simplifier.

| Helper | Setup | Uses | Baseline solves | Buyer solves | Work saved by buying | Proofs lost if stopping |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `Finset.mem_powerset` | 171.74 | 2 | 1 | 3 | +762.93 | 1 |
| `Finset.mem_range` | 20.94 | 2 | 5 | 5 | −123.72 | 1 |
| `Nat.count_eq_card_filter_range` | 38.93 | 0 | 1 | 1 | −623.59 | 0 |
| `Set.piecewise_eq_of_mem` | 23.92 | 0 | 2 | 2 | −434.24 | 0 |
| **All four** | | **4** | **9** | **11** | **−418.62** | **2** |

The range helper proved two goals that unfolding already handled. The powerset helper proved two additional goals (`empty_mem_powerset` and `mem_powerset_self`). This is why counting proof references alone would price these purchases incorrectly.

* **Buying.** Giving each block equal weight, always buying before unfolding costs 418.62 extra in total and retains every baseline proof. A common prize of **209.31 per additional proof** breaks even. Without the unfolding alternative, buying before direct search adds four proofs for 1,406.41 extra. Its break-even prize is 351.60.
* **Ordering.** When using both methods, trying the helper first uses 6,881.31 against 7,603.40 for unfolding first. All eleven identities agree. The order advantage reverses in the two blocks without a use.
* **Stopping.** Omitting the final search saves 3,006.10 but loses `Finset.powerset_empty` and `Finset.range_one`. The last search pays for itself at 1,503.05 per recovered proof. Stopping and the unpaid baseline each solve nine goals, **different sets of nine**.

Both runs agree on every solved identity and helper dependency. The second run gives break-even prizes of 209.40 for buying and 1,503.10 for the final search. In the instrumentation pilot we encountered an alternate spelling of a stalled simplification and untyped binders that required inference from the statement body. We corrected both, then traced indirect references through generated simplifier lemmas and reran the full blocks. No helper, header, order or target was replaced. The only prices inferred here are conditional on these bills and the stated demand assumptions.

## From measurement to a reusable concept

[The purchase theorem](LOGICAL_INDUCTION_FRONTIERS.md#a-record-for-choosing-whether-to-buy) gives the exact distinction between storing a useful fact for one distribution of goals and retaining the capacity to buy optimally under many possible futures. Its inputs are measured or assumed ledgers. The theorem certifies how to decide from those inputs. It does not certify the distribution, predict future bills or guarantee that the trained policy transfers.

## Reproduce and check

Run from the repository root with Python 3.10 or newer, the pinned Lean toolchain and Mathlib at [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). No Python ML packages are required. The [driver](../examples/logical_decisions.py) builds the source modules and audit targets, collects one complete experiment in a fresh directory, then independently recomputes the report. Use a second fresh directory for a repeat.

```sh
python3 -B examples/logical_decisions.py build
r="$(mktemp -d)/decisions"
LEAN_NUM_THREADS=1 python3 -B examples/logical_decisions.py run "$r"
python3 -B examples/logical_decisions.py verify "$r"
A3_RESULTS="$r/a3" C1_RESULTS="$r/c1" SOURCE_RESULTS="$r/source" \
  COMBINED_RESULTS="$r/combined" TRANSFER_RESULTS="$r/transfer" \
  python3 -B -m unittest discover -s examples
```

`verify` needs the pinned modules and sources. It checks the frozen fit, split, file hashes, rotations, controls, bill arithmetic, source plans and the JSON report without repeating tactic search. [Lean](../examples/DecisionReceipts.lean) reads the raw single-command and challenge trials and recomputes the information bounds and all twelve purchase paths. These arithmetic checks take the recorded trials as input. Run `run` for fresh kernel receipts.

* `a3/frozen/selection.json` retains every fitted candidate, the choice, the cutoff and development hashes. `a3/test1` holds both implementations on identical goals. `challenge` holds the supplementary sample. The driver stops before test if a refit differs from the published policy. A different experiment can pass its own frozen policy to [the harness](../examples/stop_benchmark.py).
* `c1` contains the generated offers, blocks and all charged stages. `source` and `combined` hold the original and follow-up rotation experiments. `transfer` holds all four fresh blocks. `report.json` contains per-file summaries, lost identities, timing, all reuse prefixes, thresholds, the offline cost estimates and measured routes.
* The driver checks the original command-line outputs. To inspect the tables or fit again from saved measurements, use the individual commands below.

```sh
python3 -B examples/stop_policy.py "$r/a3" --out "$r/refit"
cmp "$r/refit/policy.json" "$r/a3/frozen/policy.json"
python3 -B examples/stop_analysis.py "$r/a3" "$r/a3/test1"
python3 -B examples/reuse_analysis.py "$r/c1"
python3 -B examples/reuse_analysis.py "$r/c1" --signals
python3 -B examples/source_reuse.py verify --out "$r/source"
python3 -B examples/source_reuse.py verify --combined --out "$r/combined"
python3 -B examples/reuse_transfer.py verify --out "$r/transfer"
lake env lean --run examples/DecisionReceipts.lean \
  "$r/a3/test1/single_test.jsonl" "$r/challenge/trials.jsonl" "$r/c1/c1.jsonl"
```
