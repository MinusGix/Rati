# A3 and C1. What is left after simplification?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Results](#what-the-tree-learned) · [Purchases](#buying-before-the-block-is-known) · [Rewriting and reuse](LOGICAL_REWRITES.md) · [Generating lemmas](LOGICAL_BOUND_CONCEPTS.md) · [Reproduce](#reproduce-and-check)

**Keep a fallback.** A trained decision inside Lean saved 8.1% while retaining 81 of 81 available proofs on held-out files. On a separate sample targeted at the decision it dropped half the available proofs. Two pairs of indistinguishable inputs led to more productive experiments. Changing which goal the fallback sees added three proofs on 192 new statements. A generated join lemma saved 21.6% at matched coverage when the right hints were supplied together. Searching all smaller subsets almost exhausted the margin. [Finding the three rules by type](LOGICAL_REWRITES.md#finding-the-hints-by-type) saved 21.8% including local retrieval. With the candidate statement also hidden, [generating a rule for the first requested operation](LOGICAL_BOUND_CONCEPTS.md) saved 12.4% against a filtered reference.

A failed simplification can reveal a smaller expression, or leave the goal alone. Can that distinction tell us when the next tactic is worth running? The [earlier rule](LOGICAL_DECISIONS.md) discarded proofs in a targeted test. The primary criterion here is to retain **every** success of the full route on new files and spend fewer raw Lean heartbeats in total. A rule that fails the first condition is unsuitable for lossless pruning even if it saves work.

## Test plan

* [Ordinary declarations](../examples/residual_sources.py) use `rfl`, then `simp`, then `grind`. There are 178 training, 108 validation and 211 test statements from 28 fresh Mathlib files. The sampler reserves up to six places per file for the earlier stop region when possible.
* [Reuse blocks](../examples/residual_blocks.py) buy a supplied proof once. Each later goal starts from the same pre-helper snapshot plus the checked helper. Try `simp_all` with the helper, then `simp_all` with the definition. Direct search (the ordinary route above) is the final fallback. The 9/5/7 training, validation and test files have 65/40/54 later statements respectively. Also run direct search and unfolding followed by direct search from the unextended snapshot.
* File splits precede tactic evaluation. Source replay checks the statement and the accepted type. A successful prefix always ends the search. On a miss read the first remaining goal inside the command. Restore the pre-simplification state before the fallback. Compare to the original short and full scripts and two matched controls in the same instrumented command. One always continues and the other always stops at a miss. Both collect the full record. These controls separate pruning from changes to how Lean backtracks. A rescue is a success of full on a short miss.
* Fit small trees from paired costs and outcomes on the pooled training misses. Compare a cheap record, the whole residual expression summary and a tree which pays for the latter only when it actually queries it. Use the signed difference of the two matched control medians with their measured incremental extraction bills subtracted. Charge the one-time extraction cost on each such path, including paths ending in a continuation. No identifiers, file positions, tactic outcomes from the future or original proofs enter the features.
* Select on validation, freeze before test, and run the selected policies inside Lean on untouched files. Check each declined attempt by running full separately. Measure signed work differences, missed identities and rescues by task. Report raw allocation counts and wall time separately. A fresh rerun checks reproducibility, without adding new independent cases.
* Compare immediate purchase, fixed delays and no purchase under uniform file demand, before the future file is known. Use one value per proof. The price grid in configured heartbeats is 0, 100, 209, 500, 1000 and 5000. The 209 point comes from the previous study. Separately ask how much budget would remain for discovery.

## The value of a closer look

Fix a finite paired replay. Within a group with identical available observations, a single rescue forces continuation if all full proofs must survive. Otherwise stopping saves the sum of the full bills minus the sum of the short bills, when positive. A finer record can split the group.

[StoppingInformation](../Rati/Bridge/StoppingInformation.lean) proves that a closer look is strictly worthwhile in a group exactly when this increase in safe savings exceeds the group's total incremental inspection bill. Either action is optimal at a tie. The [worked example](../examples/StoppingInformation.lean) has gains 9 and 2 in two groups. At a fee of 3 each, inspecting only the first saves 10, inspecting both saves 9, and leaving both alone saves 4. The fee interval supporting this particular schedule is [2, 9].

This prices extra information on a fixed table. The common cost of taking the cheap measurement and the overhead of backtracking must still be assessed in the live run. Hindsight does not certify retention in another file.

## Decisions and controls

On each ordinary statement the [runner](../examples/ResidualBenchmark.lean) uses a copy of Lean's state immediately before that declaration. In a reuse block, the first attempt with the helper must close the goal or roll back. The observed residual is from the **second** attempt, unfolding the selected definition with `simp_all`. A stalled simplifier exposes the original goal. A partial rewrite exposes its remaining goal. The progress bit records a normal simplifier return. The tactic propagates interrupts and recursion limits and treats other exceptions as a miss. Independently, the [review](../examples/residual_review.py) checks the native prefix diagnostics at every decision. Across the main and challenge panels all 512 stalls reported no progress. All 117 rewrites left unsolved goals. Direct search always starts from the state before that simplification.

The [in-command tactic](../examples/ResidualGate.lean) reads the first remaining goal. Its cheap record is the route, a simplification progress bit, remaining goal count and seven flags for the head of the proposition. The flags represent equality, equivalence, universal quantification or implication, order, Boolean connectives, membership and existence. The additional record contains the local context size, approximate expression depth and counts over the first 512 expression nodes in preorder, including implicit arguments. The [feature list](../examples/residual_policy.py) gives the order. The traversal recognizes fixed operators and counts occurrences, including shared subterms. It neither prints the goal nor looks up the original theorem.

The [trainer](../examples/residual_policy.py) fits on all training misses. It enumerates depth-one and depth-two trees using observed integer cuts. A stop leaf may contain no rescue and needs at least 5 misses from 2 files, 12 from 3, or 25 from 4. These are the three settings from A3. A split partitions both the work and the feasibility constraints. After the first fine query, both subtrees inherit a paid record. This makes the objective additive and lets the two subtrees be optimized independently. Ties favor smaller trees, then the earlier feature and lower cut. The search also tries splitting rescue-free groups because some individual work differences could be negative.

| Policy | Available information | Incremental cost in fitting |
| --- | --- | --- |
| Cheap | Cheap record only | Zero |
| Rich | Full record | Pay on every miss |
| Selective | Fine record on first use | Pay once if the path reaches a fine split |
| Budgeted | As above, strictly fewer than half the training misses may be inspected | Same as selective |
| Statement | Earlier A3 character counts plus route | Charge actual extraction at replay |

The budget concerns **training frequency**. With depth at most two a fine root would inspect everybody, so it is forbidden. At most one child can contain strictly fewer than half the training examples. Future file mixes may differ.

Select a nonconstant challenger for each record, if one exists. Minimize validation losses, then maximize projected savings after inspection, then prefer the smaller tree. Select the primary from cheap, rich and selective in that order on exact ties. A primary rule with a validation loss or no positive projected saving fails screening. Still measure rejected challengers to locate failures. The budgeted and statement controls were added after the development pilot, before test. In the pilot, rich and selective chose the same first split. That motivated the constrained comparison.

For every file, rotate the order so that every action occupies every position exactly once per goal. The number of repetitions equals the number of actions. Development has four actions on ordinary goals and six on blocks. Test adds the five frozen policies. Each action has one Lean command with a cap of 200,000 configured heartbeats. The bill includes dispatch, parsing, elaboration, backtracking, the decision and the kernel receipt. A proof needs the expected theorem, no errors and no placeholders. Outside the timer, replay the source to compare types and check dependencies through any new private declarations. Unexpected diagnostics, cap hits on measured attempts, mismatched decisions, missing controls and parity failures invalidate the run. The seven small controls per file include an intentional one-heartbeat timeout.

Sum the per-goal medians, rounding half units to the nearest even integer. Charge the median setup once per block for every policy that has the helper. A configured heartbeat is 1,000 raw counts. The stopping comparisons use the native full route as baseline. Also compare the matched always-continue observer. Fresh process startup, training, verification, finding a helper and replay of source declarations are excluded. A second complete run tests sensitivity to retraining and measurement.

## Auditing declines

Suppose a policy would stop on $n$ goals and $k$ of those hide a rescue. Freeze the policy, the batch and the paired attempts before drawing $r$ distinct declines uniformly. [StoppingAudit](../Rati/Bridge/StoppingAudit.lean) proves that the fraction of audits seeing no loss is

$$
\frac{\binom{n-k}{r}}{\binom n r}.
$$

For $k\ge1$ this is at most $(n-r)/n$, with equality for one hidden rescue. To detect a single loss with probability at least 95%, check at least $\lceil 0.95 n\rceil$ declines. In the [example](../examples/StoppingAudit.lean), checking two of five would miss one loss three times in five. These statements concern random audits of a fixed population. Every declined attempt in this study is actually checked.

A separate diagnostic uses the same counting formula on **all prefix misses that reached a decision**. If a blind rule stopped on as many uniformly drawn misses as the trained rule, how often would it lose nothing? This measures the informativeness of the test on this fixed batch. It gives no guarantee about future files.

## What the tree learned

The 243 training statements produced 184 decisions and 19 rescues. Validation had 148 statements, 110 decisions and 25 rescues. Rich and selective both learned a single split. **Stop if at least two order relations remain in the expression.** The count includes nested occurrences of `≤`, `<`, `≥` and `>`. The rule stopped on 14 training misses from five files, then on seven validation misses from four files, losing no proof in either group. Cheap and budgeted lost five and seven validation proofs respectively. All of those losses were in `Algebra/Group/Prod`.

The [frozen artifact](../examples/residual_policy.json) has SHA-256 `d3482a8a64262cacf0e79b8eb4adb2dae64cc616851f98f3ceea2c964150fb81`. Two independent refits and replays produced the same artifact, decisions, proof identities and dependencies. After the first test attempt exposed a recursion limit, the runner was changed to record that specific abort. The original tree was kept fixed. The complete new runs include the aborts and their bills.

### Held-out results

There are 211 ordinary and 54 reuse targets. Of 265 statements, 60 were proved before a decision, three encountered recursion limits and 202 reached the decision. Continuing proved 21 of those 202. Work below is in **configured heartbeats**, including the helper setups. Lost counts refer to the 81 statements the original full script proved.

| Route | Fine reads | Stops at decision | Proofs | Lost | Work in run 1 | Wall seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Native full | 0 | 0 | 81 | 0 | 88,655.51 | 13.71 |
| Instrumented, always continue | 202 | 0 | 81 | 0 | 88,629.62 | 13.80 |
| Native short | 0 | All misses | 60 | 21 | 54,766.28 | 8.08 |
| Statement | 0 | 13 | 80 | 1 | 85,783.93 | 13.24 |
| Cheap | 0 | 3 | 79 | 2 | 88,160.25 | 13.41 |
| Budgeted | 36 | 23 | 74 | 7 | 85,681.51 | 13.10 |
| Selective | 202 | 22 | 81 | 0 | 81,474.15 | 12.34 |
| **Rich, selected** | **202** | **22** | **81** | **0** | **81,473.49** | **12.35** |

The two primary comparisons give 8.10% less work than native full and 8.07% less than always continuing inside the instrumented command. In run 2 native full spent 88,654.82 and rich spent 81,473.62, with 13.49 and 11.97 wall seconds. Processes ran concurrently. The timing columns are descriptive.

The ordinary panel accounted for 20 stops and 6,470.95 saved while retaining 59 proofs. On reuse the policy stopped twice and saved 711.06 while retaining 22 proofs. A blind choice of 22 of the 202 misses would avoid all 21 rescues **7.74%** of the time. The number of untested decisions in this study was zero.

### A targeted failure

After the development pilot and before the test, the [comparison selector](../examples/residual_challenge.py) reserved 138 statements from 14 other files. It requires two or more whitespace-delimited order signs in the header, which can include hypotheses. This enriches the region of interest without requiring a particular residual expression.

**The frozen tree discarded 15 of 30 available proofs.** It stopped 89 times in 133 decisions with 25 rescues. Five losses came from `Data/Fin/SuccPred`, seven from `Order/Defs/LinearOrder` and three from `Algebra/Order/Group/Unbundled/Abs`. The measured 40.49% reduction in work fails the retention criterion. None of the other distinct rules stopped anywhere in this sample. These purposively selected files establish a failure mode. They do not estimate its frequency under ordinary use.

### How much could more information save?

The [independent Lean calculation](../examples/ResidualReceipts.lean) and Python groupings agree. These are **hindsight savings** relative to the paired control with the fine read removed. They allow one action per distinct record with full knowledge of this batch's outcomes. For selective inspection the record controlling whether to pay must be cheap.

| Sample | Decisions | Cheap groups | Fine groups | Cheap saving | Fine if free | Always inspect | Selectively inspect | Groups inspected |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Training | 184 | 20 | 167 | 8,367.59 | 15,423.64 | 15,390.16 | 15,400.72 | 8 |
| Validation | 110 | 15 | 100 | 2,962.90 | 6,598.66 | 6,578.22 | 6,584.60 | 5 |
| Test | 202 | 18 | 170 | 23,399.20 | 30,664.00 | 30,612.73 | 30,638.05 | 5 |
| Challenge | 133 | 8 | 87 | 118.13 | 17,460.54 | 17,431.95 | 17,432.33 | 6 |

On test, reading selectively instead of always buys at most 25.32 extra under this accounting. Most fine records are rare and none mixes rescues with failures there. On the challenge, **two complete records mix the two outcomes**. One merges a linear-order result with a lattice result. The other misses the direction of an inequality in the local context. An arbitrarily powerful classifier on these same inputs has to make the same decision within each group. [The two interventions](LOGICAL_REWRITES.md) change the tactic inputs and keep the learned scores frozen.

## Buying before the block is known

[The purchase model](../examples/residual_purchase.py) draws a file uniformly from a split. Choose a rule before learning its identity. Each later proof earns the same prize. Direct means `rfl`, `simp`, then `grind`. Unfolding tries `simp_all` with the selected definition before direct search. Buying first tries `simp_all` using the helper, then unfolding, then direct search. A delay of $k$ uses unfolding for the first $k$ goals. Pay setup once if a further goal arrives and use the paid route from then on. The longest block has eight goals.

This is a counterfactual over measured attempts, with no learning about the file from earlier goals and no state carried forward except the helper. The file sampler supplies the candidate statement, proof and definition for free. The bill includes checking the proof, trying it, and all failures. Compute the value for each policy by summing prizes minus work, then dividing by the number of files. The table reports the sums of work.

| Initial comparison | Files | Goals | Direct proofs / work | Unfold proofs / work | Buy now proofs / work |
| --- | ---: | ---: | ---: | ---: | ---: |
| Train | 9 | 65 | 5 / 12,206.47 | 18 / 17,408.95 | 23 / 20,416.47 |
| Validation | 5 | 40 | 12 / 5,068.63 | 24 / 6,863.18 | 24 / 8,442.98 |
| Test | 7 | 54 | 12 / 10,205.35 | 21 / 38,904.58 | 22 / 40,712.18 |

The training optimum switches from direct to unfolding just above 400.19 per extra proof and then to immediate purchase just above 601.50. The previously observed 209 falls in the direct region. All five additional training proofs over unfolding come from **one file**, `Data/Finset/Erase`. Remove it and immediate purchase spends another 3,454.83 at unchanged coverage. In that reduced training sample, the best unassisted route matches or beats every buying policy at every nonnegative prize.

On test the frozen purchase loses 115.37 per file at a prize of 1,000 and gains 456.06 per file at 5,000 against the frozen unassisted choice. In hindsight a five-goal delay looks best above 2,853.49. **The apparent extra proof is spurious evidence for reuse.** Direct search already proves [line 735](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/ToIntervalMod.lean#L735). The purchased theorem is absent from that proof. The extra `simp_all` attempt can avoid an abort in the unfolding route.

## 🔴 ALSO FAILING ON MASTER

**Seven recursion failures on four distinct targets** reproduced in standalone probes on master `0044a74693f237b8686774bd0d8a07414f47f64c` with the pinned Mathlib. Unfolding aborted at lines 720, 724, 732 and 735 of `Algebra/Order/ToIntervalMod`. The paid script aborted at 720, 724 and 732. These are outcomes of the candidate scripts, separate from repository build and test results.

The probes import no new benchmark code. They use the source prefix before line 711, the supplied helper under a fresh name in the paid variant, and four `example` commands. The combination of `toIcoMod` and `self_sub_toIcoDiv_zsmul` allows rewriting back to the original term. Restricting the unfolding call to `simp_all [toIcoMod, -self_sub_toIcoDiv_zsmul]` eliminates all seven recursion failures. Each route then proves 732 and 735 and still has two ordinary `grind` misses, 720 and 724. No global simplification attribute or Mathlib file was changed.

## Isolating the value of the extra rule

The [matched comparison](../examples/ReuseControl.lean) repeats all 21 files with that local correction. Add an unassisted control that tries plain `simp_all` before unfolding. It incurs the work of the extra attempt and needs no paid proof. Rotate the three scripts over three repetitions per target, including unsuccessful commands. The [verifier](../examples/reuse_control.py) checks setup, order, dependencies and all fixed delays. This comparison was designed after seeing the failure.

| Panel | Unfold proofs / work | Extra plain attempt proofs / work | Buy now proofs / work | Proofs using helper |
| --- | ---: | ---: | ---: | ---: |
| Train | 18 / 17,409.16 | 18 / 20,826.98 | 23 / 20,416.17 | 5 |
| Validation | 24 / 6,863.11 | 24 / 7,941.18 | 24 / 8,442.81 | 2 |
| Test | **23 / 26,580.18** | 23 / 29,616.19 | 23 / 31,247.09 | 7 |

On the 54 test targets all three routes now prove **exactly the same 23 statements**. Immediate purchase costs 4,666.91 more than unfolding in run 1 and 4,666.71 more in run 2. Every fixed delay that buys anything also costs more than sticking with its respective unassisted route, in both validation and test. This conclusion holds for every assignment of proof values because the identities agree.

* In `Finset/Erase`, buying increases the solved count from one to six and saves 447.40 after setup. This is the only one of the 21 blocks in which buying up front beats **both** corrected unassisted routes on work.
* In `Finset/Insert`, seven proof terms use the purchased lemma, all on goals already solvable. It saves 8.18 across the later attempts and costs 36.72 to establish. It falls short by 28.55.
* In `ToIntervalMod`, buying saves 1,225.58 over the corrected unfolding route, yet the extra plain attempt saves **another** 181.33 and uses no helper. This illustrates why the comparison needs all three scripts.

The next useful distinction is between a fact that happens to occur in proofs and a fact that changes their cost or availability under a strong alternative. [Generating a join lemma and pricing its discovery](LOGICAL_REWRITES.md#building-a-lemma-from-three-hints) gives an example where coverage can match and the investment can still pay.

## Reproduce and check

Use the repository root, the pinned Lean toolchain and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and Python 3.10+ with the standard library. The scripts use local Mathlib sources and compiled imports. Build once, then create the output directories for each run under a fresh root. `--jobs 2` runs two independent single-threaded Lean processes. Leave it out to run sequentially.

```sh
export LEAN_NUM_THREADS=2
python3 -B examples/residual_experiment.py build
python3 -B examples/continuation_benchmark.py build
python3 -B examples/continuation_benchmark.py build --wrappers
python3 -B examples/continuation_benchmark.py build --wide
lake build examples.JoinReceipts examples.ReuseControl examples.BundleSearch \
  examples.MinedBounds examples.OrderHintsExample examples.MixedDemand examples.SupportTriggers \
  Mathlib.Data.Set.Basic Mathlib.Data.Finset.Lattice.Basic Mathlib.Data.DFinsupp.Defs \
  Mathlib.Data.Finsupp.Order Mathlib.Data.DFinsupp.Order Mathlib.Algebra.FreeAbelianGroup.Finsupp \
  Mathlib.Algebra.MvPolynomial.Basic Mathlib.Algebra.Polynomial.Basic \
  Mathlib.Algebra.SkewMonoidAlgebra.Basic Mathlib.Algebra.SkewPolynomial.Basic
r=$(mktemp -d)
for n in 1 2
do
  python3 -B examples/residual_experiment.py run "$r/run$n" --jobs 2
  python3 -B examples/reuse_control.py run "$r/control$n"
  python3 -B examples/join_hints.py run "$r/hints$n"
  python3 -B examples/bundle_search.py run "$r/bundles$n"
  python3 -B examples/mined_bounds.py run "$r/mined$n"
  python3 -B examples/mixed_demand.py run "$r/mixed$n"
  python3 -B examples/continuation_benchmark.py run "$r/continue$n" --jobs 2
  python3 -B examples/continuation_benchmark.py run "$r/wrappers$n" --jobs 2 --wrappers
  python3 -B examples/continuation_benchmark.py run "$r/wide$n" --jobs 2 --wide
  python3 -B examples/support_triggers.py run "$r/triggers$n"
  python3 -B examples/support_triggers.py run "$r/transfer$n" --transfer
  python3 -B examples/support_triggers.py run "$r/basis$n" --basis
  python3 -B examples/support_triggers.py run "$r/portable$n" --portable
done
python3 -B examples/residual_review.py "$r"
RESIDUAL_RESULTS="$r/run1" BUNDLE_RESULTS="$r/bundles1" MINED_RESULTS="$r/mined1" \
  MIXED_RESULTS="$r/mixed1" TRIGGER_RESULTS="$r/triggers1" \
  BASIS_RESULTS="$r/basis1" PORTABLE_RESULTS="$r/portable1" \
  python3 -B -m unittest discover -s examples
```

For a staged run, replace the first `run` with four calls using `dev`, `test`, `challenge` and `report` in order on the same directory. After `dev`, inspect `fit.json` and compare `policy.json` to the [stored policy](../examples/residual_policy.json). The driver re-fits from development logs and checks the lock before each evaluation. `verify` replays the analysis on existing receipts. `compare` takes two main run directories. The [joint review](../examples/residual_review.py) also checks the hints, generated statements, mixed requests, continuations, matching interventions and corrected controls. To review an unpacked results archive set `r` to its root, skip the measurement loop and run the last two commands. Exact elapsed times and allocation counts can change.

For the archived first run only, `python3 -B examples/mixed_demand.py verify "$r/mixed1" --check-example` matches the 24 exact inputs used in [DemandReceipts](../examples/DemandReceipts.lean). A fresh measurement may change the bills. Recompute its thresholds using `verify` without `--check-example`.

The [Lean replay](../examples/ProofBenchCore.lean) is an experimental instrument. The kernel checks the submitted terms and the audit checks the mathematical declarations. The file selection, observation code, timings and their representativeness remain empirical assumptions. The stopping experiments have paired outcomes for actions that would normally go unobserved. A deployed policy would have to fund its own audits. None of these finite checks proves the infinite-horizon logical induction criterion.
