# What should follow a partial rewrite?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Stopping experiment](LOGICAL_RESIDUALS.md) · [Find the hints](#finding-the-hints-by-type) · [Reproduction](#run-the-comparisons)

The [order challenge](LOGICAL_RESIDUALS.md) turned up two groups in which all 22 measured features agreed and the fallback outcomes differed. Each suggests an intervention. For a join, vary which lemmas the prover can use. For absolute value, vary whether the fallback gets the original expression or its simplification. These comparisons were motivated by failures we had already seen. Only the [fresh confirmation panel](#does-keeping-the-rewrite-transfer) was set aside for the second intervention.

## Building a lemma from three hints

Lean's original fallback proved [two linear-order statements](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/LinearOrder.lean#L150) but missed [the analogous join statement](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/Lattice.lean#L117). For example,

```lean
min a b ≤ c ↔ a ≤ c ∨ b ≤ c
a ⊔ b ≤ c ↔ a ≤ c ∧ b ≤ c
```

The features count the same number of comparisons and connectives while dropping their identities. The ambient order structures also differ. A single stop decision for this record must either discard a proof or continue on a failure.

The [controlled replay](../examples/JoinHints.lean) freezes the second statement and its original environment immediately before `sup_le_iff`. After `rfl` and plain `simp` fail, give `grind` any subset of three named facts, keeping their order fixed. Two state that the join bounds its inputs. The third says that the join is below any common upper bound. **Only the complete triple succeeds.** This holds across eight rotations and a second run. It concerns this tactic, environment and menu. A failed search says nothing about the existence of a different proof.

```lean
by first | rfl | (solve | simp) | grind [le_sup_left, le_sup_right, sup_le]
```

Pay to check this generated proof under a fresh name. Try all 20 later theorem statements in that section, up to and including `sup_sup_distrib_right`, from the same initial state with or without precisely that extra theorem. None of the intervening aliases, attributes, instances or successful trials is available. The [driver](../examples/join_hints.py) extracts headers and replaces the reference proof before sending the plan to Lean. It charges for proof construction. Choosing this proposition and identifying the three candidates remain outside the bill.

### Where do the eight gains come from?

In the first panel, always try `rfl` and plain `simp`. Optionally try a second `simp` with the new lemma, `le_antisymm_iff` to expand equality, or both. Roll back a partial rewrite before the final `grind`. The columns give numbers of proofs among the same 20 statements.

| Extra rules in the simplifier | Plain fallback | Fallback with the three hints |
| --- | ---: | ---: |
| None | 0 | 3 |
| New lemma | 0 | 3 |
| Equality expansion | 0 | 3 |
| Both | 8 | 11 |

Equality expansion turns a join equality into inequalities the new lemma can rewrite. All eight additional proof terms use the new lemma. The three successes of the hinted fallback are the monotonicity statements at lines 146, 153 and 157. The eight proofs are disjoint from these three.

### Does the lemma still pay against a stronger alternative?

In the follow-up panel, always expand equality and always offer all three hints to `grind`. Vary the lemma, explicitly listing the three hints in `simp` too, and whether `grind` may work on the rewritten state before falling back to the original. All eight actions take every order position once per target. Work is in configured heartbeats, reported to two decimals. Charge the generated lemma once in the two right columns.

Two bounds, [`le_sup_left` and `le_sup_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/Lattice.lean#L88), are already `simp` rules. The switch in the first column explicitly lists the triple. The only new primitive for the simplifier is `sup_le`. All rows use the default simplifier database.

| Triple listed in `simp` | Try `grind` on the rewrite | Proofs without lemma | Work without | Proofs with lemma | Work with |
| --- | --- | ---: | ---: | ---: | ---: |
| No | No | 3 | 5,261.25 | 11 | 4,331.55 |
| Yes | No | 7 | 5,537.10 | 11 | 4,429.05 |
| No | Yes | **20** | **5,581.18** | **20** | **4,375.34** |
| Yes | Yes | 20 | 5,832.49 | 20 | 4,472.91 |

The matched full-coverage routes correspond to masks 4 and 5 in the follow-up. The lemma saves **1,205.85** after 255.10 of setup, or **21.6%** of the cheaper no-purchase bill. All 20 assisted proofs depend on the lemma. Nine individual attempts still cost more with it.

### What happens when finding the proof costs work?

Compare two ways of reaching the same proof. If the three names are already nominated as a bundle, the buyer pays once to try that bundle. If it searches from smaller to larger subsets, it first pays for all seven failed subsets, another **1,188.82**. Price this by summing their measured medians. Do not charge the successful combination twice.

| Number of later goals served in source order | Net saving with nominated bundle | Net saving after subset search |
| ---: | ---: | ---: |
| 1 | −53.34 | −1,242.16 |
| 2 | +148.79 | −1,040.03 |
| 12 | +1,180.42 | −8.39 |
| 13 | +1,363.45 | +174.63 |
| 20 | +1,205.85 | **+17.03** |
| Uniform stopping point from 1 to 20 | +911.09 | **−277.73** |

The nominated purchase pays from goal 2 onward. The searched purchase pays from goal 13. The last seven targets consume much of the margin. The second run leaves **16.86** after search at goal 20. The sign survived every individual rotation in both runs. The remaining margin is just 0.3% of the no-purchase bill. The uniform horizon is a sensitivity calculation, with a single purchase before learning when demand ends. No empirical distribution over future uses is assumed.

[JoinReceipts](../examples/JoinReceipts.lean) independently reads the two strongest matched routes and all subset bills. It recomputes both twenty-entry savings sequences with [the purchase ledger](../Rati/Bridge/LemmaReuse.lean). Since all proof identities agree, any goal-specific proof values cancel. An additional retrieval or discovery charge can still reverse the conclusion.

### Is expected demand enough?

Take two forecasts for the same join problem. They agree on **13 later proofs in expectation** and the proof counts match on both routes. If 13 goals are certain, the searched purchase saves 174.634. With a fair choice between six and twenty, it loses 272.5895 in expectation. Both numbers include the same 1,443.914 upfront cost. The second run gives +174.52 and −272.70. In the [fixed-delay comparison](../examples/reuse_horizon.py), buying now wins for a certain 13 or 20. Passing throughout wins for the fair mixture and for uniform demand from one to twenty. Each choice beats or ties every delay from zero to twenty. This assumes no carry-over beyond the proof and that waiting leaves the later bills unchanged.

[ReuseHorizon.decides_iff](../Rati/Bridge/ReuseHorizon.lean) gives the exact condition. Let $h_i$ be the horizon and $g_i$ the signed gain before setup on each of finitely many workloads. At every nonnegative setup price, a decoder seeing only the **mean horizon** can choose optimally for every rational lottery precisely if

$$
(\forall i,\ g_i\le 0)\quad\text{or}\quad
(\exists a,b,\ \forall i,\ g_i=a h_i+b).
$$

If even one workload pays, adding a small common chance of other workloads to that profitable case makes differences between losses matter. Equal means must then give equal expected gains. Matching each workload to a lottery between the shortest and longest forces the straight line. This also covers different workloads of the same length.

The [checked example](../examples/ReuseHorizon.lean) includes all twenty cumulative savings from run 1. For any distribution on those **source-ordered prefixes**, the expected gross saving is bounded by two lines, one through horizons 9 and 13 from above, the other through 1 and 20 from below. A two-point mixture on the respective endpoints attains setup exactly at each crossing. The [calculator](../examples/reuse_horizon.py) checks every point against both lines using exact fractions.

| How the hints are obtained | Below this mean, always pass | Above this mean, always buy |
| --- | ---: | ---: |
| Nominated together | 1.264 | 1.805 |
| Search smaller subsets first | 10.953 | 19.743 |

The entries are rounded. At the exact endpoints a tie is possible. **Between them either choice can be strictly better** for the same mean. To see this, mix the upper crossing lottery with certain demand for 20 goals to get a win, or the lower crossing lottery with certain demand for one goal to get a loss. The lines in the nominated case touch at 1 and 2 from above, and 1 and 20 from below. These bounds compare buying up front with passing, independently of the fixed-delay calculation.

## Finding the hints by type

The previous prices leave the names of the three hints outside the bill. Can the prover retrieve them from the statement it is considering? The [`rati_grind_bounds` tactic](../examples/OrderHints.lean) inspects the left side of an equivalence involving a binary relation and a binary operation. It searches the earlier theorem types **in the current file** for the following three roles, reversing the relation for the dual presentation.

1. The first operand lies below their combination.
2. The second operand lies below their combination.
3. Two premises placing the operands below a common bound imply that the combination is below it.

The matcher compares the heads of applications and variable positions. It offers one candidate per role to `grind` only if each match is unique. Otherwise it calls plain `grind`. The [example](../examples/OrderHintsExample.lean) tests renamed declarations and a duplicate role. The [measurement harness](../examples/BundleSearch.lean) records the selected names without putting names or a proof in the input to the selector.

Import `examples.OrderHints` and use `by first | rfl | (solve | simp) | rati_grind_bounds` in a file containing the relevant earlier inequalities.

The [five probes](../examples/bundle_search.py) are the original join and the corresponding union and intersection rules in `Set` and `Finset`. Each statement uses the environment immediately before its own declaration. These deliberately related cases test the pattern across notation. The earlier A2 sample already included `Data/Set/Basic`. The timing variants were motivated by a pilot of eager retrieval.

| When to retrieve | Scans | Proofs | Work over five statements, runs 1 / 2 |
| --- | ---: | ---: | ---: |
| Never | 0 | 4 | 577.55 / 577.56 |
| Before the command, separately elaborate the proposition | 5 | 5 | 843.65 / 843.61 |
| At the first `grind` after `rfl` and `simp` | 1 | 5 | **715.78 / 715.76** |
| After plain `grind` has also failed | 1 | 5 | 796.90 / 796.90 |

Eager retrieval found the intended three facts in all five cases. On the four concrete statements the first two tactics sufficed. Only the abstract join needed hints. There the live scan inspected 54 earlier declarations for 0.275 configured heartbeats. It found `le_sup_left`, `le_sup_right` and `sup_le`. The whole generated proof cost 255.04, including selection. Paying for a plain `grind` failure before requesting the same facts increased that to 335.46.

### Does automatic retrieval repay its cost?

Replay all 20 later statements one more time, still frozen immediately before `sup_le_iff`. The reference elaborates the proposed statement and retrieves the three primitives. The buyer proves that statement, retaining the names found inside the proof and the theorem itself. Both use their **own** retrieved hints on the same rewritten fallback, including equality expansion. Setup is paid once per route. Eight paired repetitions alternate order. A missing proof or an unexpected helper dependency invalidates this full-coverage comparison.

| Route | Setup in run 1 | Later proofs | Depending on helper | Work including setup, runs 1 / 2 |
| --- | ---: | ---: | ---: | ---: |
| Retrieve primitives | 11.575 | 20 | 0 | 5,591.97 / 5,592.28 |
| Retrieve and prove | 255.053 | 20 | 20 | **4,374.74 / 4,374.78** |

Buying saved **21.8%** in both runs. It lost 41.74 at the first later target, gained 160.42 by the second, and finished 1,217.23 ahead in run 1. With a uniform horizon the expected saving was 922.63. Even waiving the reference's entire setup leaves 1,205.65 of savings at goal 20.

The experiment now pays for local hint discovery. It still supplies the proposed statement, the structural pattern and the equality expansion. The [next comparison](LOGICAL_BOUND_CONCEPTS.md) generates candidate statements before opening the file of later goals. Searching a larger library remains an open question. The two forecasts with opposite decisions above concern exhaustive subset search. Choosing the triple directly changes the price.

## Keeping the simplified state

The [absolute-value pair](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Abs.lean#L233) gives a different obstruction. Replay **both** statements from the same environment immediately before the first. The goal is $1 < |a|_m$. The local assumption is either $1 < a$ or $a < 1$. Both simplify to $a \ne 1$. All 22 features, including the local declaration count, agree. The direction of the inequality in the local context has been discarded.

After rolling back the simplification, `grind` proves only the first statement. Applying it directly to the simplified goal proves both. This difference persists after removing the first theorem from the second theorem's environment. The [rerun](../examples/ContinuationBenchmark.lean) checks the printed residual, both feature vectors and the types of the accepted proofs against the original declarations.

### Does keeping the rewrite transfer?

Fix these four scripts after the pair experiment. The first two try only one version of `grind`. The other two allow a second chance after the first fails.

```lean
-- Original
by first | rfl | (solve | simp) | grind

-- Rewritten. If simp stalls, grind gets the original.
by first | rfl | ((try simp) <;> grind)

-- Rewritten first, with rollback
by first | rfl | (solve | (simp <;> grind)) | grind

-- Original first, with a second attempt on the rewrite
by first | rfl | (solve | simp) | grind | (simp <;> grind)
```

The [confirmation selector](../examples/residual_confirmation.py) takes 16 evenly spaced headers from each of 12 new Mathlib files. It imposes no restriction on notation or the number of comparisons. Three candidate files with nested declaration or cursor mismatches were replaced before any candidate search. The final 192 statements passed a query-free check and are disjoint by file and normalized header from the preceding samples. The files were chosen for topic coverage, so conclusions are local to this panel.

The [comparison](../examples/continuation_benchmark.py) rotates each action through all four positions, charges the whole command and checks exact theorem identities. Work uses the sum of per-goal medians, in configured heartbeats.

| Route | Proofs | Work, run 1 | Work, run 2 | Wall seconds, run 1 / run 2 |
| --- | ---: | ---: | ---: | ---: |
| Original | 77 | 37,941.83 | 37,941.69 | 6.01 / 6.50 |
| Rewritten | **80** | **37,525.04** | **37,525.17** | 6.02 / 6.54 |
| Rewritten first, with rollback | 80 | 41,312.48 | 41,313.05 | 6.71 / 7.11 |
| Original first, with a second attempt | 80 | 43,978.92 | 43,978.97 | 7.24 / 7.50 |

Both runs added [two cofinite-filter proofs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/Cofinite.lean#L65) at lines 65 and 82 and [one equivalence proof](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/Option.lean#L246). No original success was lost. The prespecified rewrite-first route with rollback spent 8.9% more work for those three proofs. The simpler rewritten route spent 1.1% less than the original. This was a saving in allocation counts. Concurrent wall times were slightly higher.

### Can keeping the rewrite lose a proof?

On the earlier 635 ordinary and challenge statements, the original route proved 183 and the rewritten route proved those 183 plus 14. The breakdown is 55 → 58 in training, 39 → 41 in validation, 59 → 67 on the previous test and 30 → 31 on the challenge. The two orders with rollback solved the same union. These earlier files helped motivate the intervention and remain separate from the 192 fresh statements. All eight additions on the previous test came from `Data/Int/Interval`. On validation the old rich rule would now drop `Data/Nat/Log:152`, one of the two new proofs. Revalidate any stopping policy after changing its continuation.

Even zero losses on both panels does not establish a general guarantee. This [checked counterexample](../examples/Continuation.lean) uses the default tactics of the pinned Lean environment.

```lean
example {p q : Prop} (h : q → Nonempty p) (hq : q) : Nonempty p := by
  fail_if_success first | rfl | ((try simp) <;> grind)
  first | rfl | (solve | (simp <;> grind)) | grind
```

The original target `Nonempty p` follows from `h` and `hq`. The simplifier changes it to `p`. Here `grind` can derive `Nonempty p` but misses the changed goal. The last line recovers the original proof by rollback. The best reason to try a second version is now concrete, even though it bought no extra proofs over the rewritten route on these two panels. A [wider search](LOGICAL_TRIGGERS.md#one-missing-match) later found a natural Mathlib loss, traced it to a missing match and recovered the proof.

### Is it worth learning which order to try?

On the 178 ordinary training statements the cheaper fixed two-attempt order spent 17,928.38. Perfect per-statement hindsight could save only another 5.51. On the fresh panel it could save 5.22 of 41,312.48, or 0.013%, before paying for a single observation. These are upper bounds for switching between the **two measured serial commands**. They say nothing about rewriting the commands or learning another tactic.

[Continuation](../Rati/Bridge/Continuation.lean) connects the [deadline receipts](../Rati/LogicalInduction/SearchDeadline.lean) to a model with a shared prefix and two fixed attempts. It assumes that an attempt retains its result and cost when tried second, with a separate directional switching charge. Running serially covers the union without a deadline. To preserve every deadline at which an independent fallback succeeds, the first action must either succeed at least as fast or fail with zero work and zero switching cost. The [example](../examples/Continuation.lean) delays a proof from time 7 to 10. The scheduling theorem characterizes when two questions with the same record force incompatible orders.

In the experiment, actual single-command receipts replace the additive model. For each solved question, use the earlier of the two standalone receipt times as the reference. The worst delay of the rewrite-first combined route was 1.03 configured heartbeats in run 1. Original-first needed 153.61 extra. Even a perfect per-goal choice between those two commands needed 0.79 extra in the worst case. This compares measured receipt times at all cutoffs. It does not assume that rerunning with a tighter timeout reproduces a prefix.

## Run the comparisons

After the [shared build](LOGICAL_RESIDUALS.md#reproduce-and-check), use new output directories. Each command checks its own receipts. Use `--jobs 2` to run two single-threaded processes concurrently on distinct files in the continuation comparison.

```sh
python3 -B examples/join_hints.py run /tmp/hints1
python3 -B examples/join_hints.py verify /tmp/hints1
python3 -B examples/bundle_search.py run /tmp/bundles1
python3 -B examples/bundle_search.py verify /tmp/bundles1
python3 -B examples/continuation_benchmark.py run /tmp/continue1
python3 -B examples/continuation_benchmark.py verify /tmp/continue1
```

The [cross-check](../examples/residual_review.py) also verifies all 635 shared ordinary and comparison-challenge outcomes across the two different runners. The two absolute-value replays are a controlled comparison on existing statements. They are excluded from counts of fresh questions.
