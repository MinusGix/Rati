# When keeping a rewrite loses a proof

[Research tree](LOGICAL_INDUCTION_TREE.md) · [The four proof routes](LOGICAL_REWRITES.md#does-keeping-the-rewrite-transfer) · [Reproduction](LOGICAL_RESIDUALS.md#reproduce-and-check)

**A theorem can be available and still be hard to use.** Simplification erased the term that triggered a useful instance of a known fact. Restoring the original goal recovered one Mathlib proof. Changing which side of the very same fact triggers matching recovered that proof and added two others. The gain was local to one file.

## Looking for a reason to restore the goal

The first [counterexample](LOGICAL_REWRITES.md#can-keeping-the-rewrite-lose-a-proof) involved `Nonempty`. We therefore selected all eligible single-line declarations mentioning `Nonempty`, `IsEmpty` or `Subsingleton` in files with at least ten such headers, from the remaining compiled modules. The [frozen list](../examples/residual_wrappers.py) has 206 statements from 14 files disjoint from the earlier continuation studies. Keeping the rewrite helped on 25 and hurt on none. With one copy of each of the 186 distinct headers after whitespace removal, the result was 28 to 47.

Two additional [screens](../examples/residual_wide.py) reached 1,031 statements in 33 other files. One selected short statements with a hypothesis, implication, negation or equivalence, up to 32 per file. The other selected up to 55 short statements per file following the first of at least five `grind` directives or attributes. The latter used files of up to 900 lines in `Algebra`, `Data`, `Logic` and `Order`. Sampling within each file used evenly spaced positions. These are focused searches for examples, with repeated structures and known dependencies. In particular `Data/Finset/Lattice/Basic` also occurs in the [reuse investigation](LOGICAL_BOUND_CONCEPTS.md). The three rows below are disjoint by continuation source file.

| Panel | Statements | Original | Rewritten | Only original | Only rewritten | Either order with rollback |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Wrappers | 206 | 33 | 58 | 0 | 25 | 58 |
| Hypotheses and connectives | 494 | 119 | 133 | 0 | 14 | 133 |
| After `grind` directives | 537 | 211 | 213 | 1 | 3 | 214 |

The last two rows began as a single-pass screen of the two main actions. The full [replay](../examples/ContinuationBenchmark.lean) measures four rotations of all four actions per goal, including both possible orders of the fallback. All actions start from the same source snapshot before each declaration. We repeated the panels and checked agreement on the identities of the solved goals. A finite cap applies to each entire command. There were no timeouts or excluded files in the final panels.

### Why checking the exclusions mattered

Three files with 77 selected goals initially failed source replay. One of these files contained the **only** natural loss. The [receipt checker](../examples/ReplayChecked.lean) now handles both causes.

* In `Order/BooleanAlgebra/Basic` and `Data/Finset/Union`, private names need Lean's usual declaration tasks during source elaboration. Finish every task and check its diagnostics before exposing the next snapshot. Candidate commands remain synchronous.
* In `Data/Finsupp/Defs` at line 253, a proof inside the header generates a private auxiliary theorem named after the enclosing declaration. The anonymous name makes the expressions differ. Require the auxiliary types, values and level parameters to agree exactly. In the candidate environment alone, register the candidate auxiliary under the expected name and ask the kernel to recheck the same proof against the exact original type. Abort on any other difference. The source theorem is absent from this environment. This issue occurs **after** line 171 and is independent of the loss there.

## One missing match

At [`Finsupp.ext_iff'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/Defs.lean#L171), two finitely supported functions are equal precisely when their supports agree and their values agree everywhere on that support.

```lean
f = g ↔ f.support = g.support ∧ ∀ x ∈ f.support, f x = g x
```

The earlier theorem `Finsupp.mem_support_iff` says `x ∈ f.support ↔ f x ≠ 0`. It is both a simplifier rule and a `grind` rule indexed from the left. Simplifying the final quantifier replaces support membership by a nonzero test. In the hard direction, `grind` finds a witness where `f` and `g` differ and derives that `f` vanishes there. It needs the corresponding fact about `g`. The support equality is present, but the membership term that could activate the rule is missing.

The [intervention](../examples/SupportTriggers.lean) varies the matching pattern without changing the statement. Each command starts from the same snapshot. Listing the left side explicitly still fails. Selecting the right side lets `grind` use the rule on the terms that survive simplification.

```lean
-- At the snapshot before the statement
simp
grind [=_ Finsupp.mem_support_iff]
```

The [panel](../examples/support_triggers.py) takes all 22 goals in the wider file sample after the rule is available. Nine repetitions rotate all nine commands through each position. Costs below are sums of median configured heartbeats in run 1. They include unsuccessful attempts. The hint and direction have been nominated by hand after diagnosis. No search for them is included.

| Action | Line 171 | Proofs out of 22 | Work |
| --- | --- | ---: | ---: |
| Original | Yes | 12 | 2,920.81 |
| Rewritten | No | 11 | 2,896.28 |
| Rewrite first with rollback | Yes | 12 | 3,298.46 |
| Original first with rollback | Yes | 12 | 3,185.04 |
| Only the membership rewrite | No | 10 | 2,943.94 |
| Exclude the membership rewrite | Yes | 12 | 2,931.25 |
| Rewrite, explicitly match on the left | No | 11 | 2,974.58 |
| Rewrite, also match on the right | Yes | **14** | 3,311.61 |
| Only the membership rewrite, also match on the right | Yes | **14** | 3,418.78 |

The two extra proofs are `support_eq_empty` and `support_nonempty_iff` at lines 181 and 185. The right-side route retained every original success. Against the original, it spent 390.80 more for two proofs. With equal prizes it pays above **195.40 configured heartbeats per additional proof** on this block. Against the cheaper rollback order the threshold is 63.28. Neither figure includes learning the intervention.

### What transferred?

Replace the final conjunct by `∀ x, f x ≠ 0 → f x = g x`. All four stock routes fail, including rollback. Both right-side variants succeed. The same split occurs for the corresponding constructed problem with dependent values in `DFinsupp`. These variations are checked separately against their own predicates. They contribute no additional Mathlib statements to the counts.

The three nearby order comparisons (`Finsupp/Order:242` and `DFinsupp/Order:221,225`) defeated all nine actions. After seeing the empty-support gain, we also tried `support_eq_empty` in three other files with an earlier `mem_support_iff` in the same namespace. All nine actions failed on `DFinsupp`, `FreeAbelianGroup` and `MvPolynomial`. Matching a fact from the right can make a useful instance available. The remaining proof may require different facts or extensionality principles.

### What else does empty support require?

An empty support says that **every coordinate vanishes**. We also need to connect that assertion to the object being zero. This gives two independent changes to the proof script.

* On the left, rewrite emptiness as no members, then use `mem_support_iff` to replace membership by a nonzero test.
* On the right, prove or retrieve a local equivalence `hz` between equality to zero and vanishing of every coordinate, then rewrite with it. In `Finsupp` and `DFinsupp` this uses extensionality. In `FreeAbelianGroup` we transport through `equivFinsupp`. In `MvPolynomial` the equivalence is already present.

The [six commands](../examples/support_triggers.py) use the same four source snapshots. The first four allow `grind` after the indicated rewrites. The fifth supplies the zero equivalence and requests matching on the right of the membership rule. The last uses only the two rewrites. All six positions are rotated in each of two full runs. The outcomes agreed. These are repeated interventions on four statements, with no increase to the sample size above.

| Source | Neither | Left | Right | Both | Right and changed match | Both without `grind` |
| --- | --- | --- | --- | --- | --- | ---: |
| `Finsupp` | Miss | Proof | Miss | Proof | Proof | 101.80 |
| `DFinsupp` | Miss | Miss | Miss | Proof | Proof | 110.60 |
| `FreeAbelianGroup` | Miss | Miss | Miss | Proof | Miss | 557.42 |
| `MvPolynomial` | Miss | Miss | Miss | Proof | Proof | 106.99 |

All four final commands succeeded. The last column gives their costs in configured heartbeats in run 1. Establishing `hz` is charged on every attempt where it is used. A person supplied each derivation after seeing the earlier outcomes. These costs do not include discovering how to derive it.

### Can a common script do the job?

Drop all four hand-written zero tests. The [shared script](../examples/support_triggers.py) reads the source prefix for a local `mem_support_iff`. Where available it normalizes the left side as above, then tries `ext i` and simplifies using the pointwise hypothesis. If the extensionality step fails it tries `grind`. Going backwards, substitute zero and simplify. This worked for `Finsupp`, `DFinsupp` and `MvPolynomial`. In `FreeAbelianGroup` there was no applicable registered extensionality theorem. Unfolding exposed the missing fact `toFinsupp a = 0 ↔ a = 0`.

As controls we added `Polynomial`, `SkewMonoidAlgebra` and `SkewPolynomial`. Their membership equivalences appear **after** the goal. The script instead splits the variable into its constructor and simplifies with `support`. Simply unfolding `support` already proves all three, and also proves the `MvPolynomial` case.

| Method | Solved out of 7 | Work in run 1 | Work in run 2 |
| --- | ---: | ---: | ---: |
| Original | 0 | 2,652.52 | 2,652.56 |
| Rewritten | 0 | 2,655.76 | 2,655.71 |
| `simp [support]` | 4 | 531.59 | 531.59 |
| Shared script | 6 | 1,162.72 | 1,162.74 |
| Unfold then shared script on failure | 6 | 1,162.57 | 1,162.58 |
| Shared script then unfold on failure | 6 | 1,161.09 | 1,161.08 |

Here the shared script bought just two additional proofs over unfolding. With equal prizes those cost **315.56 configured heartbeats apiece** in run 1. The failed group attempt alone accounts for 399.37 of the 631.13 extra work. The totals include command elaboration and unsuccessful proof attempts. Selecting these seven named goals, checking the source for the local name and generating the script in Python are outside that charge. These were exploratory replays after inspection of the statements and source proofs. Neither the choice of tactics nor the variable spelling was learned from unseen data.

### Which distinctions can the prover discard?

[SupportConcept](../Rati/Bridge/SupportConcept.lean) proves the exact condition. Suppose `i ∈ s x ↔ ¬ Z x i`, where `Z x i` says that coordinate `i` vanishes. Then `s x = ∅ ↔ x = 0` holds exactly when `x = 0 ↔ ∀ i, Z x i`. If zero has all coordinates zero, the only profile that must identify its object uniquely is that all-zero profile. Two nonzero objects may agree on all the coordinate tests. This is a weaker requirement than full extensionality.

The answer changes with the next allowed question. Suppose we can add any finite sequence of terms before asking whether the result is zero. When a sum vanishes exactly when both summands do, the current zero bit still suffices. In an additive group, every pair `x ≠ y` can be distinguished with just one addition, by adding `−y`. A record must then be injective. The [checked examples](../examples/SupportConcept.lean) compare the same bit on the natural numbers and integers. For [bound queries](LOGICAL_BOUND_CONCEPTS.md#what-do-the-hints-actually-imply), composition preserves every agreement of profiles.

## What the decision has to remember

The [synthetic pair](../examples/ContinuationPair.lean) uses the same target `Nonempty p` and hypothesis `hq : q`. The other two hypotheses exchange the premises `q` and `r`.

| Implications | Original | Rewritten | Rewrite first with rollback | Original first with rollback |
| --- | --- | --- | ---: | ---: |
| `r → p` and `q → Nonempty p` | Succeeds | Fails | 26.43 | 19.60 |
| `q → p` and `r → Nonempty p` | Fails | Succeeds | 19.45 | 27.84 |

In one shared snapshot the simplified target is `p` both times. The previous statement counts and all 22 measured residual features are identical. Each rollback order proves both statements eventually. At a retrospective cutoff of 20 configured heartbeats either shared order delivers only one proof, in every rotation. The useful distinction is which implication has a premise the context can supply. The [scheduling theorem](../Rati/Bridge/Continuation.lean) describes the conflict when a record merges incompatible orders.

Across the 1,031 real statements, rewrite-first rollback cost 210,384.60 configured heartbeats against 198,222.66 for the rewritten route. It bought one further proof. Perfect hindsight between the two rollback orders could save only 267.54, or **0.13%**, before paying to inspect any context. The next comparison should price preserving or restoring the term needed for matching. A larger order selector would have little room to pay for itself here.
