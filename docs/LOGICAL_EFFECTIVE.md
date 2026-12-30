# When can a learner compute its release dates?

There is a rational market with a primitive recursive label on each claim. A world can activate only claims with one label. Label $a$ occurs at most $a+1$ times. A mathematical reader can [safely reconstruct](LOGICAL_RECONSTRUCTION.md) every safe market from noisy coordinate samples. Yet **every pair of programs** for asking questions and publishing prices fails, even on exact answers to questions about constant targets.

The distinction is which finite groups can be released on a computable schedule. Deciding whether claims have the same label can be easy even when the last member of the group is hard to find.

## The two program requirements

Use rational prices, natural-numbered claims and signed unit boxes on permitted finite supports $S$. A target and its reconstruction must be safe against unrestricted trading schedules. A finite list of claims is allowed when it is contained in some $F\in S$. Assume the lists that are **excluded** are computably enumerable. The positive cases need no certificates.

In the [weaker task](../Rati/LogicalInduction/UniversalGroupProgram.lean), programs are `Nat.Partrec.Code` values.

* `ask` takes the finite history of earlier replies and returns a finite list of claims and rational coefficients. The reply is the exact price of that portfolio in a safe constant market.
* `publish` takes the history through today's reply and the index of one requested claim. It returns the quote for that claim today. For each target the outputs must form a safe market asymptotically agreeing with it.

Each computation need only terminate on such runs. The target can be noncomputable. In the [stronger task](../Rati/LogicalInduction/UniversalGroupEffective.lean) both programs are total on well-formed histories. Questions follow the fixed coordinate scan, replies may have errors up to $2^{-n}$, and the guarantee covers all safe moving targets.

**`Program.effective_iff` and `Program.scan_iff`** make both tasks equivalent to $S\ne\varnothing$ and the existence of a total computable $b:\mathbb N\to\mathbb N$ with

$$b(j)>j,\qquad \exists K<\infty\quad\forall F\in S,\quad |\{b(j):j\in F\}|\le K.$$

Only the number of different release rounds on an allowed support is bounded. The rounds can be made monotone by [publishing whole intervals together](LOGICAL_ADVICE.md#two-size-thresholds). Given code for the schedule, [`compile_uniform`](../Rati/LogicalInduction/UniversalGroupCompile.lean) uses a fixed question program and a primitive recursive transformation of the code into a publisher. The converse is an existence theorem. It chooses finite parameters by a category argument and supplies no uniform algorithm for finding them from arbitrary learner code.

[`examples.LogicalGroups`](../examples/LogicalGroups.lean) implements the test for intervals from $k^2$ to $(k+1)^2-1$. The computable round $(\lfloor\sqrt j\rfloor+1)^2$ works with $K=1$. The interval sizes $2k+1$ are unbounded.

## How a schedule follows from successful learning

1. Fix the [uniform movement budget](../Rati/LogicalInduction/UniversalGroupTrial.lean) and a finite initial segment of a coded target, leaving room to add a new support at weight $\delta>0$.
2. Given an allowed finite list, [simulate the learner](../Rati/LogicalInduction/UniversalGroupTestWait.lean) on every subset. Search for one date on which all tests are accurate, a bound on the target coordinates inspected so far and a timeout covering these computations. Existence of a late good date suffices. The test does not have to certify that the estimates stay accurate.
3. For an arbitrary finite list run the search alongside the exclusion test. On allowed lists the search succeeds. On forbidden ones exclusion eventually terminates. This gives a [computable bound](../Rati/LogicalInduction/UniversalGroupTotal.lean) on all needed waits for lists of bounded length and entries.
4. [Grow successive intervals](../Rati/LogicalInduction/UniversalGroupInference.lean) beyond these bounds. A support hitting too many intervals would permit repeated extensions beyond everything inspected so far. Choose the new coordinate's membership against the current forecast. Each subsequent accurate test [charges at least $\delta/4$](../Rati/LogicalInduction/UniversalGroupWait.lean) to the same movement budget. This bounds the number of intervals any allowed support can meet.

## Two primitive recursive partitions

[`Program.effective_separation`](../Rati/LogicalInduction/UniversalGroupSharp.lean) uses a [row for every waiting program and quota](../Rati/LogicalInduction/UniversalGroupChallenge.lean). At stage $t$ the row runs that program for at most $t$ steps on the coordinates already selected. If the reported bound is at most $t$ and the quota permits, take the row's coordinate for that stage. All selected coordinates receive a common even label. Unselected ones receive distinct odd labels.

The quota keeps classes finite even when the waiting program stalls. A genuine waiting program must eventually fill its row because each selected list is allowed. Choose a quota larger than the movement budget can afford. Equivalently, `Challenge.splits` says that for every computable $b(j)>j$ and every $K$, some single label class meets more than $K$ release rounds.

[`Program.pairs_scan`](../Rati/LogicalInduction/UniversalGroupSharp.lean) retains just the rows of quota two and splits the others into singletons. There is still no computable bound on the last index as a function of the label. Now the learner can ignore labels entirely. The rounds $j+1$ work with $K=2$. Both presentations have [decidable finite support membership](../Rati/LogicalInduction/UniversalGroupPresent.lean).

## Changing evidence

For a decreasing stream of signed boxes, let $S$ be the finite supports possible on every date. When exclusions from $S$ can be enumerated, [`Program.succeedsOn_iff`](../Rati/LogicalInduction/UniversalGroupConstant.lean) gives the same criterion for the weaker task on this stream. Each fixed finite portfolio eventually sees exactly its persistent payoffs. Symmetry lets one transfer the depth bound back to the larger sets of earlier worlds. This argument needs no rate for that stabilization.

For moving targets, a sufficient presentation lets us recognize daily exclusions and recognize persistent supports. On each finite window the two searches together find a date after which every remaining pattern persists. [`Program.scan_grouping_iff_of_re`](../Rati/LogicalInduction/UniversalGroupEffectiveMoving.lean) then gives the same equivalence for total programs and noisy readings. The necessity argument uses only daily exclusions. Without a computable wait for settlement, the [scan criterion and counterexamples](LOGICAL_SCANS.md) show which fixed schedules work and where adaptive reading can fail.

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Reconstruction](LOGICAL_RECONSTRUCTION.md) · [Computable traders](LOGICAL_TRADERS.md)
