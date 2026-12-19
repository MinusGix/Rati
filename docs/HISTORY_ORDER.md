# Comparing histories before counting

Would you choose one good thing every day forever, or two? Their undiscounted totals in the extended reals are both $+\infty$. Every day gives a reason to choose the second history. The equality is a fact about what the total retained. We can use the reasons directly.

A harder question is which of these three lives to choose.

$$
A=(2,1,2,1,\ldots),\quad B=(1,2,1,2,\ldots),\quad C=(1.5,1.5,1.5,1.5,\ldots).
$$

Suppose these numbers measure daily access to a resource. Someone who needs a reliable minimum could prefer $C$. Someone who can only perform a valued activity with two units at once could prefer $A$ or $B$. Someone who can store yesterday's unused resources without loss could mimic $B$ starting from $A$. Those are hypotheses about how a life works. If the entries were already complete daily welfare assessments, the examples would instead challenge whether our daily assessments include everything we care about.

[HistoryOrder.lean](../Rati/Bridge/HistoryOrder.lean) checks the named theorems. It has no dependency on a physical model, the reals, or a particular bargaining theory. The examples about people and the interpretation of the axioms are proposals.

[Changing the timestep](TIME_GRANULARITY.md) asks when splitting an interval, subdividing a claim or keeping fewer boundaries can reverse these comparisons.

## 1. What the typeclasses buy

Take a history $h$ and a family of questions $i$ about it. Write $x_i(h)$ for the answer to question $i$, in its own type $V_i$. A question can already concern a whole history, such as whether a promise was kept. The index can represent dates or people if we choose. It need have neither interpretation.

| What we want to say | Sufficient structure used here |
|---|---|
| Each view endorses $x_i\le y_i$ | A comparison per view. A preorder makes agreement reflexive and transitive. |
| A higher constant stream is strictly better | A nonempty index, a local preorder and a strict local improvement |
| Repeating a view preserves agreement in both directions | A shared surjection from new indices to old ones |
| Swapping the two entries of a completed pair preserves its sum | A commutative additive monoid for the finite sums, with no order needed |
| Weak improvements survive finite addition | Addition preserving weak inequalities |
| A single strict improvement stays visible at all late horizons | Addition also preserving strict inequalities |
| We can discard an additive past from a weak comparison | Adding it preserves and reflects the order |

These are sufficient assumptions for the displayed results. Several are logically independent. For example, a capped total can be monotone while absorbing a strict improvement.

Lean's pointwise preorder on functions already supplies the first comparison. In this order $x<y$ means $x_i\le y_i$ everywhere and $x_i<y_i$ somewhere. `constant_better` works just as well with two ordered symbols. Giving these local judgments authority over a choice is the Pareto premise. The mere existence of a sequence of numbers does not impose that premise on a person.

`all_tests_iff` makes the boundary precise. Every monotone yes/no test that accepts $x$ also accepts $y$ exactly when $x\le y$ pointwise. If one view $i$ fails the comparison, the test “does this history do at least as well as $x$ on $i$?” witnesses the failure. A conflict between two dates does not by itself authorize trading one date's loss against another's gain.

## 2. Who gets a seat?

Imagine a history with a single familiar person and another with uncertain boundaries between subjects. Restricting attention to people one can individuate confidently is a useful experiment. It still leaves the alternating streams problem for **one** person. Conversely, uncertainty about individuation can already affect bargaining over two finite options.

`refine_iff` and `refine_strict_iff` say that replacing each view with one or more identical reports preserves both pointwise comparisons. Formally, pull both profiles back along the same surjection. It can duplicate some indices millions of times. Every original objection is still present, and every new objection was already there.

Compare a finite bargaining product with zero disagreement payoffs. Only the two indicated options are on offer.

| Option | Gains for two parties | Product | Product with the first party entered twice |
|---|---|---:|---:|
| Even split | $(3,3)$ | 9 | 27 |
| Uneven split | $(4,2)$ | 8 | 32 |

The preferred allocation reverses. Both options are Pareto efficient either way. If a row was duplicated by a clerical error, the reversal looks wrong. If two independently affected parties happen to have identical interests, ignoring their multiplicity may look wrong instead. A weighted product can split an existing exponent across duplicate reports, but that presupposes we know which reports share a claim. See the [two-party bargaining definitions](../Rati/Bargaining/Axiomatic.lean).

This is one reason to distinguish **whose interests are at stake** from **which tests can reveal an objection**. A person may care about continuity of memory and about what comes of a project after they forget it. Either can generate a test without positing a second person. For genuinely different candidate partitions, evaluate each alternative under each interpretation and retain unanimous comparisons. A split that reveals conflicting interests fails the identical-report premise. The theorem gives no answer about the number of minds.

## 3. Oscillation reveals the horizon convention

Let $a<b$. Compare the low-first and high-first cycles. The following calculations keep the beginning of the histories fixed.

| Observations included | Result |
|---|---|
| Every date as a separate claim | Incomparable. The two sides have opposite witnesses at dates zero and one. |
| The first $2k$ dates, added | Tie. Each side has $k$ of each outcome. |
| The first $2k+1$ dates, added | High-first wins if adding a common amount preserves strict preference. |
| Every sufficiently late horizon, comparing cumulative values | High-first wins in the strict part of this preorder. There is no eventual strictly positive lead at every horizon. |

`cycle_conflict`, `complete_pairs`, `incomplete_pairs` and `all_horizons` check these claims. For arbitrary streams, `total_mono` and `cumulative_strict` explain why comparing late cumulative values respects pointwise improvements under the listed assumptions.

More generally `phase_iff` gives an exact condition. For any nontrivial notion of “eventually” on horizons, high-first is weakly preferred. **Low-first is also weakly preferred exactly when eventually only even horizons count.** This is a useful way to look for a natural perturbation. Does the process actually terminate only after a complete pair? Is the origin an arbitrary bookkeeping convention? Is the first activity a loan that can finance the second?

The code uses mathlib's `Filter.Germ` to compare profiles by eventual inequalities. In the [real-valued theory](INFINITE_ETHICS.md), `AtLeast.of_germ` transfers such weak comparisons to a test with vanishing tolerance. The converse can fail. A cumulative deficit $1/(n+1)$ at horizon $n+1$ never vanishes exactly but tends to zero. The tolerance rule ties those options. This is a choice even after settling what counts as a horizon.

There is also a symmetry test for bargaining. Suppose exchanging the neighboring dates within **every** pair is a legitimate simultaneous relabeling of the parties in both alternatives. This swaps $A$ and $B$. An invariant ranking must give the same answer in both directions, allowing a tie or incomparability. A strict high-first verdict therefore needs a reason to distinguish the phases. Invariance under finitely many swaps alone does not imply this conclusion.

## 4. Does the preference actually depend on the past?

Order sensitivity and path dependence come apart. An evaluator who always chooses the larger first entry distinguishes $A$ from $B$ without remembering yesterday. To test dependence on the past, hold fixed the date and the two possible continuations. Change only what came before.

For example, read the alternating entries as two different activities. Suppose we care about variety and prefer a change of activity across the boundary with yesterday. After yesterday was 1, choose $A$. After yesterday was 2, choose $B$. Both continuations change activity at every subsequent step. One comparison at a single boundary decides the issue even on an infinite horizon.

There is a simple general criterion. Let $U(h,a)$ assess past $h$ followed by plan $a$. A memory $m$ is sufficient for the ranking if

$$
m(h)=m(k)\quad\Longrightarrow\quad
\forall a,b,\quad U(h,a)\le U(h,b)\ \Longleftrightarrow\ U(k,a)\le U(k,b).
$$

`Sufficient` asks for all weak comparisons. [Decision memory](DECISION_MEMORY.md) asks a related, sometimes weaker question about retaining an acceptable action. Under $U(h,a)=P(h)+F(a)$, constant memory suffices when addition preserves and reflects order (`separable`). The converse need not hold. A positive multiplier depending on the past can change the stakes while leaving all rankings intact.

[Temporal compression](TEMPORAL_COMPRESSION.md) gives the coarsest state that can be updated as the history grows. Two histories with the same current ranking can require different states if some later event would separate them.

For a finite test, let previous preparation double the productivity of the first activity. An arbitrary past benefit is shared by both choices and omitted in the table.

| Plan | Unprepared | Prepared |
|---|---:|---:|
| Two units of the first activity | 2 | 4 |
| Three units of the second | 3 | 3 |

`preparation_iff` proves that for the entire menu of pairs of natural numbers a memory suffices exactly when it determines whether preparation occurred. When both cases are possible, one bit is necessary and enough. This example can be explained by a change in production alone. To test a preference for the path itself, hold the final outputs fixed too and vary, for instance, whether one was promised to somebody.

## 5. A proposed division of labor

I would take preferences over histories as the broad domain, keep individual judgments as constraints on those preferences, and introduce a bargaining procedure when there are competing claims and a reason to recognize particular parties. A procedure that selects from a menu may also depend on the alternatives or the disagreement outcome. Representing it by a single ranking of histories across all menus would require a separate argument.

For perturbations, first ask which changes preserve the decision problem. A physical stopping mechanism might give a probability law over horizons. An evaluator can care about a completed project or a broken promise at that very same stopping time. Those interpretations produce different payoffs under the same law. Conversely, two physical models can disagree on the stopping law yet induce the same comparison. The [random-horizon argument](INFINITE_ETHICS.md#what-survives-changing-the-weights) gives a way to certify some of that agreement.

The next test I would run fixes one person, one clock and two continuations. Vary yesterday's activity and whether yesterday is remembered, independently. A reversal that tracks the actual past, a reversal that tracks memory, and no reversal make different predictions about what the preference refers to. This can be investigated before deciding how to count the subjects of stranger histories.
