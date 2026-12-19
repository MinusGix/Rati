# When should changing the timestep change a decision?

I can take a treatment that helps in the morning or one that helps in the afternoon. We observe two hours in each period. Scores are rates per hour. An observer writes down the morning in two rows and the afternoon in one.

| Treatment | Two rows | Sum of rows | Three rows | Sum of rows | Benefit over four hours |
|---|---|---:|---|---:|---:|
| Morning | 2, 0 | 2 | 2, 2, 0 | 4 | 4 |
| Afternoon | 0, 3 | 3 | 0, 0, 3 | 3 | 6 |

The observer can change which treatment wins without changing anyone's experience. The same thing happens if one claimant gets two entries on a ballot. But some changes in resolution reveal facts that should change our minds. A report of “one unit per hour on average” could conceal two hours with no relief.

[TimeGranularity.lean](../Rati/Bridge/TimeGranularity.lean) checks the named results below. Run `lake build examples/TimeGranularity.lean` to check the [worked examples](../examples/TimeGranularity.lean). The ethical interpretations are proposals.

## 1. Inserting a boundary inside an unchanged experience

Record a finite history as a list of durations and experiences. In a chosen base unit, $(3,A),(2,B)$ and $(1,A),(2,A),(2,B)$ both expand to $AAABB$. Treat duration zero as empty. This model assumes a common discrete resolution for the records being compared. It makes no claim that time or experience has indivisible atoms.

**A local check is both necessary and sufficient.** In every past and future context, removing a zero-length entry and splitting $(d+e,A)$ into $(d,A),(e,A)$ must leave the observation unchanged. Then any two descriptions with the same expanded history give the same observation. The proof expands both descriptions one tick at a time (`canSplit_iff`).

An observation can be a scalar, a choice from a menu or, for each possible alternative, the pair of answers to “at least as good?” in both directions. That last choice preserves ties and incomparability separately. No arithmetic on values is needed.

Discarding all durations makes a stronger demand. Let $G$ be strictly better than $B$. If every run of identical entries can be shortened to one independently in each history, then $GGB$ and $GBB$ both become $GB$. Yet the first improves the middle period and leaves the others unchanged. This conflicts with strict responsiveness to a one-period improvement. [Repeating a common view](HISTORY_ORDER.md#2-who-gets-a-seat) in both alternatives avoids the conflict. The attempted reductions here identify different pairs of dates on the two sides.

## 2. What this forces on additive preferences

Assume the same rule $F(d,a)$ scores each constant interval of duration $d$ at level $a$, and scores add across intervals. Split one interval **on both sides of a decision**. We want every weak ranking to survive, allowing the rest of the two histories to have different scores.

Write $\Delta_d(a,b)=F(d,a)-F(d,b)$. The exact condition is

$$
\Delta_{d+e}(a,b)=\Delta_d(a,b)+\Delta_e(a,b).
$$

For necessity, take two equal-length intervals, experiencing $a$ then $b$ in one history and $b$ then $a$ in the other. They tie. Split only the first interval of both histories. Preserving the tie forces the equation. Sufficiency follows because all other contributions to the gap remain fixed. `sharedSplit_iff` proves the exchange test without subtraction, assuming addition preserves and reflects order. `sharedSplit_iff_gap` gives the equation for an ordered additive commutative group.

For natural durations the whole solution is

$$
F(n,a)=n\,u(a)+c(n).
$$

By `sharedSplit_iff_rate` all differences scale with duration. Choose any reference experience to recover the common offset. There is no restriction on how sharply $u$ bends with intensity. A moment of intense pain can be much worse than twice a moment of moderate pain.

The offset is subtle. A bonus of seven per **recorded row** cancels from every ranking on a shared grid. Let each option choose its own grid and the bonus can buy a spurious victory. If each record must keep its own score through subdivision, $c$ must itself be additive and can be absorbed into $u$ on natural durations. A nonlinear function applied to the final total may also preserve rankings. This characterization concerns the stipulated additive representation.

## 3. Which counting rules survive a split?

Suppose old records $i$ have weights $w_i$. Each new record $j$ inherits the assessment of its parent $f(j)$ and gets weight $v_j$. Normalize each collection to sum to one. For weighted sums on finite records, **all pairwise rankings survive exactly when**

$$
\sum_{j:f(j)=i}v_j=w_i\quad\text{for each }i.
$$

`regroup` proves sufficiency even without normalization. For necessity, compare a unit benefit confined to $i$ with a constant benefit of $w_i$ everywhere. They tie on the old description. The new description must preserve that tie (`weights_iff`). The theorem quantifies over all profiles. A restricted menu can hide a violation.

In the treatment experiment the original weights are $(1/2,1/2)$. The correct subdivision for a duration average gives $(1/4,1/4,1/2)$. Equal weights on the three reports give the morning two thirds of the influence. Duplicating **every** row equally would have hidden the problem.

There is a trap in extending this to an infinite future. Equal nonnegative real weights on all natural dates cannot sum to one. If each is zero their countable sum is zero, and if positive some finite prefix already exceeds one. One can still conserve duration on every finite interval. Choosing how to compare the resulting profiles as the horizon grows is a separate step.

For a weighted bargaining product with positive gains, exponents assigned to identical reports add. Dividing the original exponent among the reports keeps the product unchanged. If what looked like a single subject turns out to have two independently variable interests, the premise that every new entry simply inherits its parent's assessment fails. Whether two genuinely independent copies with identical assessments should share the old weight is a further moral question. The accounting identity tells us exactly where the decision enters.

## 4. Combining different experiences into one report

Compare two hours at levels $(0,2)$ with two hours at $(1,1)$. Both have mean one. A score of $u(x)=x^2$ per hour gives four versus two. A preference for maintaining a floor of one favors the second history. Both preferences can ignore boundaries inserted inside an unchanged experience.

Here is the extra assumption required to keep only the total input and the length. If the fine score is $u(a)+u(b)$ for natural inputs, then

$$
a+b=c+d\ \Longrightarrow\ u(a)+u(b)=u(c)+u(d)
$$

holds for all pairs **exactly when** $u(n)=u(0)+n[u(1)-u(0)]$ (`pool_iff`). Compare $(n,1)$ with $(n+1,0)$ to see why the increment has to be constant. This also suffices for longer blocks of a given length. The statement is discrete. Extending from natural inputs to arbitrary real inputs would need its own hypotheses.

This gives a practical distinction between averaging raw inputs and aggregating already assessed welfare. A nonlinear preference can keep the sum of the transformed values, a floor preference can retain the minimum, and a preference about order can require still more.

### Path dependence can be independent of resolution

Suppose the first two ticks of an uninterrupted activity are valuable and further repetition adds nothing. Scoring each row by $\min(d,2)$ lets an observer double the score of four ticks by drawing a line in the middle.

Instead carry the current run length $m$. A continuation of length $d$ earns

$$
\min(m+d,2)-\min(m,2).
$$

Update $m$ to $m+d$ and reset it only on a genuine change of activity. Two consecutive payments telescope. The value of the next two ticks depends on the past, and arbitrary subdivisions make no difference.

More generally let $T_d^a$ update a state containing any relevant memory and accumulated value. With $T_0^a$ the identity, the equation

$$
T_{d+e}^a=T_e^a\circ T_d^a
$$

is equivalent on natural durations to iterating the unit update $d$ times for each segment of length $d$ (`split_state_iff`). This checks exact state equality. If some state differences never affect any continuation ranking, the [weaker memory criterion](HISTORY_ORDER.md#4-does-the-preference-actually-depend-on-the-past) lets us ignore them.

## 5. What changes at infinity?

Even perfect accounting at every retained boundary can miss a decision. A program gives two units at even dates starting at zero and costs two at odd dates. It also charges one unit up front.

| Elapsed ticks | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Net flow | 1 | −2 | 2 | −2 | 2 | −2 |
| Cumulative gap | 1 | −1 | 1 | −1 | 1 | −1 |

Both the odd and even clocks leave at most two ticks between readings. One always recommends the program, the other always rejects it (`opposite_phases` in the examples). On the full clock neither weak comparison holds eventually. The two clocks agree about how to add. They disagree about where to stop.

Two results help diagnose this.

**When is sampling safe?** Suppose truth of the test at consecutive retained boundaries implies truth everywhere in between. Then eventual truth on an unbounded clock is equivalent to eventual truth at every tick (`sample_iff`). For cumulative comparisons, it suffices that the gap move monotonically within each block. The direction can change across blocks (`sample_cumulative_iff`). This covers subdividing intervals with constant scalar rates. It also explains the danger of merging a gain and a repayment. The gap can rise and fall inside a block whose endpoints tie.

**When can no clock hide a failure?** Allow any clock that keeps at least one date in every $k$ consecutive ticks, with $k>0$. For an arbitrary test $P$, `no_clock_iff` proves

$$
\begin{aligned}
&\text{No allowed clock eventually sees only passes}\\
&\qquad\Longleftrightarrow
\text{there are arbitrarily late runs of }k\text{ consecutive failures.}
\end{aligned}
$$

Every such run catches every allowed clock. Conversely, if eventually every window of length $k$ contains a pass, keep all early dates and then keep exactly the passes. This construction is deliberately allowed to depend on the history. A clock chosen before seeing the outcomes, or a fixed periodic instrument, is a different restriction.

Apply this criterion separately to both weak comparisons. If positive and negative cumulative gaps each persist for arbitrarily long stretches arbitrarily late, **incomparability survives every clock with any fixed finite gap bound**. Rapid oscillation and slow oscillation can therefore behave very differently even with identical upper and lower limits.

## What I would ask of a preference model

1. If we insert a label inside an unchanged episode, which state variables reset? A reset needs a reason.
2. If we merge dissimilar moments, what information must the summary retain for every continuation? Duration alone may be insufficient.
3. If we split a person or a timestep into several reports, what happened to the original weight? A claim about new beneficiaries goes beyond a change of description.
4. If a limiting verdict changes with the clock, is there a reason to privilege one set of stopping points? A therapy completed in pairs of doses might supply one. A spreadsheet displaying two rows at a time supplies very little.

This leaves a role for physics without requiring a theory of minds up front. The mathematics identifies which distinctions a rule needs. A physical or psychological account can then try to establish whether a proposed split preserves those distinctions.
