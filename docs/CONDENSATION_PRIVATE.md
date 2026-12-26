# How much private detail does the optimum need?

Suppose a pair of fair bits disagrees with probability $0<p<1/2$. Each instrument gives a richer report from which its own bit can be recovered. The two reports have mutual information $\log 2-h(p)$, the same as the original bits. We impose no product form on the instruments and allow any finite hidden randomness at the encoder.

**Above the [crossing](PARITY_THRESHOLD.md) $p_\star\simeq0.15895568$, the smallest experiment attaining the unrestricted optimum has nine worlds.** Each reader needs three distinct reports. On nine worlds the experiment and the optimal shared partition are determined up to the choice of priority, the marked bit value and relabeling. At the crossing nine is also the smallest number of worlds on which two optimizers give the [large difference in prediction](CONDENSATION_FRONTIERS.md#an-operational-separation).

## A nine-cell example

Give the row reader priority and mark the bit value one. Use the [pinned event rates](PARITY_BUDGET.md) $0<q<r<1/2$. When a bit is zero, report zero. When it is one, report a miss or a hit. The row reader hits with probability $q$ conditional on a one, the column reader with probability $r$. Draw independently conditional on the bits. The shared message is

| Row report | Zero | One, miss | One, hit |
| --- | --- | --- | --- |
| Zero | quiet | quiet | column |
| One, miss | quiet | quiet | column |
| One, hit | row | row | row |

The three row probabilities are $1/2,(1-q)/2,q/2$. The column probabilities use $r$ in place of $q$. Multiply the row and column probabilities by each other and then by $2(1-p)$ for equal bits or $2p$ for different bits. For example the bottom right cell has probability $(1-p)qr/2$. Keep the original reports in the private slots for exact recovery. All nine cells have positive probability.

These three reports are different from a three-atom mask. A mask is an extra draw even on zero. Here zero has no additional detail. Two independent binary masks on top of two bits would give sixteen worlds. Their extra outcomes on zero are unnecessary for this optimum.

When the observations arrive as unlabeled counts, [recover the bits and noise first](PARITY_RECOVERY.md). In that setting [rational weights exclude exact flag optimality](PARITY_RATIONAL.md) at or above the crossing.

## How to recognize every solution

Let $X_i$ be the reports, $B_i$ the recovered bits and $S$ the proposed shared record. To test whether the given source can attain the optimum above the crossing, choose the priority reader and a bit value $c$. Look for a **subset of local reports** among the reports of $c$ on each side. The conditional probabilities of the two subsets must be exactly $q$ and $r$ in priority order. Try either priority and either $c$.

* If these events exist, collapse each report to the other bit, a miss, or a hit. The [joint law](../Rati/Condensation/ParityRefinedTable.lean) is forced to be the table above. Reading the indicated cell gives an optimizer.
* Conversely every optimal shared partition [has this form](../Rati/Condensation/ParityTernaryMinimum.lean). Splitting worlds by hidden encoder coins cannot supply a missing event. The [full record theorem](../Rati/Condensation/ParityRefinedSolution.lean) also requires each private slot to be determined by its own report and the shared label, in addition to exact decodability.
* The [projection is unique](../Rati/Condensation/ParityTernaryUnique.lean) for a given optimal flag partition. Find the local reports on which the whole announcement is constant. Those are exactly the priority hits. They identify the priority side and $c$. On a priority miss, comparing the announcement with quiet reveals the second test. Every column meets a priority miss, so this works even for columns where a particular announcement hid the second test.
* The projection hits all nine cells. At minimum size it is a bijection. The [three local masses](../Rati/Condensation/ParityTernaryRigid.lean) distinguish the other bit, miss and hit, and $q<r$ identifies priority. Thus on a fixed nine-world source above the crossing the optimal shared partition is unique. A larger source can have different choices of the two subsets.

Below $p_\star$ the agreement gate already attains the optimum on the four bit pairs. At $p_\star$ the gate remains optimal on every such refinement, and flags join it exactly when the subset test passes. [`Experiment.split_iff` and `least_split`](../Rati/Condensation/ParityRefinedSplit.lean) characterize the separation at the crossing. The gate allows errors below $8\%$ on both bits. From the optimal flags every decoder has error above $39.1\%$ on either bit. On both encodings the intended readers still reconstruct their own reports without error.

## Why this covers arbitrary private information

The [simulation theorem](../Rati/Condensation/PrivateMasks.lean) works for **any finite family** of readers. Write $X=(X_i)_i$ for the old reports and $Y=(Y_i)_i$ for finer reports. Each $Y_i$ determines $X_i$. Use total correlation
$$
T(X)=\sum_i H(X_i)-H(X).
$$
For two readers this is mutual information. Draw $X$ with its original distribution. Have each reader independently simulate its finer report from the conditional distribution given just its own $X_i$. Call the resulting distribution $Q$. The [exact discrepancy](../Rati/Condensation/RefinementInformation.lean) is
$$
D(P_Y\Vert Q)=T(Y)-T(X).
$$
In particular equality of total correlations forces the entire joint law of the finer readings. This includes zeros in the original table. In the binary example every combination of occupied rows and columns occurs because all four bit pairs have positive probability.

Lean constructs the draws from independent copies of a **single finite law**. One extra independent draw hidden from all readers reconstructs the rest of the finer experiment conditionally on its readings. On this simulation one can [copy every old code](../Rati/Condensation/PrivateExtension.lean) and append the local mask information in the private slots. Every group's excess is unchanged. The original readings, the shared labels and all decisions about those readings keep their joint law. An unobserved variable of the original coarse world need not be preserved pointwise.

More generally, let $V$ be the smallest worst excess. Even when $T$ increases,
$$
V(Y)-V(X)\le T(Y)-T(X).
$$
The [proof for all groups](../Rati/Condensation/PrivateRecords.lean) uses [monotonicity of the gain](../Rati/Condensation/RefinementGain.lean) under inclusion of groups. So the saving $T-V$ over keeping everything private cannot fall. When $T$ stays fixed, more private detail can lower the best cost. The nine-cell example shows precisely how this happens for one noisy pair.

The [forecast criterion](CONDENSATION_FORECASTS.md) gives a converse comparison for the cost, identifies the coarsest local statistics preserving $T$ and proves that perfect condensation survives private refinement for any number of readers.

The nine-world minimum concerns refinement of the bit pair and optimization over shared and private records. It does not give the best code on every fixed richer experiment that fails the subset test. It also does not give the optimum for [two pairs](CONDENSATION_TWO.md).
