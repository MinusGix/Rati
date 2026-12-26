# How many hidden worlds can help?

The three allowed reports in the [missing-corner example](../examples/Condensation.lean) are $00,01,11$. The absent $10$ prevents perfect condensation at any strictly positive weights. Could one split each row into more and more hidden cases and make the excess arbitrarily small?

**No.** At each fixed law the error has a positive minimum, and at most **five worlds** suffice to reach it. This is a consequence of a general result for finite observations.

## A finite bound for every block at once

Let $E$ have $m$ positive-probability worlds and let $I$ have $n\ge1$ readers. Reader $i$ observes $X_i$. A finite extension has a probability-preserving projection to $E$. An encoder on that extension chooses a record $Y_B$ for each nonempty subset $B$ of readers. The records incident to $i$ must determine $X_i$ exactly. The private and shared alphabets may vary with the encoder.

Write $\chi(A)$ for the sum, over slots $B$ touching $A$, of $H(Y_B\mid (Y_C)_{C\supsetneq B})$. Define
$$
D(X)=\inf_{\text{finite extensions and decodable records}}\;
\max_{A\subseteq I}\bigl(\chi(A)-H(X_A)\bigr).
$$

[Minimum](../Rati/Condensation/Minimum.lean) defines this value as `Law.bestExcess` and proves the following results.

| Claim | Lean theorem |
|---|---|
| Every candidate has a replacement on at most $m+2^n-2$ worlds with no larger score on **any** block | [`Decodes.compress`](../Rati/Condensation/SupportBound.lean) |
| Every continuous loss nondecreasing in the block scores has a minimum within that bound | `Law.minimizer` |
| If different models meet simultaneous budgets to every positive tolerance, one bounded model meets them exactly | `Law.closed_budgets` |
| $D(X)=0$ precisely when there is a perfect model | `Law.bestExcess_eq_zero_iff` |
| $D(X)>0$ precisely when the [canonical full score](CONDENSATION.md#why-one-global-equality-works) exceeds $H(X_I)$ | `Law.gap_iff` |
| In every model some block incurs at least $D(X)$ excess | `Decodes.some_excess` |

The positive gap depends on the observable law. The offending block can depend on the candidate. For zero readers Lean uses truncated natural subtraction, giving $m$ worlds and one seed outcome.

### Why two extra rows suffice for two readers

Freeze the original record maps. At each world record the surprise of each slot given its strict supersets, using the **old** conditional probabilities. Its old expectation equals the slot charge. Under new weights on retained worlds the new conditional entropy is at most the expectation of the old surprise. This is [the conditional cross-entropy inequality](../Rati/Condensation/ConditionalCharge.lean).

There are $2^n-1$ nonempty slots. Preserve the expected surprises for all except the full slot, and decrease or preserve the remaining expectation. The base probabilities already fix the total mass. In all, $m+2^n-2$ linear constraints suffice. [`Law.Push.thin`](../Rati/Condensation/SupportBound.lean) uses [finite sparsification](../Rati/Condensation/Sparsify.lean) to meet those constraints with at most that many rows. Restricting the original maps preserves decoding. Adding the slot inequalities now gives every block inequality.

With bounded support the encoder can rename each realized label by one row carrying it. Unused rows get fresh labels. This leaves finitely many choices of maps. For each choice the allowed weights form a compact set. [WeightedScores](../Rati/Condensation/WeightedScores.lean) expresses every charge as a difference of entropies, continuous even when a mass vanishes. Deleting zero rows recovers a positive support. [CompactScores](../Rati/Condensation/CompactScores.lean) proves compactness for the **bounded** score set. Domination then transfers minima to the unrestricted problem.

## One seed independent of the observations

An extension with $k$ extra rows has another realization using an independent seed with at most $k+1$ values. For each base point, choose a row over it. A seed outcome specifies the choices for all base points. One probability per fiber follows from its total, so preserving the other $k$ row probabilities and the seed total is enough. [`Law.Push.small_seed`](../Rati/Condensation/SmallSeed.lean) sparsifies these choices.

Consequently the encoder can achieve the minimum on a product with at most $2^n-1$ seed values, regardless of $m$. The seed weights can be unequal. Only the encoder has access to this randomness. In particular it differs from an observed private mask.

| Readers | Bound on total worlds | Alternative bound on seed values |
|---|---|---|
| 1 | $m$ | 1 |
| 2 | $m+2$ | 3 |
| 3 | $m+6$ | 7 |

These are sufficient sizes. The two realizations can have different numbers of worlds. [SeedMinimum](../Rati/Condensation/SeedMinimum.lean) proves the general reduction. [TwoReaderMinimum](../Rati/Condensation/TwoReaderMinimum.lean) also shows that in the two-reader problem the private records may be the raw reports.

## Continuity across changes of support

On fixed finite report alphabets the function $D$ depends continuously on the joint probability table. Splitting an atom into hidden copies or deleting rows of probability zero leaves the value unchanged. The number of hidden worlds can even grow along a converging family.

The seed representation lets us optimize over the **same** simplex and finite list of decoding maps for all joint laws. Assign separate labels to unused positions to preserve decoding. [SeedValue](../Rati/Condensation/SeedValue.lean) proves continuity of this minimum. [ContinuousMinimum](../Rati/Condensation/ContinuousMinimum.lean) proves that the value agrees with the original optimization on every support, including refinements with many worlds giving the same joint tuple. The convergence statement is `Law.tendsto_bestExcess`.

This accounts for a distinction in the [noisy-parity example](CONDENSATION.md#a-discontinuity-in-the-canonical-construction). A tiny positive probability can immediately connect two components and change the canonical common part. The optimal worst excess still varies continuously. The [mask application](PARITY_ONSET.md) uses continuity and compactness to separate common binary masks from the unrestricted optimum.

## Verification boundary

All results above concern finite positive supports, exact decoding and Shannon entropy in nats. The compact optimizations are existence theorems over real weights. They give no assertion of sharpness of the support bounds, no general efficient procedure for the minimum, and no extension to arbitrary infinite laws. The rational [perfection checker](CONDENSATION.md#running-and-interpreting-the-checker) still decides the zero case directly.

Run `lake build examples.CondensationAudit` to build the [worked examples](../examples/Condensation.lean) and check the axioms of the imported condensation declarations.
