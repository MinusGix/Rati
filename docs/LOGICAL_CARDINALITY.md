# Every countable sublanguage can be safe while the full market fails

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Finite ticket tests](../Rati/LogicalInduction/UniversalExistence.lean) · [Payoff profiles](LOGICAL_PROFILES.md)

Over $\mathbb Q$, every countable selection of claims in the following example admits constant prices safe against all trading schedules. Yet **no market on all the claims is safe**, even with changing prices. [`Dyadic.rational_separation`](../Rati/LogicalInduction/UniversalCardinality.lean) proves both statements for one static, countable set of worlds.

## A market that passes every finite test

A world $F$ is a finite subset of $\mathbb N$. A claim $x$ is an infinite bitstream. Its payoff is a finite sum in $[0,1]$,

$$
v_F(x)=\sum_{i\in F} x_i\,2^{-(i+1)}.
$$

A ticket names a finite signed portfolio, a guaranteed payoff floor and a world where it wins some amount above the floor. At test constant $D=2$ the ticket demands at least the midpoint of its floor and its winning payoff.

Given any finite list of tickets, take the union $U$ of their winning worlds. Quote every claim at $v_U(x)/2$. For each winner $F$, the world $U\setminus F$ is also plausible and

$$
v_U=v_F+v_{U\setminus F}.
$$

The portfolio pays at least its floor on the complementary world. Hence one quote covers the entire list. [`finite_quotes` and `balanced`](../Rati/LogicalInduction/UniversalCardinalityDyadic.lean) establish this for every starting date.

At depth $K$, any portfolio risking at most one gains at most $K$. For each countable selection and each $\delta>0$, `countable_center` gives prices of depth $1+\delta$ on that selection. Holding those prices fixed gives safety. Different selections may use different prices.

## Why changing prices cannot help

[Unrestricted safety](../Rati/LogicalInduction/UniversalDepth.lean) would force a finite depth $K$ on some day. Write $p$ for that day's prices and $q_i$ for the price of the singleton bit at $i$. By trading singletons and subtracting finite prefixes from a claim, `atom_lower`, `atom_upper` and `price_bounds` give

$$
\frac{2^{-(i+1)}}{K+1}\le q_i\le 2^{-(i+1)},\qquad
0\le p(x)-\sum_{i<n}x_i q_i\le 2^{-n}.
$$

Choose $d$ with $2^d>K+1$. Repeat each bit of every stream $d+1$ times. At the first differing block starting at $i$, the stream with a one adds at least $q_i$. The other adds at most $2^{-(i+d+1)}$ after all its zeros. The first amount is strictly larger. Thus [`price_injective`](../Rati/LogicalInduction/UniversalCardinality.lean) embeds all bitstreams into the price field, impossible for any countable field.

## The exact boundary is order completeness

For an Archimedean ordered field $R$, [`exists_iff_complete`](../Rati/LogicalInduction/UniversalCardinalityField.lean) proves that this same market has a safe pricing path exactly when every nonempty bounded-above subset of $R$ has a supremum.

Here is why even a large incomplete field fails. Starting from $a$ in such a set, maintain a lower approximation below every upper bound, with an upper bound at distance $B2^{-n}$. Advance by whole multiples of $q_n$, stopping just before crossing the cut. The singleton inequalities ensure that the distance halves and the digits are uniformly bounded by one integer $m$. Encode each digit $d_i$ by setting bit $i$ in the first $d_i$ of $m$ streams. By the prefix bounds, $a$ plus the sum of their prices realizes the supremum in $R$.

Conversely [`Balanced.fixed`](../Rati/LogicalInduction/UniversalFixed.lean) supplies exact depth one over complete fields. The resulting `balance_suffices_iff_complete` characterizes when the finite tests suffice across **all** shrinking streams with individually bounded initial payoffs and arbitrary claim cardinality. The [one-claim interval construction](../Rati/LogicalInduction/UniversalCompleteness.lean) detects the same field property by asking whether safe moving prices always have a constant replacement.

Cardinality alone cannot tell us whether a particular language is safe. Keep all the dyadic claims and add one complementary world with profile $1-v_F$ for every original world $F$. Constant prices of $1/2$ are now safe even over $\mathbb Q$, since every profit has an equal and opposite loss by [reflection](../Rati/LogicalInduction/BooleanFrontierSyntax.lean).

Two other uses of size concern [how many reports identify a market](LOGICAL_OBSERVATION.md) and [how many evidence laws can share a reader](LOGICAL_ADVICE.md#two-size-thresholds). The latter problem already has distinct bounding and dominating thresholds with a countable claim language.
