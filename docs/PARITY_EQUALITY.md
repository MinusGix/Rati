# All optimal noisy-parity records

A fair bit and its noisy copy are observed by two readers. Each reader also sees a private mask. The masks have arbitrary finite laws and are independent of each other and the bits. Allow any finite extension of this experiment. The goal is to decode each report from a private record and a shared record while minimizing the worst block excess.

There are **two ways to be optimal**. Only at the threshold $p_\star\approx0.158955682874116$ can the same noise level support both.

| Noise $p$ | Shared record up to relabeling | Realized labels | Which mask laws attain the unrestricted minimum? |
|---|---|---:|---|
| $0<p<p_\star$ | Single out one agreeing pair of bits | 2 | All pairs |
| $p=p_\star$ | Either the agreement gate or the ordered flags | 2 or 3 | All pairs for the gate, the event test below for the flags |
| $p_\star<p<1/2$ | Ordered flags | 3 | Exactly the pairs passing the event test |

For rational noise at or above the crossing, [at least one required mark is irrational](PARITY_RATIONAL.md). A finite rational mask on both sides can approach the flag optimum arbitrarily closely by increasing the supply of private randomness.

**Lean verifies the whole classification.** Theorem [`Masks.fullSolution`](../Rati/Condensation/ParitySolution.lean) covers every $0<p<1/2$ with no table hypothesis. The [proof guide](PARITY_SOLUTION.md) explains the distinction between ruling out cheaper tables and recovering a priority partition at an exact tie.

Above the threshold the [approximate event test](PARITY_COMMON_MASK.md#why-the-peak-governs-the-entire-interval) characterizes convergence of the best prices, even for varying finite alphabets. It applies to the probabilities available on each mask. The partition classification on this page concerns exact optimizers.

## Reading the two solutions

Let $X,Y$ be the reports, $S$ the shared record, $I=I(X;Y)=\log 2-h(p)$ and $V$ the [pinned value](PARITY_PINNING.md). Entropies are in nats. Write $A=H(S\mid X)$, $B=H(S\mid Y)$ and $J=I+A+B-H(S)$. With raw private records the cost is $\max(A,B,J)$. This is the minimum at fixed $S$.

* **Agreement gate.** Pick $b=0$ or $1$ and announce whether both bits equal $b$. These are AND and OR up to relabeling. Here $A=B=V=h(p)/2$ and $H(S)=h((1-p)/2)$. In particular $J<V$.
* **Ordered flags.** Pick a priority order and a common bit value $b$. Each reader qualifies when its bit equals $b$ and its mask lies in its chosen event. Announce the first qualifying reader or neither. The two event probabilities in priority order must be the unique [pinned marks](PARITY_PINNING.md#one-inverse-used-twice) $q,r$. Here $A=B=J=V$ and $H(S)=I+V$.

The two types have an intrinsic distinction, even at the crossing. For **any optimum**,

$$
\begin{aligned}
|\operatorname{range} S|=2&\iff I(S;X)=I(S;Y)>I(X;Y),\\
|\operatorname{range} S|=3&\iff I(S;X)=I(S;Y)=I(X;Y).
\end{aligned}
$$

For the strict inequality use $h(p)>2p\log 2$ and $h((1-p)/2)\ge(1-p)\log 2$, both from the entropy chord. [GateShared.info_gt and OptimalShared.balanced_iff_three](../Rati/Condensation/ParityOptimalMasks.lean) prove the information test. The premise of optimality matters. Appending fresh independent randomness to $S$ preserves the pairwise informations and raises the costs.

**Private slots.** Each private record must still decode its report together with $S$. Conversely, the report and $S$ must determine that private record. The [two-reader accounting](../Rati/Condensation/TwoReader.lean) makes this condition necessary because both singleton budgets are tight. It is sufficient as well. The empty-set slot is uncharged. Changing any contributing slot between copies of one original world costs strictly more than the minimum. See [TiesOnFour.optimal_iff and strict_of_random](../Rati/Condensation/ParityAllTies.lean).

## The event test

For a law $\mu$ let $\mathcal E(\mu)$ be its finite set of subset probabilities. Given mask laws $\mu,\nu$, the three-label solution is available at and above the crossing precisely when

$$
(q,r)\in\mathcal E(\mu)\times\mathcal E(\nu)
\quad\text{or}\quad
(r,q)\in\mathcal E(\mu)\times\mathcal E(\nu).
$$

[ParityOptimalMasks](../Rati/Condensation/ParityOptimalMasks.lean) proves this with arbitrary extensions and shared alphabets in `TiesOnFour.count_iff`. For the test without a prescribed number of labels use `TiesOnFour.mask_iff`. The construction in `TiesOnFour.realize` needs no extension.

Different binary biases suffice. If the laws must be identical, the least number of atoms **strictly above** the crossing is three. Since $0<q<r$ and $q+r<1$, a pair of events of those probabilities requires a point in the first, one in the second outside the first, and one outside both. Conversely use masses $(q,r-q,1-r)$ and mark the first atom on one side and the first two on the other. [ParityCommonMask](../Rati/Condensation/ParityCommonMask.lean) gives the counting argument. At the crossing even a pair of constant masks can use the gate.

The [minimum for a prescribed pair](PARITY_ONSET.md) is attained. Failing the test above the crossing therefore costs a positive amount, even with arbitrary hidden randomness. For identical binary masks the gap is uniform in the bias at each such noise. The event test **at the crossing** has a further meaning. It decides which fixed pairs can beat the gate immediately to its right.

If only one reader's law is fixed, [inverting the two marks](PARITY_PEAK.md#can-one-fixed-mask-ever-be-optimal) gives a finite list of noise levels above the crossing. A uniform eight-point mask can attain the optimum with a suitable partner at exactly two of them.

## Why the gate is forced

Call $S$ **frequent** if one of its realized labels has surprise $-\log\Pr(S=z)\le 2V$. Use a closed inequality to include exact ties. Suppose a candidate costs at most $V$ and has no such label.

[Concentration](../Rati/Condensation/ParityConcentration.lean) says that if $A+B<c\le h(p)$, some realized surprise is below $c$. Taking $c=2V$ forces $A=B=V$. If $2V<h(p)$, take $c$ to be the smaller of $h(p)$ and the minimum surprise. This again contradicts concentration. Therefore $p\le p_\star$ and $2V=h(p)$. [ParityFrequentTie](../Rati/Condensation/ParityFrequentTie.lean) proves both steps.

Represent the finite extension by an independent seed. Fix the masks and seed to get a section $f$ on the four bit pairs. Write $A_f,B_f$ for its conditional entropies given the individual bits. The [gain comparison](../Rati/Condensation/ParitySquareSections.lean) and cross entropy give

$$
H(S)-A-B
\ \le\ \mathbb E_f[H(f)-A_f-B_f]
\ \le\ \mathbb E_f\mathbb E_{\rm bits}[-\log\Pr(S=f)-h(p)]
\ =\ H(S)-h(p).
$$

Here $\Pr(S=f)$ is the full law's probability of the label at the sampled cell. A nonconstant section changes at least two edges of the square. Each changing edge contributes $h(p)/2$ to $A_f+B_f$. A constant section has zero gain and the second inequality is strict on it because every surprise exceeds $h(p)$. Both ends of the display are equal. Thus every section is nonconstant and spends at least $h(p)$.

Now bound $A_f,B_f$ separately by charging the original conditional surprises given the reports. The charges average to $A+B=h(p)$, so each of the two inequalities is an equality on **every** section. [ParitySquareEquality](../Rati/Condensation/ParitySquareEquality.lean) and [ConditionalCharge](../Rati/Condensation/ConditionalCharge.lean) show that the original conditional label distributions are preserved.

In a fixed row there are only two cells, of conditional masses $1-p$ and $p$. They are unequal, so the distribution of labels specifies the entry in each cell. Holding the first mask fixed now lets us vary the second mask and seed freely. The column argument lets us vary the first mask. Hence [all sections agree](../Rati/Condensation/ParitySquareReports.lean). On the remaining two-bit square, $A=B=h(p)/2$ permits just one changing row and one changing column. The joint budget rules out merging the two agreements. This leaves exactly [the two gates](../Rati/Condensation/ParitySquareGate.lean).

## Why compressing a table preserves all the ties

For a frequent candidate the [four-report reduction](PARITY_THRESHOLD.md#why-four-reports-per-reader-suffice) gives a smaller table that costs no more. For the value alone this suffices. To classify all optimal records one must recover the deleted rows and columns.

**Keep the column and its label together.** Compress the rows first. [Axis.reduce_rows](../Rati/Condensation/ParityCompression.lean) bounds the new $B$ by its cross entropy under the old conditional law and bounds that cross entropy by the old $B$. In the smaller table $B=V$. Indeed, a frequent smaller table is handled by the classification on that size, and any other cheap table saturates both singleton budgets by the preceding argument. Thus there is equality throughout. The entire joint law of $(S,Y)$ agrees in the two tables. In particular the smaller table really is frequent.

**Recover every row.** In the smaller ordered rule, let $v=v(Y)$ be the column reader's flag. Consider

$$
 H(v\mid X)\le H(S\mid X)+H(v\mid S).
$$

This is an equality in the smaller table. If columns have priority, $v$ is known from $S$. If rows have priority, $v$ is hidden only when a row wins. All winning rows have the same bit, so [the conditional law of the hidden flag is the same on every such row](../Rati/Condensation/ParityFlagReply.lean).

The left side depends only on the column law and the bit channel, and the last term only on $(S,Y)$. The middle term $H(S\mid X)$ cannot exceed the smaller table's $V$. Therefore the original table also has equality. By the chain rule this means

$$H(S\mid X,v)=0,\qquad I(v;X\mid S)=0.$$

Consequently two columns of the same flag agree on each row. If $S(i,j)=S(k,l)$, conditional independence allows the flag from column $j$ together with row $k$ over this label, so $S(k,j)=S(i,j)$. This is the [copy argument](../Rati/Condensation/ParityFlagCopy.lean).

When columns have priority, marked columns are fixed and an entry in any unmarked column specifies the row. When rows have priority, the row-win label is available in every column. A row displaying it once must display it everywhere. Each other entry is the only remaining label available in its column. Thus [each restored row copies a reduced row](../Rati/Condensation/ParityFlagLift.lean). The [local flag theorem](PARITY_PINNING.md#which-bit-should-the-readers-flag) recovers the exact rates on the original weights.

Apply this reasoning in the other orientation to recover the columns. [ParityFlagReduction](../Rati/Condensation/ParityFlagReduction.lean) proves the two steps for arbitrary alphabets. Finally, revealing the independent seed to one reader preserves the distribution of $S$. Equality in conditional entropy and the row property of a priority table [remove the seed](PARITY_EXACT_FLAGS.md#why-hidden-randomness-cannot-help-even-in-a-tie). This also rules out secretly randomizing between the two types of optimizer at the crossing.

## What the checker must distinguish

[FlagsOnFour](../Rati/Condensation/ParityFlagReduction.lean) asks about deterministic tables with at most four reports on each side, at most sixteen labels and a frequent label. The report marginals have a fair bit each, and the two bits have flip probability $p$. Given the bits, sample each report independently from its own conditional law. For every such table costing at most $V$, require just **the pattern of a local priority partition in one order or the other**. The Boolean tests on rows and columns are arbitrary. Lean derives the bit choice, rates and noise restriction.

[ParityEquality](../Rati/Condensation/ParityEquality.lean) proves `fullSolution_iff` for each noise level. The reverse direction samples the table with two private masks, preserving its label law at no greater cost. A gate is never frequent in its optimal range. Restricting the resulting local flags to one preimage per report gives the required pattern. The theorem `allSolutions_iff` limits the test to the open interval $0.157<p<0.30$, recorded as `MiddleFlags`. [ParitySolution](../Rati/Condensation/ParitySolution.lean) proves this condition in `middleFlags` using four subdivisions of closed noise intervals.

### Strict interval certificates

For the independent enumeration use [all three checker modes](PARITY_PINNING.md#reproduction). Lean proves $2V<-\log(1-0.356)$ everywhere from the [unique peak](PARITY_PEAK.md), in `pinScore_cap`. Thus even the closed surprise test forces the mass outside the frequent label to be less than $0.356$. In the middle interval [the sharp gain estimate](PARITY_MASKS.md#a-sharp-bound-per-exceptional-outcome) improves this to $m<0.31$ for a candidate costing at most $V$. The checker uses the wider bound. A constant label also fails since $I>V$.

1. Outside the local boxes, `separated` in [parity_threshold.cpp](../examples/parity_threshold.cpp) requires a **strictly positive** price sum at every corner, with the same prices throughout the box. A cheap frequent table would have all four margins nonpositive.
2. Inside a local box, fix the two group weights and $p$. Use the same prices for all four extreme choices of the two spare shares. The ideal core has nonnegative margin by [the pinning calculation](PARITY_PINNING.md#handling-an-exact-tie-at-every-noise-level). Every nonideal extreme has strictly positive margin for all the price choices.
3. Interpolate the spare shares. If a positive-weight spare differs from its assigned row or column on the core, a nonideal extreme has positive interpolation weight. If both spares are copies on the core but the intersection is wrong, the extreme with both present has positive weight whenever both spares are present. Either case costs strictly more than $V$. What remains is a priority table with only copies on positive support. Zero-weight padding has no effect.

[Prices.interpolate_strict and Prices.exclude_tie](../Rati/Condensation/ParityInterpolation.lean) prove the strict interpolation and exclusion steps. `FlagsOnFour.of_prices` turns strict separation of all nonlocal tables into the required shape statement. The C++ traversal and its interval calculations are optional. Lean checks its own [cover of flag probabilities](PARITY_SOLUTION.md).

```sh
lake build Rati.Condensation.ParitySolution examples/Condensation.lean
```

The [Lean example](../examples/Condensation.lean) applies the global classification to fixed mask laws and both label counts at the crossing.
