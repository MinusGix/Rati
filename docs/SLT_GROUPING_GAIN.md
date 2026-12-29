# When the same signs are worth a logarithm more

Consider two ways of spending exactly the same observation budget
as a demonstrator's mismatch vanishes. In round $i=1,2,\ldots$
observe $i$ signs at mismatch $d_i=1/\sqrt i$.

| Design | People in round $i$ | Signs per person | Exposure per person |
| --- | ---: | ---: | ---: |
| Grouped | $1$ | $i$ | $1$ |
| Separate | $i$ | $1$ | $1/i$ |

A person has signal $x=\pm1$. Each sign has conditional mean
$\tanh(d_i x)$. People are independent given the population,
and signs from one person are independent given that person's
signal. Keep every record, including who supplied which signs.
Both designs have exposure $B=n$ through round $n$.

The prior assigns fixed mass $0<p<1$ to an all-high population.
In the remaining prior mass, the fraction $v$ of low-signal
people is uniform. The losses for predicting high and low are
$4Cv$ and $4(1-v)$. The learner acts on the posterior for a
new person. Regret is integrated over the prior and the noisy data.

## A concrete separation

At price $C_n=3\sqrt{n/\log n}$ for $n>1$, the
[matched example](../RatiSLTExamples/UnitRecords.lean) proves

$$
 R_{\rm grouped}\asymp\frac{1}{\sqrt{n\log n}},\qquad
 R_{\rm separate}\asymp\sqrt{\frac{\log n}{n}},\qquad
 \frac{R_{\rm separate}}{R_{\rm grouped}}\asymp\log n.
$$

The [limiting curve](SLT_EFFECTIVE_SWITCH.md) sharpens the
separate rate to $R_{\rm separate}\sim(1-p)\sqrt{\log n/n}/6$.

For fixed $0<p<1$, [maximum conditional regret](SLT_WORST_POPULATION.md)
tends to $2$ for separate records and $0$ for grouped records.

Both learn the decision. The difference is how much regret
remains. Grouping signs makes it easier to distinguish a rare
low-signal individual from noise in a high-signal individual's
actions. It raises the [contamination information](SLT_RECORD_INFORMATION.md)
per unit of exposure from a limiting $4$ to $e^4-1$. The same
price is now on opposite sides of the [price threshold](SLT_TRANSITION_WIDTH.md)
in the two experiments, since $4<3^2<e^4-1$.

[`grouping_gain`](../RatiSLTExamples/GroupingGain.lean) proves the
general version. Allow arbitrary headcounts and suppose $B\to\infty$,
$d_i\to0$ and $m_i d_i^2\to r>0$. For every constant $b$ in the
nonempty interval

$$
 2<b<\sqrt{(e^{4r}-1)/r},
$$

splitting each person's record into independent people costs
a factor of order $\log B$ at price $b\sqrt{B/\log B}$.

## This is the maximum order at fixed prior

Consider two schedules with the same exposure at each horizon,
with per-person exposure bounded and $B\to\infty$. For any price
sequence eventually at least two, and any atom mass sequence
bounded away from one, [`allocation_log`](../RatiSLTExamples/AllocationLog.lean)
gives

$$
 R_1=O((\log B)\,R_2).
$$

The schedules can even use different mismatches. Interchanging
the schedules gives the reverse bound. A
[finite comparison of the rate formulas](../RatiSLTExamples/AllocationBound.lean)
also works with arbitrary moving atom mass. The factor then has
order at most $1+\min\{U,B/(1+C)^2\}$ up to a constant, where $U$
is the [log prior penalty](SLT_SWITCH_INFORMATION.md).

There is a directional result when sign counts and mismatches
agree in every round and the grouped records are weakly longer.
[`longer_regret`](../RatiSLTExamples/AllocationRegret.lean) gives
$R_{\rm grouped}=O(R_{\rm separate})$. It permits any moving
atom mass, including values arbitrarily close to one. It needs
bounded information per person in the longer records.
This is a comparison up to constants for the stated prediction
task. It asserts neither an exact finite-sample ordering of regret
nor a comparison for arbitrary utilities.

## A stationary-source theorem behind the comparison

Let $Q_m$ be consistent block laws on an arbitrary finite alphabet.
Dropping the leftmost or rightmost symbol of $Q_{m+1}$ must give
$Q_m$. For a strictly positive law $P$ on one symbol, put
$D_m=D_{\rm KL}(Q_m\Vert P^{\otimes m})$.

[The chain rule](../Rati/Learning/RecordIncrement.lean) identifies
$D_{m+1}-D_m$ with the expected divergence of the forecast for the
first symbol given its $m$ successors from $P$. Marginalizing the
last symbol by the log-sum inequality proves that this increment
is nondecreasing. Since $D_0=0$, the
[allocation inequalities](../Rati/Learning/RecordLength.lean) follow.

* $D_i/i\le D_j/j$ for $1\le i\le j$. This compares any two
  equal-length allocations of a fixed symbol count, including
  lengths that do not divide one another.
* $D_{i+k}-D_i\le D_{j+k}-D_j$ for $i\le j$. Adding a block of
  $k$ observations to a longer record gives at least as much KL.

Stationarity [survives mixing](../RatiSLT/StationaryMixtures.lean)
once per person. Therefore, testing **any** signal population against
**any** pure type at equal sign counts gives at least as much
[exact KL with longer records](../RatiSLT/AllocationEntropy.lean).
This part needs no bound on information per person. Combining
it with the [two-law regret theorem](SLT_SWITCH_INFORMATION.md)
gives the directional result above.

For a different mechanism, [one pair versus two singles](SLT_EQUAL_ACTIONS.md)
concerns general populations and losing the ability to estimate a
second moment. Here both designs can identify the unknown fraction.
