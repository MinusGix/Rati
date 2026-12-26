# When independent masks first help noisy parity

**The threshold is $p_\star\approx0.15895568287411615723$.** The [four-cost certificate](PARITY_PEAK.md#the-spread-is-an-error-bar) puts it within $10^{-18}$ of this value. Here $p$ is the probability of a parity flip. It ranges over $0<p<1/2$. The question is whether *some* pair of finite independent private masks permits a strict improvement on the [unrestricted fair binary minimum](NOISY_PARITY.md).

| Noise | Answer |
|---|---|
| $p < p_\star$ | For every pair of independent masks, AND is optimal and the minimum is $h(p)/2$. |
| $p = p_\star$ | The same minimum holds. A three-label rule with two biased binary masks also attains it. |
| $p > p_\star$ | Some pair of independent binary masks strictly improves the old minimum. Identical uniform masks also work for all sufficiently large sizes, depending on $p$. |

The [test for fixed laws](PARITY_ONSET.md) is stronger near the crossing. Strict gains arbitrarily close above $p_\star$ require events of the two exact crossing probabilities. Identically distributed binary masks still give the old value on a nonzero interval, uniformly in the common bias.

The threshold concerns the **first possible improvement**. A particular mask law can still have the old minimum above this point. The [fair-mask crossover](NOISY_PARITY.md) near $0.17395$ is a different number.

[Lean proves](../Rati/Condensation/ParitySolution.lean) the [pinning formula](PARITY_PINNING.md) for the minimum over all finite independent mask laws and extensions. **Two biased binary masks and at most three shared labels suffice.** At the crossing, [all optimizers](PARITY_EQUALITY.md) are two-label agreement gates or three-label ordered flags. Near independence there is also a [sharp asymptotic formula](PARITY_HIGH_NOISE.md).

**The threshold is unconditional in Lean.** `Masks.helps_iff` uses the [verified converse](PARITY_SOLUTION.md) and the explicit construction. `Masks.fourReportBound` proves the equivalent small-table condition defined in [ParityThreshold](../Rati/Condensation/ParityThreshold.lean). A [single trial pair](PARITY_PINNING.md#two-bounds-from-one-trial) can certify either side of the crossing. The [integer enumeration](#independent-check-by-table-enumeration) below gives an independent calculation.

**When the population is unknown**, the [sample test](PARITY_SAMPLING.md) compares the fitted noise with a certified bracket for the crossing. At the exact crossing even an estimator that knows the bit conventions must usually abstain to keep a uniform error guarantee.

## A small example inside the gap

Let $B$ be fair and let $C$ be its noisy copy. As in [Independent private masks](PARITY_MASKS.md), the reports are $X=(B,U)$ and $Y=(C,V)$, where $U,V$ are independent of each other and of $(B,C)$. Keep both raw reports in their private slots. Mark a set of left mask values of probability $q$ and a set of right mask values of probability $r$. Share one message.

1. If $B=1$ and the left mask is marked, say **left**.
2. Otherwise, if $C=1$ and the right mask is marked, say **right**.
3. Otherwise say **neither**.

At $p=0.16$, mark one of eight equally likely left values and one of seven equally likely right values. The same numbers result from biased binary masks with $q=1/8$ and $r=1/7$. Even the **same law** works on both sides. Draw independently with probabilities $(7,1,48)/56$, marking the first value on the left and the first two on the right.

| Left excess | Right excess | Joint excess | Worst | Old minimum |
|---:|---:|---:|---:|---:|
| 0.215009397 | 0.216985664 | 0.218306092 | **0.218306092** | 0.219834940 |

All scores are in nats. [`eighth_seventh`](../Rati/Condensation/ParityBracket.lean) and the [Lean example](../examples/Condensation.lean) prove the strict comparison. The [Python check](../examples/parity_threshold.py) computes all three scores both from the formula and by summing the full tables.

## Where the number comes from

Write $L=\log 2$, $F(x)=-x\log x$ with $F(0)=0$, $h(x)=F(x)+F(1-x)$ and $d=1-p$. The mutual information is $I=L-h(p)$ for every mask pair. The old minimum is $T=\min\{h(p)/2,I\}$, equal to $h(p)/2$ throughout $p\le0.17$.

For any shared variable $S$, the [two-reader reduction](../Rati/Condensation/TwoReader.lean) bounds the worst excess below by the largest of $A=H(S\mid X)$, $B'=H(S\mid Y)$ and $J=I+A+B'-H(S)$. The raw private reports attain this bound. For the priority rule we get

$$
\begin{aligned}
 A&=H(S\mid X)=\tfrac12[h(pr)+(1-q)h(dr)],\\
 B'&=H(S\mid Y)=\tfrac12[h(pq)+h(dq)],\\
 J&=I+A+B'-H(S),\\
 H(S)&=F(s)+F(t)+F(1-s-t),\qquad s=q/2,\quad t=(1-dq)r/2.
\end{aligned}
$$

The left reader recognizes a left announcement and otherwise has to predict the right mark. The right reader knows its own eligibility, so its only uncertainty is whether the left reader won. [ParityPriority](../Rati/Condensation/ParityPriority.lean) proves these identities.

The crossing satisfies $A=B'=J=h(p)/2$. Equivalently the message and two reports have equal pairwise mutual information at the AND budget. The [scalar formula](PARITY_PINNING.md#one-inverse-used-twice) proves uniqueness on the full noise interval. The following bounds locate the solution.

$$
\begin{aligned}
0.158955682874110&<p_\star<0.158955682874120,\\
0.126736992994734&<q_\star<0.126736992994741,\\
0.147185985744091&<r_\star<0.147185985744101.
\end{aligned}
$$

For a strict improvement the crossing biases need no adjustment as $p$ increases above the threshold through $0.17$. The [optimal biases](PARITY_PINNING.md#what-the-marks-buy) vary with $p$. Both readers can draw independently from the **fixed** law $(q_\star,r_\star-q_\star,1-r_\star)$ and keep the same marking rule as in the example. Lean proves [`fixed_ternary`](../Rati/Condensation/ParityPriorityBound.lean) for the whole interval.

### The priority threshold in Lean

[ParityIntersection](../Rati/Condensation/ParityIntersection.lean) solves the equations in order. At each $p$ in the bracket, $B'=h(p)/2$ determines $q$, then $A=h(p)/2$ determines $r$. Both maps are continuous by uniqueness and closedness of their graphs in compact intervals. On this curve the last equation becomes

$$H(S)+h(p)/2=L.$$

Both biases rise with $p$. In the box, the smaller mass $s$ increases and stays below even the old $t$, while $s+t$ increases. Two transfers from larger to smaller masses show that $H(S)$ cannot decrease. The left side of the last equation is therefore strictly increasing. [RationalEntropy](../Rati/Condensation/RationalEntropy.lean) uses the logarithm series with a proved remainder to certify the [endpoint signs](../Rati/Condensation/ParityBracket.lean). The intermediate value theorem gives the exact root.

For fixed $q_\star,r_\star$, the [singleton differences](../Rati/Condensation/ParityMonotone.lean) $A-h(p)/2,B'-h(p)/2$ strictly decrease over $[0.11,0.17]$. Also $H(S)+h(p)/2$ increases. Since

$$
J-h(p)/2=(A-h(p)/2)+(B'-h(p)/2)+L-H(S)-h(p)/2,
$$

all three differences are negative for $p_\star<p\le0.17$. The [one-sided rule](../Rati/Condensation/ParityEighth.lean) covers $p\ge0.17$ by disabling the right mark. For fixed $p>p_\star$, costs vary continuously with the biases. If all atoms are sufficiently small, accumulating atoms up to the desired mass approximates it to within the largest atom. [ParityImprovement](../Rati/Condensation/ParityImprovement.lean) proves the binary and uniform claims.

There is a direct converse **for this family**. In $[0.11,p_\star]$, $q\ge q_\star$ forces $B'\ge h(p)/2$ by concavity in $q$ between $q_\star$ and $1$. With $q\le q_\star$, $r\ge r_\star$ likewise forces $A\ge h(p)/2$. For smaller biases, [thinning either mark](../Rati/Condensation/ParityThinning.lean) gives a joint cost at least the minimum over the four corners $\{0,q_\star\}\times\{0,r_\star\}$. One corner uses the crossing, one is constant, and the two one-sided cases follow from a rational entropy bound at $0.11$ and $0.16$. Below $0.11$ use [ParityLowNoise](../Rati/Condensation/ParityLowNoise.lean). This proves [`wins_iff_above`](../Rati/Condensation/ParityPriorityBound.lean) without enumeration.

## Why four reports per reader suffice

The converse must allow any shared variable. It may have any alphabet and depend on randomness outside the two reports. [`helps_iff_small`](../Rati/Condensation/ParityThreshold.lean) gives an exact test for the existence of any strict improvement.

1. **Remove hidden randomness.** Realize the extension by an [independent random table](../Rati/Condensation/IndependentSeed.lean) and give the table to the left reader as part of its mask. This can only lower $A$ and $J$. The argument searches over mask laws and keeps the right reader's marginal fixed.
2. **Split each bit separately.** A row $i$ carries a bit $b_i$ and weight $x_i=2\Pr(X=i)$. The weights sum to one *within each bit*. Similarly use $c_j,y_j$ on columns. Now $S$ is a deterministic matrix of labels with cell masses
   $$
   P_{ij}=x_i y_j f_{ij}/2,\qquad
   f_{ij}=\begin{cases}1-p&b_i=c_j,\\p&b_i\ne c_j.\end{cases}
   $$
   These more flexible splits can themselves be [sampled by independent masks](../Rati/Condensation/ParityAxis.lean). Each reader draws a table with one report for each bit and uses the entry for its actual bit. Seeing unused entries can only reduce the costs.
3. **Remove rows.** At the current distribution freeze the three conditional charges $-\log P(S\mid X)$, $-\log P(S\mid Y)$ and $-\log P(Y\mid S)$. Their expectations agree with the respective conditional entropies and [upper-bound them after reweighting](../Rati/Condensation/ConditionalCharge.lean). With columns fixed, these expectations are linear in row weights and $H(Y)$ is constant. Preserve total mass, one bit mass and the first two expectations. With more than four rows a nonzero direction preserves all four. Choose its sign to keep the third expectation from rising, then move until some row has weight zero. [Sparsify](../Rati/Condensation/Sparsify.lean) iterates the argument. All three costs are controlled since $B'-H(S)=H(Y\mid S)-H(Y)$.
4. **Remove columns** by the same argument with the readers exchanged. [ParityCompression](../Rati/Condensation/ParityCompression.lean) and [ParityReduction](../Rati/Condensation/ParityReduction.lean) give at most four rows, four columns and sixteen distinct labels.
5. **Single out a common label.** An improvement would require $A+B'<h(p)$. By [concentration](../Rati/Condensation/ParityConcentration.lean), some label $z$ then has surprise below $h(p)$. Since $h(p_\star)<-\log(1-0.356)$, the remaining mass $m=1-P(S=z)$ satisfies $m<0.356$. This step uses $p\le p_\star$. It applies on the reduced table by step 2 because the sampling preserves label masses.

### Why the optimum is attained

[ParityPadded](../Rati/Condensation/ParityPadded.lean) embeds the reduced tables into four positions per axis. Deleting unused positions preserves the label masses and costs. The theorem `Padded.four_iff` gives the four-report condition on this fixed grid, including its boundary. For each choice of bits and labels the nonnegative weights range over a compact set. Every entropy is continuous there because $F$ is continuous at zero. There are finitely many assignments of bits and labels. Thus the set of reduced costs is compact and has a minimum.

Take a minimizing table back to independent masks by step 2. For an axis with $k$ reports, each seed specifies one report for each of the two bits. To preserve the report distribution, omit one report probability per bit since the bit totals are fixed. Preserve the other $k-2$ probabilities and total seed mass. [BinarySeed](../Rati/Condensation/BinarySeed.lean) sparsifies the seed to at most $k-1\le3$ values. Steps 1–4 imply that the resulting model cannot cost less than the table minimum either.

[`optimum_le` and `optimum_attained`](../Rati/Condensation/ParityMaskMinimum.lean) give the two directions without any enumeration. In particular the [harmonic lower bound](PARITY_MASKS.md#a-bound-that-depends-only-on-the-flip-probability) is strictly below the optimized value for every fixed $p$. The bound on the number of mask values allows the two laws to differ.

## Independent check by table enumeration

The [Lean proof](PARITY_SOLUTION.md) works with the probabilities of two flags and never enumerates partitions. This section describes a second proof implemented by [parity_threshold.cpp](../examples/parity_threshold.cpp). Lean proves the real inequalities used for interpolation and partial labelings. The C++ traversal, coverage of shapes and interval evaluations are separate from the Lean build.

### One inequality for a whole region

Use the tangent
$$
\tau(p)=\tfrac12\left[h(p_\star)+(p-p_\star)\log\frac{1-p_\star}{p_\star}\right]\ge h(p)/2.
$$
Every strict improvement would make **all four** of the following quantities strictly negative.

$$
A-\tau,\quad B'-\tau,\quad L+A+B'-H(S)-3\tau,\quad m-0.356.
$$

For the joint term use $3\tau-h(p)\ge h(p)/2$. Thus it suffices to find a nonzero nonnegative vector whose dot product with these quantities is nonnegative. We call its entries prices. The checker now requires strict positivity away from the ideal patterns to [exclude other ties as well](PARITY_EQUALITY.md#strict-interval-certificates).

For each fixed labeling, the four quantities are separately concave in the row weights, column weights and $p$. For instance, with the column marginal fixed, use $B'-H(S)=H(Y\mid S)-H(Y)$. Conditional entropy is concave under mixing. Varying $p$ fixes both marginals. The other terms are affine or concave. Consequently, on two triangles of weights and an interval of noise, **the same prices** working at all $3\cdot3\cdot2$ corners suffice. Apply this argument one coordinate at a time. Omit zero-weight atoms at a corner. [`Prices.interpolate` and `Prices.exclude`](../Rati/Condensation/ParityInterpolation.lean) give the two steps.

### Complete coverage

Pad either axis with zero weights to length four. Sort the weights within each parity. There are just two shapes.

* A $2+2$ split has weights $(1-u,u,1-v,v)$ with $u,v\in[0,1/2]$. Split the square along $u+v=1/2$.
* A $3+1$ split has vertices $(1,0,0,1)$, $(1/2,1/2,0,1)$ and $(1/3,1/3,1/3,1)$. For a sorted triple $a\ge b\ge c$ of sum one the coefficients are $a-b,2(b-c),3c$.

Exchanging readers and complementing both bits leaves four pairs of shapes. The two triples can lie on equal or opposite bits. The noise interval is $[0.11,p_\star]$.

Choose the subset $D$ of cells whose labels differ from $z$. The empty choice is constant, with joint cost $I>T$. For each of the other $65{,}535$ subsets, cells in $D$ start unassigned. At a node the checker either certifies the whole region, bisects a triangle edge and checks both children, or assigns an unassigned cell in all possible ways. These ways are each existing rare label and one new label. Label names carry no information. The heuristic only chooses which split to try. Bisection replaces one endpoint of the chosen edge by its midpoint in each child, replacing opposite endpoints in the two children. Reaching the depth limit with an unresolved region fails the check.

As a cross-check, the checker counts the partitions covered, weighted by the fraction of the initial region at each leaf. With $k$ existing rare labels and $r$ unassigned cells the completion count satisfies $N(k,0)=1$ and $N(k,r+1)=kN(k,r)+N(k+1,r)$. After $d$ bisections each leaf counts for $2^{-d}N(k,r)$. This sum must equal $N(0,|D|)$ for each initial triangle pair and subset. The total over nonempty subsets is $\operatorname{Bell}(17)-1=82{,}864{,}869{,}803$. To see this, partition the sixteen cells together with one extra object denoting the common label. Even the redundant case in which the common label is absent is included.

### Lower bounds for a partial assignment

The checker bounds each cost at a corner **for every completion**. Interpolation applies to the costs of a fixed completed labeling. It does not require the auxiliary lower bounds themselves to be concave.

* For $A$, condition on one row. Write $u_g$ for the conditional mass already assigned to rare label $g$, and $v$ for the remaining unassigned mass. Start with the entropy terms for the known masses, including the common label. Add the least of $F(u_g+v)-F(u_g)$ over existing rare labels and $F(v)$ for a fresh label. Concavity bounds every way of splitting $v$ by this minimum. Average over rows. Use columns for $B'$.
* For $J$, use $I(X;Y\mid S)$, valid since the label is deterministic. The contribution of $z$ is known exactly. Write $a_i=P(D\mid X=i)$ and $b_j=P(D\mid Y=j)$. Its contribution is
  $$
  I-\sum_{(i,j)\in D} P_{ij}\log(2f_{ij})
   +\sum_i\tfrac{x_i}{2}F(1-a_i)+\sum_j\tfrac{y_j}{2}F(1-b_j)-F(1-m).
  $$
* For rare label $g$, let $u_i,v_j$ be the *joint* masses already assigned to it by row and column. Let $M$ be its assigned mass plus all unassigned mass. Sum $u_i v_j/M$ over cells already assigned to another label, including $z$. Take zero if $M=0$. Indeed, for final mass $m_g>0$, its contribution is the relative entropy of its cell masses $P^g$ against $Q^g_{ij}=P^g_{i+}P^g_{+j}/m_g$. Both arrays sum to $m_g$. In $\sum(P^g\log(P^g/Q^g)+Q^g-P^g)$ every term is nonnegative. On forbidden cells the term is $Q^g_{ij}\ge u_i v_j/M$.

[ParityCells](../Rati/Condensation/ParityCells.lean) proves the entropy and joint decompositions, the bound for unassigned mass and the forbidden-cell estimate. The remaining mass $m$ is already fixed by $D$.

### The neighborhood of equality

Ordinary subdivision runs into an exact zero at the crossing. The checker handles a neighborhood in either orientation with the following three-by-three core. Each side has one unmarked atom of the distinguished bit, one marked atom of that bit and one atom of the opposite bit, in that order.

$$
\begin{pmatrix}
0&2&0\\
1&1&1\\
0&2&0
\end{pmatrix}
$$

Here $0$ is common, $1$ means left and $2$ means right. Allow an extra row and an extra column. On each side, group the spare with the opposite-bit atom if it has that bit. Otherwise group it with the marked atom if its entries against both unmarked core atoms are rare, and with the unmarked atom otherwise. If its three core entries copy that group's entries exactly, its share of the group can be at most $0.60$. Otherwise use $0.10$. A partial assignment gets the larger limit only for a confirmed copy.

After grouping, let the weights be $(1-q,q,1)$ and $(1-r,r,1)$. Require
$$q\in[0.120,0.133],\qquad r\in[0.141,0.154].$$
For a fixed grouping these containment tests are linear in the original weights, so checking the triangle vertices suffices. When the right reader has priority, transpose the table and exchange the two singleton prices.

Use prices $(\alpha,\beta,1,0)$ with $\alpha=0.12$ below $r_\star$ and $0.15$ above, and $\beta=0.12$ below $q_\star$ and $0.15$ above. Either choice works on a dividing line. Hold these prices fixed while interpolating the spare shares.

1. With no active changes to the core, the ideal rule remains. At $p=0.11$ check the four outer corners for both choices of each price. At $p=p_\star$, split at $q_\star,r_\star$. In each of the four rectangles check the three corners away from the root. The fourth has margin **exactly zero** by [`Root.costs`](../Rati/Condensation/ParityIntersection.lean). Separate concavity fills each rectangle and then the noise interval.
2. For each choice of the two spare bits, enumerate the $60{,}814$ assignments of the seven extra cells up to renaming. Set each spare share to zero or its limit. An active copy leaves the ideal rule unchanged only if its three entries agree, and when both spares are active their intersection must agree as well. For every other assignment the checker verifies a positive margin at both noise endpoints, all four outer bias corners and all price choices. With the shares fixed the weights are affine in the biases, so this covers the entire box.
3. For each fixed $p,q,r$ interpolate the two spare shares, one at a time. The same price pair from step 1 works at every share corner. Thus the weighted margin is nonnegative throughout the neighborhood.

## Reproduction

For the unrestricted threshold theorem run `lake build Rati.Condensation.ParitySolution`. To reproduce the independent enumeration with a C++20 compiler supporting signed 128-bit integers, run

```sh
lake build Rati.Condensation.ParityPriorityBound Rati.Condensation.ParityInterpolation \
  Rati.Condensation.ParityCells Rati.Condensation.ParityMaskMinimum examples/Condensation.lean
python3 -B examples/parity_threshold.py
g++ -std=c++20 -O3 -fopenmp examples/parity_threshold.cpp -o /tmp/parity_threshold
OMP_NUM_THREADS=8 /tmp/parity_threshold
```

Omit `-fopenmp` for a serial run. The [two moving-value modes](PARITY_PINNING.md#reproduction) `--pinning` and `--middle` cover the optimum from the threshold through $1/5$ and from $1/5$ through $3/10$, respectively. The Python table check uses only the standard library. Neither external check is run by Lake.

The C++ checker uses integer intervals in units of $2^{-50}$, including intervals for all three crossing coordinates. After reducing a logarithm to $1\le x\le2$, put $v=(x-1)/(x+1)$. Use the first sixteen terms of $2\sum_{k\ge0} v^{2k+1}/(2k+1)$ with an upper remainder $2v^{33}/(1-v^2)<2^{-50}$. Products round down and up, and $F(0)=0$ is handled directly. Prices in the global search are scaled to integer vectors. All exclusions use lower endpoints. There is no tolerance for a negative margin.

| Row and column splits | Regions visited | Regions handled by the equality argument |
|---|---:|---:|
| $2+2$, $2+2$ | 1,254,009 | 16,296 |
| $2+2$, $3+1$ | 801,946 | 9,968 |
| $3+1$, $3+1$ on the same bit | 596,073 | 11,253 |
| $3+1$, $3+1$ on opposite bits | 114,737 | 0 |

A successful run ends with `All regions certified.` The counts describe this implementation and precision. Correctness requires every branch to close, independently of the counts.
