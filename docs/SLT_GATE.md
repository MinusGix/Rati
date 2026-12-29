# One question that identifies every entry on a list

Each person takes two actions. Ask **“Were both positive?”** Record only the answer.

On a known countable list of possible populations, that single bit per person can identify the exact population at every entry with probability tending to one. The list can be dense. On the full space of populations the very same bit can fail to reveal even the second moment. A different question recovers that moment. To learn variance, split the people into two groups and ask one question of each group.

[TwoActionGate](../RatiSLTExamples/TwoActionGate.lean) gives all these results for one experiment. Stage $n$ has $(n+1)^n$ people, signal strength $d=1/(n+1)$, and perfect transmission. Every person draws a fresh $x$ independently from a common population $\mu$ on $[-1,1]$. The two signs are conditionally independent given $x$, with mean $\tanh(dx)$. The receiver sees only the current panel.

[Keep the answers and their dates](SLT_RETAINED_BITS.md) and the same gate learns the **whole population law** in this example. It can even do so with a single new person per date if mismatch decays sufficiently slowly.

| Target and guarantee | What works |
| --- | --- |
| Exact population at each entry of a known countable list | Ask whether both actions were positive |
| Continuous target over all populations, using that same bit | Exactly the functions of $M_1$ |
| Second moment $M_2$ over all populations | Ask whether the two signs agree |
| $M_1+M_2$ over all populations | One changing randomized question. Any fixed finite collection of tables fails if everyone gets the same table at a stage |
| Variance $M_2-M_1^2$ over all populations | Exactly two distinct questions suffice, one per person |
| $M_3$ over all populations | Impossible even with the [complete records](SLT_POPULATION_LISTS.md) |

Here $M_k=\int x^k\,d\mu$. Pointwise consistency means convergence in probability at each fixed population. Uniform consistency bounds the worst error probability over the population class at each stage. The decoder for a list knows the list. Its input omits the true entry.

## What survives the bit?

Write $T_j=\int\tanh(dx)^j\,d\mu$. A question is a table of four probabilities $q_{++},q_{--},q_{+-},q_{-+}$ of saying yes. Expanding the two independent actions gives the [exact probability](../RatiSLT/TwoReports.lean)

$$
p_Q(\mu)= C + A T_1 + B T_2,\quad
C=\frac{q_{++}+q_{--}+q_{+-}+q_{-+}}4,\quad
A=\frac{q_{++}-q_{--}}2,\quad
B=\frac{q_{++}+q_{--}-q_{+-}-q_{-+}}4.
$$

The gate asking whether both actions were positive gives $(1+2T_1+T_2)/4$. For small $d$, its leading change is proportional to $dM_1$. Every higher moment can still affect the answer.

The following criteria allow any panel sizes and [independent noisy links](SLT_LINKS.md) of total strength $S$, with $d$ eventually positive and tending to zero. Perfect links give $S=N$, the number of people.

### Fixed alternatives and countable lists

When $A B\ne0$, take any two different populations. If the first differing moment has order $k$, the leading difference in yes-probabilities is a nonzero multiple of $d^k$. The [odd powers](../RatiSLT/TwoReportContrast.lean) come from $\tanh$ and the even powers from $\tanh^2$. The [testing overlap](../Rati/Learning/BinarySignal.lean) is at most $\exp(-S\,\Delta p_Q^2/4)$.

The [sharp criterion](../RatiSLT/TwoReportGates.lean) for exact identification at every entry of **every** countable list using a fixed table is

$$
 A B\ne0\quad\text{and}\quad S d^{2k}\longrightarrow\infty
       \quad\text{for every fixed } k\ge1 .
$$

* If $A=0$, the point masses at $-1$ and $1$ give identical answers.
* If $B=0$, a point mass at zero and the equal mixture on $-1,1$ give identical answers.
* Exactly four of the sixteen deterministic tables qualify. Select one of the two agreeing words, or take the complement of such a test.

The result for a continuous target $F$ is stronger. On every list one can return the **exact target** with probability tending to one at each entry if and only if $F$ is determined by the orders with $Sd^{2k}\to\infty$. This matches [adaptive surveys chosen separately for each list](../RatiSLT/TwoReportLists.lean), even allowing them mere pointwise consistency. Each fixed pair only needs one differing coefficient. There is no requirement $k\le2$ here.

### All populations at once

For a fixed table and a nonconstant continuous target, [the criterion changes](../RatiSLT/TwoReportFull.lean).

| Coefficients | Exactly what can be learned | Required strength |
| --- | --- | --- |
| $A\ne0$ | Functions of $M_1$ | $Sd^2\to\infty$ |
| $A=0$, $B\ne0$ | Functions of $M_2$ | $Sd^4\to\infty$ |
| $A=B=0$ | Only constants | None |

The lower bound applies to pointwise consistency. Uniform procedures attain the available targets. With $A\ne0$, subtract $C$ and divide by $Ad$. The resulting statistic [converges uniformly](../RatiSLT/TwoReportScale.lean) to $M_1$. The [common-question theorem](SLT_COMMON_QUESTION.md) shows why an arbitrarily large panel cannot also recover lower-order corrections to this signal over the whole space.

For the gate, `gate_dense` gives one dense list with exact identification at each entry and no uniform estimator of $M_2$. A uniform bound on the list would extend to the whole space by continuity. The raw two-action data allow $M_2$ and encounter the analogous obstruction at $M_3$.

## How a vanishing amount of private randomness helps

Suppose we want $M_1+M_2$. A fixed table has one leading order. If we choose a table from **any fixed finite collection** at each stage, one of them is used along an infinite subsequence. The [same obstruction](../RatiSLT/TwoReportChoice.lean) applies there. This covers all schedules of deterministic common questions.

Here is a [single randomized question](../RatiSLT/TwoReportCoin.lean) for every person. Toss a private coin, independently across people.

* With probability $d/(1+d)$ report whether the **first** action was positive.
* Otherwise report whether the actions **agree**.

Send only the resulting bit. Its yes-probability is

$$
\frac12+\frac{d^2}{2(1+d)}
  \left(\frac{T_1}{d}+\frac{T_2}{d^2}\right).
$$

Both terms inside the parentheses now survive at the same scale. Together they differ from the target by at most $3d^2$. The rule works uniformly precisely when $Sd^4\to\infty$, matching the best adaptive use of the links. The Shannon entropy of the private coin per person tends to zero.

### Precision of a uniform draw

How accurate must the probabilities be? Suppose each person can use one private draw among $M$ equally likely outcomes. Equivalently all four entries of the table are multiples of $1/M$. Both $M$ and the table can change at each stage. The [exact conditions](../RatiSLT/TwoReportBudget.lean) for $M_1+M_2$ are

$$
    S d^4\longrightarrow\infty,\qquad
    \min(1,Md)\longrightarrow1.
$$

The three populations concentrated at $1,-1,0$ force [the ratio](../RatiSLT/TwoReportPrecision.lean) $B\tanh(d)/A\to1$. Eventually $A\ne0$. A grid gives $|A|\ge 1/(2M)$ and every table has $|B|\le 1/2$. This forces the second condition.

The [rounded rule](../RatiSLT/TwoReportRounding.lean) uses $r=\max(1,\lfloor Md\rfloor)$ outcomes for the first action and $s=\min(M-r,\lfloor r/d\rfloor)$ for agreement, answering no on the rest. This formula applies once $0<d\le1$. It guarantees $\min(1,Md)-d\le sd/r\le1$.

For $d=1/(n+1)$ a draw from $n+1$ equally likely outcomes works. Dropping to half that many infinitely often fails. The support size of a uniform random source and the entropy of a biased coin measure different resources. These results concern the mathematical distributions. They do not bound running time or the expected number of fair bits consumed by a sampling algorithm.

More generally, for $M_1+bM_2$ with $b\ne0$ the threshold for the product of grid size and mismatch is $|b|$. This includes [the choice of a prediction at unequal prices](SLT_PRICE_QUESTIONS.md#how-much-randomness-does-the-one-question-need), even if nobody has to report a moment.

## Checks

Run `lake build RatiSLTExamples.TwoActionGate`. The example includes `only_gates`, `gate_full`, `gate_dense`, `three_decisions`, `grid_boundary` and `grid_shortfall`. The combined axiom check is `bash tools/check_slt.sh`.
