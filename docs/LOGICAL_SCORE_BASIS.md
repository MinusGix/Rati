# How many learning objectives does safety need?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Trader classes](LOGICAL_TRADER_CLASSES.md) · [Other losses](LOGICAL_SUPERVISION.md) · [Worked examples](../examples/LogicalScore.lean)

Suppose a prover quotes a price for a fresh conjecture every day. It tracks one cumulative error for algebra, another for analysis, a third for statements using a particular lemma, and so on. A statement can contribute to several scores. When can the prover keep one score and still detect **exactly** the same failures on every price history?

There is a sharp dichotomy for a simple model. **Either one linear trader suffices, or no finite family of traders can do the job.** This holds even if the replacement can see the future, use unbounded positions and risk unlimited losses. Each order of a replacement must be determined by finitely many quotes at each input. This includes every trader written in the repository's continuous arithmetic language.

A different theorem applies to adding just **one** new score. If a countable collection already implies it, a finite subcollection does too. The finite list can depend on the new score. That dependence separates the two results.

## A loss with a direct trading interpretation

Use the [fresh claims model](../Rati/LogicalInduction/OpenFrontier.lean). Claim $t$ pays either zero or one today and is known to pay one tomorrow. On day $t$ all earlier claims are true in every live world. The new claim remains unresolved. Its quote is $p_t=P_t(t)$.

Fix date weights $0\le f_t\le1$ in advance. Buy $f_t(1-p_t)$ shares of the new claim. This takes one price lookup, subtraction and multiplication. Once settled, the profit from that date equals $f_t(1-p_t)^2$. The true branch today gives exactly the cumulative weighted Brier loss. On the false branch today's trade contributes

$$
-f_t p_t(1-p_t)=f_t\left((p_t-\tfrac12)^2-\tfrac14\right)\ \ge\ -\tfrac14.
$$

There is only one outstanding claim in this portfolio. Earlier gains are nonnegative. At the first price of ½ with weight one the bound is attained. For unit prices each order lies between zero and one share. Even on arbitrary rational prices the false-branch mark is at most twice the running squared loss plus ¼.

[`Score.safe`](../Rati/LogicalInduction/CompactScoreMarket.lean) proves that the trader fails to exploit **exactly** when the weighted squared loss has bounded partial sums. This says precisely which traders a training objective controls. It gives no protection against every trader. The [shrinking interval example](LOGICAL_SUPERVISION.md#why-squared-error-and-correct-decisions-fail) shows why the distinction matters.

## The finite basis test

Write $L(f,x)$ for boundedness of $\sum_{t<n} f_t x_t$ over **all** $n$. Here $0\le x_t\le1$ can be any loss stream. No limit in the coefficient field is required. All the implication results hold over an Archimedean ordered field. Market realizations use rational prices.

Given a countable family $w_0,w_1,\dots$, put $F_k(t)=\sum_{i<k}w_i(t)$. A target weight $g$ follows from the family exactly when

$$
\exists k,\ C\ge0,\qquad
\sup_n\sum_{t<n}\max(0,g_t-CF_k(t))<\infty .
$$

Thus a finite pool may underweight a few dates. It may even underweight infinitely many dates if the total shortfall is bounded. The condition uses the **positive part**. Excess weight elsewhere cannot cancel a missed date.

* [`implication_iff` and `binary_iff`](../Rati/LogicalInduction/CompactScoreEntailment.lean) prove this for all unit losses and show that testing just zero and one is enough.
* [`consequence`](../Rati/LogicalInduction/CompactScoreCompression.lean) proves the same statement for implication between actual traders on all unit markets.
* To replace the **whole family**, fix a single $k$ before choosing $g=w_j$. Each $j$ may have a separate multiplier and shortfall bound. This is [`Basis`](../Rati/LogicalInduction/CompactScore.lean). The successful single trader uses $F_k/(k+1)$. The extra one keeps the formula valid when the empty pool suffices.
* [`compress_iff`](../Rati/LogicalInduction/CompactScoreCompression.lean) proves the converse even for arbitrary finite replacements with finite reads. The equality being preserved is the set of safe histories. The replacement need not preserve the individual profit paths.

For example, a score that tracks every date with weight one controls every bounded weight. Conversely, split the dates into infinitely many disjoint groups with infinitely many dates each. One score per group requires infinitely many traders. Any one chosen group is already monitored by a single member. Pooling all groups with positive summable coefficients can reject histories on which each individual total is finite but those totals grow too quickly.

## Why arbitrary finite replacements fail

Suppose no finite pool covers a single target. For every desired start date and $\delta>0$ there is a [finite set of later dates](../Rati/LogicalInduction/CompactScoreBlock.lean) carrying at least one unit of target weight and at most $\delta$ of pool weight. Take the dates where $g_t>(2/\delta)F_k(t)$ until the target mass first reaches one. No one date contributes more than one, so the mass stays below two. Failure of the cover guarantees enough such dates however late the start.

Now suppose each pool of size $i$ misses *some* target $g_i$. Give row $i$ of an arbitrary bit matrix that target. For its cell with linear index $n$, reserve a set of dates strictly after $n$ whose first $i$ scores together cost at most $2^{-n}$, while $g_i$ costs at least one. Make the loss one on the union of the sets selected by one bits. The sets can overlap. [`affordable` and `eventually_small`](../Rati/LogicalInduction/CompactScoreSelection.lean) justify both directions.

* If every row has finitely many ones, a fixed score $j$ pays for only finitely many selected cells in rows $0$ through $j$. Its remaining charges sum to at most the geometric budget.
* If row $i$ has infinitely many ones, $g_i$ sees sets of mass at least one arbitrarily far into its tail. This contradicts bounded partial sums of nonnegative terms.
* If all the targets are the same $g$, select one cell in each row. This defeats $g$ while passing every original score, proving the single-target implication theorem.

For a family without a finite basis, take each $g_i$ from the family itself. [`reduction`](../Rati/LogicalInduction/CompactScoreEntailment.lean) now recovers the [row condition](LOGICAL_TRADER_CLASSES.md#the-countable-step) using only past input bits. Any finite collection of locally determined profit tests has a complement of Borel class $\Pi^0_3$. The complement of the row condition escapes that class. [`finite_basis`](../Rati/LogicalInduction/CompactScoreBasis.lean) even permits the replacement to change its worlds and marks.

## Improving forecasts

On date $t$ constrain the discount $1-p_t$ to $[\ell_t,h_t]\subseteq[0,1]$. First check $L(w_i,\ell^2)$ for each $i$. If it fails anywhere, that single trader defeats every allowed market. Otherwise [`Band.compress_iff`](../Rati/LogicalInduction/CompactScoreBand.lean) says to test the basis condition on $w_i(t)h_t^2$. The lower endpoint incurs a bounded cost, and choosing the upper endpoint records a one bit. For the forward guarantee normalize the actual squared loss by $h_t^2$, using zero where $h_t=0$.

With [disjoint scores](../Rati/LogicalInduction/CompactScorePartition.lean), the basis test simplifies. Only finitely many rows may have unbounded total weight after scaling. On a date devoted to a new row, the earlier pool contributes zero.

### Three regimes with prices converging to one

Interleave the subjects using $t=\operatorname{pair}(i,j)$, with $i$ the subject and $j$ its occurrence number, both starting at zero. Weight one on a subject's own dates and zero elsewhere. For an integer $b\ge2$ set

$$
h_t=2^{-(i+1+\lfloor\log_b(j+1)\rfloor)},\qquad \ell_t=h_t^2.
$$

Every fresh quote lies strictly between zero and one. The quotes tend to one uniformly over the allowed paths. A row's largest possible squared errors are proportional to $4^{-\lfloor\log_b(j+1)\rfloor}$. The smallest are proportional to $16^{-\lfloor\log_b(j+1)\rfloor}$. Counting dates in a [logarithmic block](../Rati/LogicalInduction/BranchLog.lean) gives the two thresholds.

| Base | Which paths are safe against the subject traders? | Finite replacement |
| --- | --- | --- |
| 2 or 3 | All allowed paths | One zero trader suffices |
| 4 through 15 | Some paths pass, others fail | Impossible even with arbitrary finite reads |
| 16 or more | No allowed path | One subject already detects failure |

[`Logarithmic`](../Rati/LogicalInduction/CompactScoreLog.lean) proves the whole classification. [`LogicalScore`](../examples/LogicalScore.lean) evaluates the actual order formula and checks the boundary examples. The protected class here consists only of these subject traders. Whether the same price history defeats a larger class is a separate question.

## Keeping every objective active

A finite pool can ignore an objective. Suppose instead that score $i$ enters on date $i$ and thereafter always receives a fixed coefficient $a_i>0$. Require all finite sums of coefficients to be at most one. The actual weight on day $t$ is the finite sum $g_t=\sum_{i\le t}a_iw_i(t)$.

[`Positive.covers`](../Rati/LogicalInduction/CompactScoreMixture.lean) shows that bounded blended loss implies every individual loss is bounded. For score $i$ the missing prefix costs at most $i$. The issue is whether blending introduces additional failures.

| When are the coefficients chosen? | Exact result |
| --- | --- |
| After a particular history is given | If every score passes, some choice keeps the entire blended loss at most one. |
| Before the history is known | A single choice works for all histories exactly when a finite basis exists. Otherwise every choice rejects some passing binary history. |
| By a program fixed in advance | The finite pool must also admit computable comparison bounds. |

[`after`, `before` and `gap`](../Rati/LogicalInduction/CompactScoreTiming.lean) prove the first two statements. The first uses knowledge of the whole history. It gives no online way to set the weights.

### What a program needs to know

Choose a finite pool $F_k$. Supply one natural number $M_i$ per score so that for **all** unit loss sequences $x$ and **every** horizon $n$,

$$
\sum_{t<n} w_i(t)x_t
\ \le\ M_i\left(1+\sum_{t<n} F_k(t)x_t\right).
$$

This inequality has the same content as the positive-part test up to changing the constant. For the reverse direction, take the loss to be one precisely on dates where $w_i(t)>M_i F_k(t)$. Now use

$$
a_i=\frac{2^{-i-1}}{M_i+1}.
$$

[`allocate`](../Rati/LogicalInduction/CompactScoreMixture.lean) bounds every blended prefix by one plus the pool's cumulative loss. Conversely, [`Exact.certificate`](../Rati/LogicalInduction/CompactScoreCertificate.lean) recovers bounds of the form $i+K\operatorname{den}(a_i)$ from any successful positive mixture, with one fixed $K$. The denominator controls the reciprocal of a positive rational coefficient.

[`computable_iff` and `primitive_iff`](../Rati/LogicalInduction/CompactScoreComputable.lean) prove the equivalence for both program classes. Given a score table of the same class, the library also computes the combined position from the date and the current price. These are existence and translation results. They do not decide from an arbitrary table which finite pool to use, and give no polynomial runtime guarantee.

### An obstruction even when each score stops

The [delayed scores](../Rati/LogicalInduction/CompactScoreDelay.lean) form a uniformly primitive recursive family. Every date belongs to one row. Each row has an initial charge of one. On its own clock the row runs a program on the row number. A first answer $K$ causes exactly $K$ further unit charges. Each row therefore has finite support, including if its program never returns.

Every unit market passes all rows. Yet on the market with all prices zero **every computable positive mixture exploits**. For a proposed coefficient program and any integer $M$, some row runs the program asking for $M\operatorname{den}(a_i)$ charges. Its contribution alone is at least $M$. The row's initial charge lets us recover $a_i$ from the combined weight at an explicitly known date. Even the combined weights of an exact positive mixture cannot be computable.

[`Delay.exact_gap`](../Rati/LogicalInduction/CompactScoreNoncomputable.lean) also proves that a successful choice exists. A zero trader easily preserves this family's safety condition. Requiring a fixed positive contribution from each score changes what can be implemented.
