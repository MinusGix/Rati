# Equal headcounts and budgets can hide an arbitrary gap in regret

Consider the same [one-sign prediction experiment](SLT_EQUAL_BUDGET.md)
under two designs. Both use the same number of people in every
panel, retain all records, and predict at equal costs. Each
new person supplies one sign with conditional mean $\tanh(d_i x)$
at signal $x$. Regret $R_n$ is the worst, over priors on the
signal population, of expected regret under the Bayes decision.

[The matched design theorem](../RatiSLTExamples/MatchedPanels.lean)
proves the following. Prescribe any sequence of factors $L_j$.
There are two designs with

* positive, strictly decreasing mismatches tending to zero,
  within a factor of two of each other at every panel,
* the same number of people in every panel,
* identical quadratic budgets $B_n=\sum_{i<n}N_i d_i^2$ at
  every **even** horizon.

Both budgets diverge and both regrets vanish. At the end of
every block $n=2(j+1)$, writing $\tau_n=1/\sqrt{1+B_n}$,

$$
\frac{\tau_n}{16}\le R_n^{\rm fast}\le112\tau_n,
\qquad
R_n^{\rm slow}> |L_j| R_n^{\rm fast}.
$$

The budget can differ inside a block. Equal counts and identical
cumulative budgets at **every** horizon would determine each
positive mismatch by subtraction. The [other construction](SLT_EQUAL_BUDGET.md)
matches budgets at all horizons by varying the counts instead.

## What changes inside a block?

Choose a central mismatch $0<d\le1/4$ and put
$m=\lceil2/d^{10}\rceil$, $s=d/(20m)$. The two successive
panels are as follows.

| Panel | New people in each design | Separated mismatches | Nearby mismatches |
| --- | ---: | ---: | ---: |
| First | $m$ | $2d$ | $d+s$ |
| Second | $4m$ | $d/2$ | $\sqrt{(5d^2-(d+s)^2)/4}$ |

The [two entries on each side](../RatiSLT/PairedPanels.lean)
contribute $5md^2$. The whole construction can have very large
panels. This is an existence result about rates indexed by
blocks.

## The benefit of measuring two scales

Population averaging changes a sign's expected value at mismatch
$z$ to $A(z)=\int\tanh(zx)\,d\mu(x)$. Its first terms are
$zM_1-z^3 M_3/3$, with error at most $2z^5$ for $z\ge0$.
The nuisance third moment cancels in the [combination](../RatiSLT/LinkedExpansion.lean)

$$
|64A(d/2)-A(2d)-30dM_1|\le 68d^5.
$$

For two populations with [total discrimination at most one](SLT_PANEL_RATES.md),
the response differences at both scales are at most $d^5$, by
the count choice. This [bounds mean uncertainty](../RatiSLT/TwoScaleBounds.lean)
by $7d^4$.

For the nearby design take the two populations that give exactly
the same response at $d$. Moving the mismatch by at most $s$
changes each response by at most $s$. The [total discrimination
added by both new panels](../RatiSLT/NearbyResponses.lean) is at
most one. If $P$ people arrived earlier, mixing the two populations
toward each other proves the lower bound
$d^2/(32\sqrt{1+2P})$ on mean uncertainty, even with the complete
history.

The [recursive choice of the next mismatch](../RatiSLT/PairedPlan.lean)
makes the difference in powers of $d$ dominate both $L_j$ and
the past sample size. It also keeps [both sequences strictly
decreasing](../RatiSLT/PairedScales.lean) and ensures the
[faster rate](../RatiSLT/PairedPrecision.lean) uses the budget
of the whole history. The pair that is hard to distinguish
can vary from one block to the next.
