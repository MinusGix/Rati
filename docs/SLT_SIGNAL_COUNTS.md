# What ordinary counts say about learning

A demonstrator uses discount mismatch $d_i=1/\sqrt{i+1}$. The
posterior for an interior signal becomes locally Gaussian and the
signal estimate is consistent. Count the times a central 95 percent
posterior interval covers the true signal along one infinite history.

* Weight by increments of $\log(8+I_n)$, with $I_n$ the cumulative
  Fisher information. The coverage fraction tends to 95 percent.
* Give each observation equal weight. Almost surely the coverage
  fraction has **every subsequential limit in $[0,1]$**.

These statements hold on the same histories, simultaneously for all
prior densities bounded on $[-1,1]$, measurable, continuous and positive
at the truth. Coverage means the posterior rank of the true signal lies
in $[1/40,39/40]$. This is a result about repeated decisions along one
path. It does not assert a failure of fixed-sample coverage across
independently repeated experiments.

See [`critical_coverage_counts` and `critical_edge_counts`](../RatiSLTExamples/EdgeCounts.lean)
and the [posterior rank law](SLT_POSTERIOR_RANKS.md).
The [four weighting rules](SLT_FISHER_RUNS.md) extend the frequency
comparison to all power schedules with divergent information.

## Almost all earlier reports resemble the latest one

Write $T_n=2+\sum_{i<n}d_i^2$. For a bounded adaptive design, on almost
every growing path, the [Fisher score and posterior ranks](../RatiSLT/SlowFisher.lean)
have vanishing oscillation on late intervals of any fixed $T$-length.
For example, for the centered score $S_i$ and $Z_i=S_i/\sqrt{I_i}$,

$$
\sup_{n\ge i,\ T_n\le T_i+C} |Z_n-Z_i|\longrightarrow 0.
$$

Indeed, [restricting a predictable contrast](../RatiSLT/ProbeIntervals.lean)
to clock intervals gives $|S_n-S_i|\le\log T_i$ eventually, with the
centering taken at the true signal. Also $I_n-I_i\le T_n-T_i$, while
$I_i$ eventually dominates a positive multiple of $T_i$.

Suppose in addition that for every integer $K>1$, the gain
$T_{Ki}-T_i$ is eventually bounded by a constant depending on $K$.
This holds on the critical schedule. The [deterministic tracking
theorem](../Rati/Learning/CountTracking.lean) then applies to any
report $X_i$ with the same vanishing oscillation. For every $\epsilon>0$,

$$
\frac1n\#\{i<n:\operatorname{dist}(X_i,X_n)\ge\epsilon\}
\longrightarrow 0.
$$

The last $1-1/K$ fraction of the observations fits in a bounded
clock interval. The earlier fraction can be made arbitrarily small.
For bounded real reports the ordinary mean minus the latest report
tends to zero. Whenever $X_{n_j}\to x$, the empirical laws of the
first $n_j$ reports converge weakly to the point mass at $x$.

For the posterior rank, the [full list of limiting empirical
laws](../RatiSLT/SignalCounts.lean) consists of the point masses at
all $p\in[0,1]$. For a continuous response $F$ to that rank it is
the point masses at $F(p)$. The [same proof](../Rati/Learning/RankTracking.lean)
works for vector reports, so different observers can be studied jointly.

## The shape of a deployment curve

Take a [reward prior with positive mass at and strictly beyond
the feasible edge](SLT_REWARD_EDGE.md), with $0<|u|<1$. The posterior
square cost is asymptotic to a strictly decreasing function $F$ of
the radial posterior mass. At price $F(t)$ deploy when the cost is
strictly smaller. The Fisher-weighted deployment curve tends uniformly
to $1-t$.

For ordinary counts, [`Response.count_curves`](../Rati/Learning/RankThresholds.lean)
gives all possible pointwise limits on $0<t<1$. Pick $r,v\in[0,1]$.
The limiting curve is

$$
D(t)=\begin{cases}
1 & t<r,\\
v & t=r,\\
0 & t>r.
\end{cases}
$$

Every such curve occurs along one subsequence common to all prices.
If the ordinary frequency at price $F(t)$ tends to a value strictly
between zero and one along some subsequence, the radial mass must tend
to $t$ there. This determines the limits of every other observer's
continuous response to that mass. At a discontinuous decision threshold
weak convergence of the empirical laws alone would leave the height
of the jump undecided. Recurrence on both sides and vanishing changes
in the running frequency give all possible heights.

## Two observers with identical decisions

Fix $0<u<1$. One observer has equal prior weights at $1$ and $u$.
The other puts prior odds $a>1$ on $-u$ relative to $1$. Both use an
independent uniform latent amplitude. Denote by $p$ the direct uniform
posterior probability of a signal in $[-u,u]$. On **every finite
record**, the first observer's square cost is

$$
F(p)=\frac{1+up}{1+p/u}.
$$

Its being below $F(1/a)$ is equivalent to $p>1/a$, exactly the condition
for the second observer to assign negative posterior mean reward.
At $u=1/2$ and $a=4$ the price is $3/4$. The common decision has
Fisher-weighted frequency $3/4$ but every ordinary frequency from
zero to one. Even the ordinary mean of the square costs has the whole
interval $[1/2,1]$ as its cluster set. Varying the odds $a>1$ on
the same history gives exactly the curves $D(1/a)$ above.

Run `lake build RatiSLTExamples.EdgeCounts` to check these examples.
