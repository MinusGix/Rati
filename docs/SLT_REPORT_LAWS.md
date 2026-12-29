# What can a history of posterior reports look like?

Use the [equal-mass reward example](SLT_REWARD_EDGE.md) with true signal
$1/2$ and probes $d_i=(i+1)^{-\alpha}$. Suppose the current posterior
cost approaches $3/4$ along a sequence of prefixes. What could the
distribution of **all earlier posterior costs** approach?

* **At $\alpha=1/2$** the distribution must concentrate at $3/4$.
* **For $0\le\alpha<1/2$** it can approach *any* probability law on
  $[1/2,1]$ along suitable prefixes, even a half-and-half mixture of the
  two endpoints or a point mass at $1$.

The current cost can be replaced by any value in $[1/2,1]$. These are
almost-sure statements about subsequences of a single history.
[`half_laws`](../RatiSLTExamples/PowerLaws.lean) proves the example.

## Joint classification

For a report $X_n$ after $n$ observations, define the ordinary empirical
law $L_n=n^{-1}\sum_{i<n}\delta_{X_i}$. A limit of $L_n$ here means
weak convergence, or convergence of averages for each bounded continuous
test. Write $K$ for the set of limiting report values. The following
table gives **all** subsequential limits $(a,\nu)$ of $(X_n,L_n)$.

| Exponent | Current report $a$ | Law $\nu$ of past reports |
| --- | --- | --- |
| $0\le\alpha<1/2$ | Any $a\in K$ | Any probability measure with $\nu(K)=1$ |
| $\alpha=1/2$ | Any $a\in K$ | Exactly $\delta_a$ |

[`power_report_laws`](../RatiSLTExamples/PowerLaws.lean) works for a
continuous response to the reference rank, with a reporting error that
tends to zero. For a fixed true signal $|u|<1$ the following examples
hold on the same probability-one event.

* **Posterior rank at the truth** has $K=[0,1]$ for any
  [admissible local prior](SLT_POSTERIOR_RANKS.md), including at $u=0$.
* **Latent reward cost** has $K=[f(1),f(0)]$ for the
  [cost response](SLT_REWARD_EDGE.md) $f$. Here $0<|u|<1$, the amplitude
  is independent and uniform, and the finite reward prior gives positive
  mass to $|u|<|x|\le1$. A boundary atom is optional. Without one
  the interval is a singleton.
* **Rank and cost together** have
  $K=\{(p,f(p)):0\le p\le1\}$ for positive $u$.
  For negative $u$ the second coordinate is $f(1-p)$.
  A candidate joint law must put all its mass on this curve. Its two
  marginals cannot in general be specified independently.

The [price curve result](SLT_POWER_CURVES.md) also specifies frequencies
at strict or weak thresholds where the limiting law has an atom. Weak
convergence alone leaves those frequencies open.

## Reusing the proof

1. [`NormalRank.all_laws`](../Rati/Learning/RankLaws.lean) chooses
   a current rank and an arbitrary law on $[0,1]$. It fits both at
   once using [final scores](../Rati/Learning/FinalScore.lean)
   and the threshold fractions of that law. [Convergence at a dense
   set of thresholds](../Rati/Learning/CountLaws.lean) gives weak
   convergence, including for laws with atoms at zero and one.
2. [`StableSignal.common_laws`](../RatiSLT/SignalLaws.lean) chooses
   one subsequence **before** all allowed direct priors, latent reward
   priors and measurable payoffs bounded by one. Each observer sees
   the image of the same rank law through its own response. The
   [continuous mapping and approximation lemmas](../Rati/Learning/CountLaws.lean)
   also apply to vector reports.
3. [`NormalRank.lift_law`](../Rati/Learning/ReportLaws.lean) shows
   that every law on the response image is possible. The smallest
   rank producing a given report is a Borel measurable choice, even
   if several ranks produce it. This supplies a rank law with the
   required image. Compactness gives the converse.
4. At bounded information gain over each fixed multiple of the
   sample size, [ordinary counts track the current report](SLT_SIGNAL_COUNTS.md).
   This gives the point mass in the critical row.

Run `lake build RatiSLTExamples.PowerLaws` to check the proof.
