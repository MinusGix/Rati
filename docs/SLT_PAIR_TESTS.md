# Testing two specified populations

A learner must decide between two known, distinct populations
$\mu,\nu$ of signals on $[-1,1]$. At each stage $N$ people draw
independent signals from the population. Each produces $m$ conditionally
independent signs with mean $\tanh(dx)$ at signal $x$. The known
mismatch $d$ vanishes through positive values. Each decision uses
only the current [fresh panel](SLT_BATCH_MOMENTS.md).

Let $B=md^2$ and let $k\ge1$ be the first order for which
$M_k(\mu)\ne M_k(\nu)$, where $M_k(\rho)=\int x^k\,d\rho$.
Such a $k$ always exists because polynomials determine laws on a
compact interval. Suppose eventually $m\ge2$. Neither $N$ nor $m$
needs to increase monotonically.

[PairTesting](../RatiSLT/PairTesting.lean) proves the exact condition
for both error probabilities to tend to zero.

$$
    N B^k\to\infty \quad\text{and}\quad
    (N\to\infty \ \text{or}\ \mu\perp\nu).
$$

Here $\mu\perp\nu$ means that disjoint measurable sets can carry
the two populations with probability one. Their topological supports
may overlap. The Lean statement `separated_iff` uses the minimum sum
of the two testing errors, $1-\operatorname{TV}$ of the panel laws.
[CountableExperiments](../Rati/Learning/CountableExperiments.lean)
relates that criterion to consistent decisions.

## What matters for a given pair

* A single person's record can suffice when their signal reveals
  which population generated it. For example, compare a point mass
  at zero with the equal mixture on $-1,+1$. The first difference
  occurs at $k=2$. With $N=1$ the criterion reduces to $B\to\infty$.
* Give each population some common mass at zero. Even perfect
  observation of one signal leaves the two possibilities unresolved
  when that signal is zero. Now $N\to\infty$ is essential.
* For $N\to\infty$, regardless of common mass, only $NB^k\to\infty$
  remains. With two actions per person, the contrast can come from
  a high-order Taylor coefficient. This explains how a fixed pair
  can be easier than [estimating a moment over all populations](SLT_POPULATION_LISTS.md).

## One action or occasionally no actions

[AllLengths](../RatiSLT/AllLengths.lean) removes the assumption
$m\ge2$. Keep both conditions above. If $m=1$ infinitely often,
also require a differing **odd** moment. For the first such order
$j$ the following additional condition is exact.

$$
            N d^{2j}\to\infty\quad\text{along stages with }m=1.
$$

When the first difference already has odd order, the extra budget
is automatic. If all odd moments agree, one-action stages give
identical laws. For example, a point mass at zero and a symmetric
pair of unit signals both produce fair signs at every mismatch.
Infinitely many empty stages preclude separation because the
original condition $NB^k\to\infty$ already fails there.

To isolate the odd orders, [reflect the signal](../RatiSLT/SignalReflection.lean)
by $x\mapsto-x$. Compare the equal mixture of $\mu$ and the
reflection of $\nu$ with the equal mixture of $\nu$ and the
reflection of $\mu$. These new populations have identical even
moments and the same odd-moment differences as the original pair.
They also preserve the difference in the means of the sign.
[OddContrast](../RatiSLT/OddContrast.lean) and
[SingleStage](../RatiSLT/SingleStage.lean) give matching bounds at
the first differing odd order. [OneAction](../RatiSLTExamples/OneAction.lean)
shows why the third moment can be easier to test than the second.

## Testing error from one informative record

For one person let $p_\mu,p_\nu$ denote the laws of the record.
[OnePersonLimit](../RatiSLT/OnePersonLimit.lean) proves that if
$B\to\infty$, then

$$
  1-\operatorname{TV}(p_\mu,p_\nu)
       \longrightarrow (\mu\wedge\nu)([-1,1]).
$$

The right side is the total mass of the largest measure dominated
by both laws. This is the testing error of seeing the signal itself.
The estimate obtained by clipping the average sign divided by $d$
to $[-1,1]$ has mean squared error at most $1/B+d^4$, uniformly
over signals.

The proof uses a more general [recovery principle](../RatiSLT/PopulationRecovery.lean).
Suppose a sequence of finite experiments admits pointwise consistent
estimation of a latent parameter on a compact metric space. For any
two mixing laws, the overlap of their output laws then converges to
their common mass. [One inequality](../RatiSLT/PopulationOverlap.lean)
holds for every experiment, since the experiment acts on both copies
of the common part identically. For the converse, choose a
[continuous test](../Rati/Math/ContinuousOverlap.lean) approaching
the best testing error for the two mixing laws. Evaluate that test
at the parameter estimate and use bounded convergence. The result
does not require uniform consistency of the parameter estimator.

## Why the exponent is sharp

Write $A=\sum_w \sqrt{p_\mu(w)p_\nu(w)}$ for the one-record
Bhattacharyya affinity. For sufficiently small $d$ and all $m\ge2$
there are positive constants depending only on the pair with

$$
      c\,\min(1,B)^k\ \le\ 2-2A
      \ \le\ -2\log A\ \le\ C B^k .
$$

The [lower bound](../RatiSLT/PairSeparation.lean) uses a statistic
whose expectation separates the populations. The upper bound is more
delicate because individual record probabilities can be extremely
small. A comparison with the fair law alone need not give a uniform
lower bound on those probabilities.

1. [RecordFloor](../RatiSLT/RecordFloor.lean) centers the likelihood
   ratio at an arbitrary signal $u$. A tangent to the exponential
   gives a lower bound with a term proportional to $M_1(\mu)-u$.
   Choosing $u=M_1(\mu)$ gives $p_\mu\ge e^{-2B}r_u$, where $r_u$
   is the record law at signal $u$. Choosing the midpoint of the two
   means instead gives $A\ge e^{-2B}$ directly.
2. [TiltedKernel](../RatiSLT/TiltedKernel.lean) expands the quadratic
   distance relative to $r_u$. Its binomial terms use moments of
   $(\tanh(dx)-\tanh(du))\cosh(du)$. [CenteredMoments](../RatiSLT/CenteredMoments.lean)
   controls the shift because every term of lower degree gains
   corresponding powers of $d$.
3. [PairAffinity](../RatiSLT/PairAffinity.lean) sums this comparison
   for $B\le1/32$, then uses the midpoint bound for larger $B$.
   The constant $1/32$ is a proof convenience. Affinities multiply
   across independent people. [PairBudget](../RatiSLT/PairBudget.lean)
   uses the resulting lower bound on panel overlap to force
   $NB^k\to\infty$.

Along any subsequence on which the number of people stays bounded,
a divergent budget forces the individual information to diverge.
When the populations are mutually singular, one such record suffices.
Along subsequences with growing panels, the lower bound on $2-2A$
gives separation directly.

Run `lake build RatiSLT.PairTesting` or `bash tools/check_slt.sh`.
