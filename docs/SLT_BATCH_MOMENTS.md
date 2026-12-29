# Which moments survive vanishing mismatch?

Suppose $N$ people independently draw signals $x\in[-1,1]$ from
a population $\mu$. Each supplies $m$ actions from that same signal.
All actions in this batch have the same small, known mismatch $d>0$.
Conditional on a person's signal the actions are independent signs with

$$
     \Pr(a\mid x)=\frac{\exp(a d x)}{2\cosh(d x)}.
$$

In the [discount example](SLT_VANISHING.md) the signal is the reward
coefficient for known mismatch. With an additional unknown amplitude
the signal is their product. Each stage uses a fresh panel. An
estimator only sees that stage's records. This differs from
[retaining the early actions](SLT_PANELS.md) of each person.
[Keeping past independent panels](SLT_RETAINED_PANELS.md) is a third
design. There, two actions per person can identify the full law.

With too few actions per person, some errors persist even in
arbitrarily large panels. [The sharp minimax formula](SLT_PANEL_MINIMAX.md#polynomial-scores-and-the-first-missing-moments)
gives squared loss $4^{1-k}$ for the first missing moment $M_k$
when the lower moments can be learned.

## Sharp threshold for a population moment

Write $B=m d^2$ for the Fisher information of one person's record at
signal zero, and $M_k=\int x^k\,d\mu(x)$. With $1\le k\le m$ and
$N>0$, [BatchRate](../RatiSLT/BatchRate.lean) constructs a table
of scores to average across people. Its mean squared error satisfies

$$
 \mathbb E_\mu(\widehat M_k-M_k)^2
   \le \frac{(1+2k)^k}{N\min(1,B)^k}+k^2d^4.
$$

This holds simultaneously for all population laws. In a sequence of
designs with $d\to0$ and eventually at least $k$ actions per person,
[BatchEstimation](../RatiSLT/BatchEstimation.lean) proves uniform
consistency in probability when $N\min(1,B)^k\to\infty$. The exact
constant in the bound is conservative. Even when $B$ is very large,
the estimator still has only $N$ people from which to estimate $\mu$.

[AvailableMoments](../RatiSLT/AvailableMoments.lean) removes all
assumptions on record lengths and panel sizes. For $d\to0$ through
positive values and any fixed positive order $k$, these three
statements are equivalent.

1. Some estimator is consistent in probability at every population.
2. Some estimator is uniformly consistent in probability.
3. Eventually $m\ge k$ **and** $N\min(1,B)^k\to\infty$.

Both requirements matter. Even if every effective panel size grows
without bound, observing at most two actions per person at infinitely
many stages rules out consistent estimation of the third moment.
Yet [the very same design](SLT_POPULATION_LISTS.md) can distinguish
every fixed pair and admit exact pointwise recovery on any given
countable list of populations.

For example, take $m=n$, $d=1/n$ and $N=n^2$. Then $B=1/n$.
The effective panel size grows linearly for mean reward, stays at
one for the second moment and tends to zero at higher orders.
The mean is consistently estimable. The second moment is not.

If people can send just [one noisy bit each](SLT_BATCH_BITS.md), replace $N$ by the sum of the link strengths. A parity of block majorities reaches the threshold for each moment. Pooling the data before sending the same bits changes the answer.

## Which decisions are possible?

Call a positive order $k$ *available* when both conditions in item
3 hold. For a continuous target $F$ on populations with the weak
topology, [the criterion](../RatiSLT/AvailableMoments.lean) is exact.

$$
  \big(\forall k\ \text{available},\ M_k(\mu)=M_k(\nu)\big)
       \Longrightarrow F(\mu)=F(\nu).
$$

This is necessary for pointwise consistency across all populations.
It suffices for one uniformly consistent estimator. The available
orders form an initial segment. If the first missing order is $k$,
the estimable continuous population averages are exactly the averages
of polynomials of degree below $k$. The target itself can depend
nonlinearly on the available moments. Variance, for example, is
determined by the first two.

For necessity, take the first order at which the two populations differ.
Such an order exists by polynomial approximation on a compact interval.
The lower bound forces this order to be available if the decisions
differ. For sufficiency, [EstimableFeatures](../Rati/Learning/EstimableFeatures.lean)
shows that at each fixed target accuracy only finitely many separating
continuous tests are needed. Their estimators can all use the same
panel. This principle applies even to changing observation alphabets.

In particular, weak recovery of the whole population requires and
suffices that $m\to\infty$ and $N\min(1,B)^k\to\infty$ for every
fixed positive $k$. The [growing-length specialization](../RatiSLT/BatchIdentification.lean)
uses the effective panel sizes alone because the length requirement
then holds automatically.

## Why a large panel cannot replace repeated actions

Matching moments below $k$ need not make the probabilities of short
records exactly equal. In principle, enough people could reveal even
a tiny difference in their probabilities. The following proof also
handles estimators with a different convergence speed at each
population.

1. Add $k$ [atoms at distinct signals](../RatiSLT/PopulationAnchors.lean)
   to each of two populations matching below $k$. Give them weights
   $\exp(s_j)$ and renormalize. The original populations are limits
   as all log weights tend to minus infinity.
2. The [response](../RatiSLT/ResponseMoments.lean)
   $u_d(x)=\tanh(dx)/d$ converges uniformly to $x$. Consequently the
   differences in moments of $u_d$ below $k$ tend to zero. To cancel
   these differences exactly, solve a [Vandermonde system](../Rati/Math/MomentCorrection.lean)
   at the $k$ anchor responses. The limiting nodes are distinct, so
   the corrections tend to zero. The order-zero equation preserves
   total mass. For each fixed $s$, all weights stay positive eventually.
3. After [changing just the second vector](../RatiSLT/MatchingAnchors.lean)
   to $t_i\to s$, the two laws on records of length below $k$ agree
   exactly. The panel laws therefore coincide whenever a short stage
   recurs, for every number of people.
4. Pointwise consistency at a fixed parameter gives no error bound
   along a moving sequence $t_i$. The [Baire lemma](../Rati/Math/MovingCoincidence.lean)
   addresses this. For each tolerance, the closed sets on which all
   later errors of a bounded continuous statistic are below that
   tolerance cover log-weight space. Their interiors have dense
   union. On each interior the moving parameters eventually stay
   inside, so the two limiting expectations agree to that tolerance.
   Continuity extends the bound to every $s$.

[MovingExperiments](../Rati/Learning/MovingExperiments.lean) applies
this argument to expected bounded continuous functions of the
estimate. [ShortRecords](../RatiSLT/ShortRecords.lean) then passes to
the original populations. If short stages recur, every consistently
estimable continuous target must agree on the two populations.

## A sharp cutoff with polynomial panel sizes

Take $m=n$, $N=\lceil n^\beta\rceil$ and $d=n^{-\alpha}$ with
$\alpha,\beta>0$. [PanelPowers](../RatiSLTExamples/PanelPowers.lean)
proves the strict cutoff

$$
             k\ \text{available}\iff \beta+k(1-2\alpha)>0.
$$

At equality the moment is unavailable. Weak estimation of the
**entire population** is possible precisely for $\alpha\le1/2$.
For larger exponents, each fixed polynomial panel size can resolve
only finitely many moments. Raising $\beta$ increases the cutoff.
The example $\alpha=1,\ \beta=2$ therefore leaves exactly the
continuous functions of mean signal as learnable targets.

The power-law results assume $d$ is known at each stage. They do
not infer an unknown decay exponent from the same observations.

## Constructing the score

Split a person's actions into $k$ disjoint blocks of size
$s=\lfloor m/k\rfloor$. Ignore the leftover actions. For each block
average the signed actions divided by $d$. Multiply these $k$ averages.
Use the same procedure for every person, then average the products.

* The [independent block calculation](../Rati/Learning/SampleBlocks.lean)
  gives conditional expectation $(\tanh(dx)/d)^k$. Reusing one noisy
  average $k$ times would introduce extra terms from repeated indices.
* [BatchMoments](../RatiSLT/BatchMoments.lean) bounds the difference
  from $x^k$ by $k d^2$, uniformly even at zero. It also bounds the
  conditional second moment by $(1+1/(s d^2))^k$.
* The [sample variance calculation](../Rati/Learning/SampleVariance.lean)
  gives the displayed panel bound using $m\le 2 k s$.

This estimate uses second moments of the table. A bound based only
on its [full score range](SLT_PANEL_MEANS.md) would miss the benefit
of averaging within a person.

## Why no estimator can beat the threshold

Take any two populations $\mu,\nu$ matching on orders strictly
below $k$. Let $p,q$ be their respective laws of one record,
$R$ the law of $m$ fair signs and $T_j(\mu)=\int\tanh(dx)^j\,d\mu(x)$.
The [exact expansion](../RatiSLT/BatchKernel.lean) is

$$
   \sum_a\frac{(p(a)-q(a))^2}{R(a)}
       =\sum_{j=0}^m \binom mj (T_j(\mu)-T_j(\nu))^2.
$$

Indeed, the inner product of two individual likelihood ratios under
$R$ is $(1+\tanh(dx)\tanh(dy))^m$. Integrating the binomial expansion
against the two populations gives the identity.

Matching ordinary moments only approximately matches the $T_j$.
For $j<k$ the [analytic remainder](../RatiSLT/BatchMatching.lean)
bounds their difference by $C d^k$. The terms of lower degree
integrate equally. For $j\ge k$ the elementary bound $2d^j$ suffices.
When $B\le 1/2$, [summing the series](../RatiSLT/BatchDistance.lean)
bounds the discrepancy by $C' B^k$ with a constant independent of
record length.

Suppose a continuous target takes different values at $\mu,\nu$.
Mix a small common share of zero-signal demonstrators into both.
[This perturbation](../RatiSLT/BatchNoise.lean) preserves moment
matching, keeps the target values different and gives both record
laws a positive lower bound relative to $R$. The
[affinity bound](../Rati/Learning/AffinityBound.lean) then forces
$N$ times the discrepancy to diverge for consistent estimation.
The common share also forces $N\to\infty$. Together they give the
[necessary condition](../RatiSLT/BatchLimit.lean) at order $k$.

Finally, such a pair exists for the kth moment itself. If the lower
moments determined it, the [affine recovery argument](SLT_PANEL_MEANS.md)
applied to the compact convex set of feasible moment vectors would
make $x^k$ a polynomial of lower degree on $[-1,1]$. More generally,
`below_iff` shows that a continuous population average is determined
by moments through degree $k-1$ exactly when its integrand is a
polynomial of degree at most $k-1$ on the signal interval.

Run `lake build RatiSLTExamples.PanelPowers` or `bash tools/check_slt.sh`
for the combined axiom audit.
