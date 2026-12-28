# Which alternatives account for the mean?

Consider a learner with an [explicit prior atom](SLT_SPIKE.md) at
the model generating the data. Even when most records have tiny
posterior costs, the costs on rare records can control the mean.
There is a simple way to compute that mean, including its leading
constant. Integrate the cost under the **original alternative prior**
up to a specific loss threshold.
The [moving-atom extension](SLT_MOVING_ATOM.md) shows how this
threshold changes when the prior odds vary with the horizon.

## Example with vanishing discount mismatch

Give the null reward zero and the direct reward model prior odds
$r:1$ with $r>0$. The direct model draws $x$ uniformly on $[-1,1]$.
It assigns binary action log odds $2d_i x$ with known $|d_i|\le1$.
The null generates independent fair actions. Write

$$
t=2+\sum_i d_i^2,\qquad R=\sqrt{\log(t)/t}.
$$

Let $S$ be the direct posterior probability and $Y$ the posterior
squared reward, including the mass at zero. When $t\to\infty$,
[DirectMean](../RatiSLTExamples/DirectMean.lean) gives

$$
\mathbb E S\sim R/r,\qquad \mathbb E Y\sim R^3/(3r).
$$

In fact, give the atom cost zero and the direct model cost $|x|^p$
for any $p\ge0$. The leading term is the integral over $[-R,R]$,

$$
\mathbb E\Pi[|x|^p;\text{direct}]
\sim \frac{1}{2r}\int_{-R}^R |x|^p\,dx
= \frac{R^{p+1}}{r(p+1)}.
$$

This includes retained history with $d_i=i^{-1/2}$, for which
$R^2\sim \log\log n/\log n$. The formula depends on how we average.
Conditioning the posterior on direct **within each record** gives
$Y/S$, of order $1/t$ both in probability and in mean. Drawing a
record, then drawing a model and reward from its posterior, then
conditioning **the resulting joint law** on the model being direct
gives mean squared reward $\mathbb E Y/\mathbb E S\sim R^2/3$.
The latter calculation weights each record by $S$.

That factor of three determines the [effect of adding a latent model](SLT_NULL_CHOICE.md#the-mean-at-the-boundary).

## General theorem

Use units in which the atom has prior mass one. Write $\mu$ for the
alternative prior on a measurable set $S$, $F_n(w)$ for the likelihood
ratio against the atom, $Z_n=\int_S F_n\,d\mu$, and $P$ for the
sampling law under the atom. The alternative part of the averaged
posterior has density

$$
q_n(w)=\mathbb E_P\left[\frac{F_n(w)}{1+Z_n}\right]
$$

relative to $\mu$. For nonnegative likelihoods of mean one,
[$0\le q_n\le 1$](../RatiSLT/SpikeDensity.lean). A measurable
nonnegative cost $g$ with zero cost at the atom induces a measure
$\nu=g\mu$. Its expected posterior cost is $\int_S q_n\,d\nu$.

Take a nonnegative discrepancy $K$ and suppose that as $z\downarrow0$,

$$
\begin{aligned}
\mu\{K\le z\} &\asymp z^\lambda(-\log z)^{m-1},\\
\nu\{K\le z\} &\sim C z^u(-\log z)^{v-1}.
\end{aligned}
$$

All sets here are restricted to $S$. Assume $\mu(S)<\infty$,
$\lambda,C>0$, bounded $g$, and $g\le B K^p$ on $S$ for some
$p\ge0$ with $u\le\lambda+p$. These last conditions cover a bounded
cost with $u=\lambda$ and powers $g=K^p$ when $K$ is bounded.
The [likelihood conditions](#likelihood-conditions) below also apply.

Set $b_t=\lambda\log(t)/t$ and $L_t=t^{-u}(\log t)^{v+u-1}$.
As the deterministic information scale $t=t_n\to\infty$,
[`Regular.cutoff_l1`](../RatiSLT/SpikeCutoff.lean) proves

$$
\int_S\left|q_n(w)-\mathbf 1_{\{K(w)\le b_t\}}\right|\,d\nu(w)=o(L_t).
$$

The **unweighted** learning coefficient $\lambda$ sets the boundary,
while the **weighted** exponents determine its cost. Three
[consequences](../RatiSLT/SpikeEvents.lean) follow.

* The mean is asymptotic to $C\lambda^u L_t$.
* The absolute error stays $o(L_t)$ uniformly when restricting both
  integrals to any measurable region, which can depend on the horizon.
  The posterior denominator always uses the entire model.
* For $0<x\le1$ the share of the mean coming from $K\le x b_t$
  tends to $x^u$. This is a statement about the ratio of two means.

If the ordinary volume also has a leading constant $C_0$, then
[power weighting](../RatiSLT/VolumeConstant.lean) by $K^p$ gives
$(u,v,C)=(\lambda+p,m,C_0\lambda/(\lambda+p))$.
[`Regular.normalized_power`](../RatiSLT/SpikePowers.lean) consequently
gives every nonnegative moment of $K/b_t$ under the joint sampling
law conditioned on an alternative draw. Its limit is
$\lambda/(\lambda+p)$.

## Likelihood conditions

[`Regular`](../RatiSLT/SpikeRegular.lean) uses three assumptions.

1. The [basic experiment bounds](../RatiSLT/SpikeExperiment.lean)
   include measurability, nonnegativity, unit mean, a second moment
   at most $\exp(C'tK)$ and a common upper bound $\exp(D-ctK)$ with
   a uniformly bounded positive exponential moment of $D$.
2. For each $0<b<a$, outside an event of probability $O(t^{-b})$
   all likelihood ratios are at most $t^a$.
3. For each fixed $s,\delta>0$, for large enough horizons and small
   enough $K$ uniformly over the alternatives,
   $\mathbb E_P F_n(w)^s\le\exp((s(s-1)+\delta)tK(w))$.

These are quantitative restrictions. A sublevel volume alone does
not force the mean formula. In particular the normalization of $K$
matters. For [binary probes](../RatiSLT/ProbeCutoff.lean) at true
signal zero, use $K=f(w)^2/2$ for any measurable signal $|f(w)|\le1$.
The [two-sided test](../Rati/Learning/OrderedTests.lean) costs at
most $2/t^a$ by monotonicity in the scalar score. The
[local power calculation](../RatiSLT/ProbePowers.lean) uses its exact
moment-generating function. No independence between horizons is used.

## Finite-alphabet IID data

[`Spike.iid_leading`](../RatiSLT/FiniteLeading.lean) applies to the
ordinary product posterior with prior $\delta_{w_0}+\mu$. Take
$t=n$ and $K(w)=\mathbb E_Q\log(p_{w_0}/p_w)$. Assume measurable
sampling probabilities, support covering the data law $Q$,
[relative finite variance](SLT_EMPIRICAL_MOMENTS.md), and
$\mathbb E_Q[p_w/p_{w_0}]=1$ for each alternative. The data law
can differ from the reference. For $Q=p_{w_0}$,
[`compact_leading`](../RatiSLT/FiniteLeading.lean) only needs
compactness, continuity and common support on the likelihood side.
The volume and cost assumptions still apply.

The [event bound](../RatiSLT/FiniteEvents.lean) allows any measurable
parameter region to change with the horizon. The [powers theorem](../RatiSLT/FiniteLeading.lean)
takes the ordinary volume law with constant $C_0$ and any $p>0$ to

$$
\mathbb E_Q\Pi[K^p]\sim
C_0\frac{\lambda}{\lambda+p}\lambda^{\lambda+p}
n^{-(\lambda+p)}(\log n)^{m+\lambda+p-1}.
$$

For the [local likelihood calculation](../RatiSLT/LocalLikelihood.lean),
put $f=\log(p_{w_0}/p_w)$. Relative finite variance on the finite
alphabet makes $|f|$ uniformly small on the data support as $K$ goes
to zero. The quadratic terms in
$e^{-sf}-1-s^2(e^{-f}-1)$ cancel. Taking expectations and using
$\mathbb E_Q e^{-f}=1$ leaves $s(s-1)K+o(K)$. The
[simultaneous test](../RatiSLT/EnvelopeTests.lean) comes from the
[central condition and finite-dimensional scores](SLT_CENTRAL.md).

## How the cutoff arises

Inside $tK\le a\log t$ with $a<\lambda$, pick a likelihood threshold
$t^b$ with $a<b<\lambda$. The mean loss of density below this
threshold is at most $t^b$ times the mean posterior probability of
the alternatives, which vanishes after this multiplication. A power
just above one pays for larger likelihoods.

Outside $tK\ge a\log t$ with $a>\lambda$, use $\lambda<b<a$.
A power just below one handles the records with all likelihoods
below $t^b$. On exceptional records and within $K\le d\log(t)/t$,
the cost is at most $B(d\log(t)/t)^p$. This local bound keeps their
contribution negligible even for high powers. The basic envelope
handles the [remaining tail](../RatiSLT/SpikeRemote.lean) for a
sufficiently large fixed $d$. Finally the two values of $a$ approach
$\lambda$ from opposite sides.

Run `lake build RatiSLT.SpikePowers RatiSLTExamples.MeanProfile`.
