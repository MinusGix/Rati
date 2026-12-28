# Which empirical posterior rates survive averaging?

Suppose a learner sees IID data and evaluates the posterior cost of
deploying a policy. Let $K(w)$ be its population excess log loss, $L_n(w)$
the empirical average log loss relative to the same reference, and
$\Pi_{n,\beta}$ the posterior with density proportional to
$\exp(-\beta nL_n(w))$ against the prior. Fix $\beta>0$.

The power of $K$ and the power of the posterior average answer different
questions. For example, $\mathbb E[\Pi_{n,1} K^2]$ measures a posterior
draw's second moment, while $\mathbb E[(\Pi_{n,1} K)^2]$ measures how large
the conditional risk gets across datasets.

## The finite-observation results

Assume the [finite model conditions](SLT_DECISIONS.md#finite-observations).
The data law may lie outside the model. The support conditions let us use
ordinary product likelihoods at $\beta=1$. The parameter can be continuous
and the prior need only have finite mass on the region.

Write $(\lambda,m)$ for the exponents of the mass of $\{K\le u\}$ as
$u\downarrow0$. For an arbitrary nonnegative cost $g$ with finite prior
integral, let $(\lambda_g,m_g)$ be the corresponding exponents after
weighting by $g$. Put

$$
R_n=n^{\lambda-\lambda_g}(\log n)^{m_g-m},
\qquad Y_n=\Pi_{n,\beta}g.
$$

* [Ordinary posterior](../RatiSLT/FiniteMoments.lean) — At $\beta=1$,
  **samplePosteriorCost_moments** supplies some $q>0$ with
  $\mathbb E[\exp(q|\log Y_n-\log R_n|)]\le C$ for all large $n$.
  In particular $\mathbb E[\log Y_n]=\log R_n+O(1)$ and
  $\mathbb E[Y_n^s]=\Theta(R_n^s)$ for every $-q\le s\le q$.
* [Temperature](../RatiSLT/FiniteMoments.lean) — **finite_cost_moments**
  gives a single $t>0$ for the model and sampling law. Every fixed pair
  with $q\beta<t$ works across all such costs and priors. In particular
  **finite_warm_mean** gives $\mathbb E[Y_n]=\Theta(R_n)$ for every
  $0<\beta<t$. The [central condition](SLT_CENTRAL.md) improves the
  cutoff to one at a true or mixture-optimal reference.
* [Loss of a posterior draw](../RatiSLT/FiniteMoments.lean) —
  **samplePosteriorCost_loss_tail** gives
  $\mathbb E[\Pi_{n,1}\{nK\ge z\}]\le A e^{-cz}$ uniformly in $z$.
  When $\lambda>0$, **samplePosteriorCost_loss_moments** gives
  $\mathbb E[(\Pi_{n,1} K^r)^s]=\Theta(n^{-rs})$ for every fixed $r\ge0$
  and $s>0$. Only the ordinary sublevel exponents are needed here.
* [More general costs](../RatiSLT/EmpiricalLoss.lean) — For any fixed
  $\beta>0$, if $0\le g\le H K^r$ then
  $\mathbb E[Y_n^s]=O(n^{-rs})$ for all $s>0$. If the weighted volume
  has exponents $(\lambda+r,m)$ and finite mass, the order is sharp.
  For $g=K^r$ the [outer shell argument](../RatiSLT/LossWeight.lean)
  supplies those exponents when $\lambda>0$.

Measurement of a signal can leave a reward coordinate uncertain.
For instance $x^2$ need not be bounded by any positive power of
$x^2y^2$. In this case the loss theorem alone says little about reward
recovery. The [discount experiments](SLT_MOMENTS.md) give more specific
results, including a [gap between typical and average costs](SLT_RARE_RECORDS.md)
for changing designs.

## A condition on a single random multiplier

The argument works on general observation spaces if for all large $n$
one can find a nonnegative $D_n$ satisfying, almost surely and
simultaneously for all parameters in the region,

$$
(nL_n(w)-nK(w))^2\le D_n\,nK(w),
\qquad \sup_{n\ \mathrm{large}}\mathbb E e^{pD_n}<\infty
$$

for some $p>0$. This is [HasExpFluctuations](../RatiSLT/FeatureControl.lean).
The empirical losses are jointly measurable. All averaging is over the
same data as were used to fit the posterior.

A finite centered feature expansion $f(x,w)-K(w)=\sum_i z_i(x)a_i(w)$
suffices when $\sum_i a_i(w)^2\le C K(w)$ and each $z_i$ is sub-Gaussian
with variance proxy $b>0$. One can take

$$
D_n=\frac Cn\sum_i\left(\sum_{j<n}z_i(X_j)\right)^2,
\qquad p=\frac{1}{4Cb(1+\#\{i\})}.
$$

The [Gaussian mixture calculation](../RatiSLT/SubgaussianSquare.lean)
controls each coordinate's squared sum. Bounding the maximum by a sum
of exponentials avoids any assumption of independence across features.
For finite observations the standardized cell counts supply bounded
features, and [relative finite variance](../RatiSLT/IID.lean) supplies
the coefficient bound even when some cells have zero probability.
The same condition bounds $K$ by comparing its square to the second
moment of $f$.

## Why the denominator is manageable

For $x=nL_n-nK$, $y=nK$ and $a>0$ we have
$|x|\le aD_n+y/(4a)$. Use one choice $a>0$ on the lower side of the
likelihood and another $b>1/4$ on its upper side. Both reference losses
are then positive multiples of $K$. For the relative evidence $Z_n$
and $V_n=n^{-\lambda}(\log n)^{m-1}$ this gives

$$
-C-\beta aD_n
\le \log(Z_n/V_n)
\le C+\beta bD_n.
$$

The constants may depend on $a,b,\beta$. Since $a$ may be arbitrarily
small, every fixed inverse moment of $Z_n/V_n$ is bounded. Applying
the same comparison to the weighted prior bounds the absolute log error
of $Y_n$ by $C'+\beta(a+b)D_n$. This proves the
[posterior moment bound](../RatiSLT/EmpiricalBounds.lean) whenever
$q\beta<4p$.

[HasLogMomentRate](../RatiSLT/LogMomentRate.lean) turns the result into
a uniform tail bound. For $u\ge1$ the chance of missing
$[R_n/u,uR_n]$ is at most $C/u^q$. Every integrable power has a matching
lower bound by the tangent inequality for the log. A matching upper bound
outside the guaranteed interval needs a separate argument.

For powers of the loss, a [fractional exponential tilt](../RatiSLT/MomentEnvelope.lean)
provides that argument. A small fraction of the exponential decay in $nK$
absorbs the desired power. The fraction can depend on the outside power $s$
so that the remaining factor in the dataset average is bounded by
$C\exp(pD_n)$. This step is why the result holds at every fixed positive
temperature.

## Check the proofs

Run `lake build RatiSLT.FiniteMoments` for the finite models and their
general dependencies. The combined axiom check is part of
`bash tools/check_slt.sh`.
