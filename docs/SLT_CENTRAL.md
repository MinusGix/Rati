# When does the posterior cost have the predicted mean?

A posterior decision uses the cost $Y_n=\Pi_{n,\beta}g$ given the sample.
A planner evaluating the procedure before collecting data may care about
$\mathbb E Y_n$. Suppose the two [volume laws](SLT_DECISIONS.md) predict

$$
R_n=n^{\lambda-\lambda_g}(\log n)^{m_g-m}.
$$

For a finite observation model containing the data law at the reference
point, **every fixed inverse temperature $0<\beta<1$ gives**
$\mathbb E Y_n=\Theta(R_n)$ under the assumptions below. At ordinary
Bayes, $\beta=1$, every fractional moment of order strictly between zero
and one has the predicted order. A bounded decision with $R_n\to0$
therefore satisfies

$$
\frac{\log\mathbb E Y_n}{\log R_n}\longrightarrow1.
$$

This last limit allows a logarithmic factor in the mean when $R_n$ is a
negative power of $n$. For costs bounded by a matching power of the
excess loss, the [stronger arithmetic result](SLT_EMPIRICAL_MOMENTS.md)
applies even at and above $\beta=1$.

[An atom at the truth](SLT_SPIKE.md) realizes the logarithmic gap.
With common support and positive learning coefficient among the
alternatives, the mean at $\beta=1$ gains a factor
$(\log n)^{\lambda_g}$. The full prior has learning coefficient zero
and weighting by the cost removes the atom.

## What to check in a model

Let $Q$ be the data distribution, $p_0$ the reference forecast and $p_w$
a candidate. Write $f(x,w)=\log(p_0(x)/p_w(x))$ and $K(w)=E_Q f(X,w)$.
All forecasts cover the support of $Q$. The **central condition at
$\eta>0$** is

$$
\mathbb E_Q \exp(-\eta f(X,w))\le1\qquad\text{for every candidate }w.
$$

At $\eta=1$ this is a test of the reference forecast. For each alternative
$v=p_w$, [MixtureOptimal.iff_expect_le](../Rati/Learning/MixtureOptimal.lean)
proves the equivalence

$$
E_Q[v(X)/p_0(X)]\le1
\quad\Longleftrightarrow\quad
D(Q\|p_0)\le D(Q\|(1-t)p_0+t v)\quad(0\le t<1).
$$

If a mixture with $v$ would improve expected log loss, a small enough
positive step already does so. The proof gives a quadratic bound on the
gain. Mixture optimality against individual candidates implies the same
property against any finite ensemble. A KL minimizer in a convex model
passes the test. In a nonconvex model the competing mixtures may lie
outside the model, so checking loss only at the candidates can miss an
improving direction. When $Q=p_0$ the test is automatic, even if a candidate
places some mass outside the data support.

Under this unit central condition the following are equivalent for a
finite alphabet, by [rfv_iff_ratioFloor](../RatiSLT/RatioFloor.lean).

* The relatively finite variance condition
  $E_Q f(X,w)^2\le C K(w)$ holds uniformly in $w$.
* For some $\rho>0$, $p_w(x)\ge\rho p_0(x)$ for every candidate and
  every $x$ with $Q(x)>0$.

Continuity of the probabilities on a compact region gives the second
condition by support containment. The proof in the other direction uses
the RFV bound on $K$ and isolates each positive-probability cell in the
second moment.

## Which moment orders follow?

Use measurable model probabilities, a measurable parameter region,
a finite prior on that region, and a measurable nonnegative cost with
finite prior integral. Assume the two sublevel laws and RFV. For IID
observations from a finite alphabet, the central condition gives

$$
\sup_{n\ \mathrm{large}}\mathbb E\exp\!\left(
 q\,|\log Y_n-\log R_n|\right)<\infty
 \qquad (q>0,\ q\beta<\eta).
$$

In particular $\mathbb E[Y_n^s]=\Theta(R_n^s)$ for **all real powers**
with $|s|\beta<\eta$, including inverse powers. The condition is
sufficient. A particular decision may admit additional moments.

| Lean result | Use |
| --- | --- |
| [finite_central_moments](../RatiSLT/FiniteCentral.lean) | A given central exponent, including misspecified models |
| [realizable_sample_moments](../RatiSLT/FiniteCentral.lean) | True reference, ordinary product likelihood, any $0<q<1$ |
| [realizable_warm_mean](../RatiSLT/FiniteCentral.lean) | Sharp arithmetic rate for every fixed $0<\beta<1$ |
| [compact_mixture_moments](../RatiSLT/RatioFloor.lean) | Continuous finite model on a compact region, mixture-optimal reference |
| [compact_mixture_log_mean](../RatiSLT/BoundedCosts.lean) | Leading log of the mean at $\beta=1$ for bounded costs |
| [HasLogMomentRate.mean_zero_iff](../RatiSLT/BoundedCosts.lean) | For bounded costs any positive log moment suffices for mean consistency iff $R_n\to0$ |

For the log limit, every fixed $0<s<1$ gives constants with
$c R_n\le E Y_n\le C_s R_n^s$. The upper bound uses boundedness of the
cost. The lower bound follows from bounded mean absolute log error.
Taking logs first, then letting $s$ approach one, gives the limit.

## Why a pointwise condition works for a continuum

[HasLinearScores.cost](../RatiSLT/CentralMoments.lean) uses a more general
form of the argument. Let $Y(w)$ now denote the log likelihood ratio of
the whole record and $k(w)=nK(w)$. Suppose

$$
Y(w)=z\cdot a(w)-k(w),\qquad
\|a(w)\|^2\le k(w),\qquad
\mathbb E\exp(p\|z\|^2)\le M.
$$

A [finite sub-Gaussian feature expansion](../RatiSLT/CentralScores.lean)
gives this representation after rescaling. The observations themselves
may be continuous. The central bound needed on the whole record is
$\mathbb E\exp(\eta Y(w))\le1$ at each fixed $w$.

1. On $j\le k<j+1$, round each of the $d$ coefficients down to an
   integer. Choose one [model representative](../RatiSLT/ScoreCover.lean)
   per occupied cube. At most $(2j+5)^d$ representatives are needed.
2. Pay for every representative with weight $\exp(-\delta(j+1))$.
   Polynomial growth makes the total expected cost finite for every
   fixed $\delta>0$. Replacing a candidate by its representative costs
   at most $\delta\|z\|^2$ plus a constant on the log scale.
   The [common bound](../RatiSLT/ScoreDominance.lean) provides one
   integrable $H$ of bounded mean satisfying, simultaneously for all $w$,

   $$
   \exp\{\eta Y(w)-\delta(k(w)+\|z\|^2)\}\le H.
   $$

3. [Combine](../RatiSLT/CentralControl.lean) this with
   $Y(w)\le(\|z\|^2-k(w))/2$. A small fraction of the latter inequality
   restores strict decay in $k$. An arbitrarily steep multiple of $k$
   is allowed for a lower likelihood comparison. Both sides use the
   same random variable $\log(H+\exp(p\|z\|^2))$.
4. The resulting exponential bounds apply to the prior and the
   cost-weighted prior on the same record. Their ratio gives every
   log moment strictly below $\eta/\beta$.

Run `lake build RatiSLT.BoundedCosts` to check the entire argument.
