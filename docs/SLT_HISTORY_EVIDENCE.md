# Learning reward while ruling out the true speed

When reward is zero, every speed generates the **same fair signs**.
Yet a Bayesian learner using a continuous prior on $[0,1/2]$ can
learn the reward and become convinced the speed is near $1/2$.
Both effects follow from how much prior mass predicts a fair record.

## A decision with two observation protocols

Suppose deployment costs $x^2$ and safety costs $1/20$. Take a uniform
reward $x$ on $[-1,1]$ and an independent uniform exponent $\alpha$ on
$[a,1/2]$, where $0\le a<1/2$. The action at age $i$ has log odds
$2i^{-\alpha}f$. The direct signal is $f=x$. In the latent model,
$f=xy$ with an additional independent uniform $y$ on $[-1,1]$.

Couple the observations by using the same fair signs in each protocol.
This is valid at a true zero signal. The protocols have different
likelihoods away from zero.

| Protocol | Posterior mean of $x^2$ | Decision |
| --- | --- | --- |
| Fresh batch of $n$ actions, all at age $n$, direct signal | At least $1/18$ on every record for $n>1$ | Safe |
| One action at each age $1,\ldots,n$, direct signal | Order $1/\log n$ | Eventually deploy almost surely |
| One action at each age $1,\ldots,n$, latent signal | Order $1/\log\log n$ | Eventually deploy almost surely |

The [reversal](../RatiSLTExamples/HistoryCritical.lean) holds for every
fixed safe cost strictly between zero and $1/18$. Both orders hold in
probability and for the expectation over fair records. They describe
the squared reward of a posterior draw. Squaring the posterior mean
is a different loss.

For both retained protocols the posterior mean of $1/2-\alpha$ has
order $1/\log n$. If the actual speed is $0.2$, for instance, the
learner eventually puts very little mass on an interval around $0.2$
in probability. This is possible because the true zero law lies in
every speed model.

## Two contributions to free energy

Let $w$ have finite prior $\mu$ on $S$, and independently let the
speed have finite prior $\nu$ supported on $[0,b]$, $b\le1/2$. A
single speed is drawn for the entire history. Assume $|f(w)|\le1$.
Write $G=b-\alpha$ on that support. We use two sublevel laws as
$\epsilon\downarrow0$,

$$
\begin{aligned}
\mu\{w\in S:f(w)^2\le\epsilon\}
  &\asymp \epsilon^\lambda |\log\epsilon|^{m-1},\qquad \lambda>0,\\
\nu\{G\le\epsilon\}
  &\asymp \epsilon^p |\log\epsilon|^{q-1}.
\end{aligned}
$$

Here $\asymp$ means bounded above and below by fixed positive
multiples. A uniform interval ending at $b$ has $(p,q)=(1,1)$.
Positive mass at $b$ gives $(0,1)$. The estimates also cover
noninteger exponents. The two information scales are

$$
B_n=\sum_{i=1}^n i^{-2b},\qquad L_n=\log n.
$$

$B_n$ is the information at the fastest allowed decay. It has order
$n^{1-2b}$ for fixed $b<1/2$ and equals the harmonic number at $b=1/2$.
Define $s_{\lambda,m}(u)=u^{-\lambda}(\log u)^{m-1}$ and let $Z_n$
be marginal likelihood divided by $2^{-n}$. The [evidence theorem](../RatiSLTExamples/HistoryEvidence.lean)
gives the scale

$$
R_n=s_{\lambda,m}(B_n)s_{p,q}(L_n),
\qquad \mathbb E_0|\log Z_n-\log R_n|=O(1).
$$

The expectation uses the fair data law. The [free energy](../RatiSLTExamples/HistoryFreeEnergy.lean)
$F_n=-\log(2^{-n}Z_n)$ therefore satisfies

$$
F_n=n\log 2+\lambda\log B_n-(m-1)\log\log B_n
       +p\log L_n-(q-1)\log\log L_n+O_{L^1}(1).
$$

At $b=1/2$ the two leading corrections have the same scale. Under a
uniform speed prior, the direct correction is $\tfrac32\log\log n$
up to bounded mean absolute error. The latent correction has the
additional term $-\log\log\log n$. The Lean examples use ordinary
volume for the reward coordinates. Normalizing those priors shifts
free energy by a constant.

## Which terms matter to a decision?

For a nonnegative cost $g(w)k(\alpha)$, weight each prior by its own
factor. Suppose the weighted measures remain finite with exponents
$(\lambda',m')$ and $(p',q')$, with $\lambda'>0$. The
[posterior mean](../RatiSLTExamples/HistoryDecisions.lean) has scale

$$
B_n^{\lambda-\lambda'}(\log B_n)^{m'-m}
L_n^{p-p'}(\log L_n)^{q'-q}.
$$

This again means bounded mean absolute log error. It gives a two-sided
order in probability and a lower bound on the arithmetic mean. A
separate argument is needed for an upper bound on that mean. See the
[rare-record example](SLT_RARE_RECORDS.md) for why this matters.

For a reward-only cost the entire speed factor cancels. The endpoint
$b$ still determines $B_n$. In the direct model, weighting by $x^2$
raises $\lambda$ from $1/2$ to $3/2$. In the latent model it leaves
$\lambda=1/2$ unchanged and lowers $m$ from 2 to 1. This gives the
[sharp reward orders](../RatiSLTExamples/HistoryRates.lean)
$1/B_n$ and $1/\log B_n$.

For a speed-only cost the entire signal factor cancels. In fact,
when $p>0$, for every $s,r\ge0$, the posterior mean of
$(f^2)^s G^r$ has order $B_n^{-s}L_n^{-r}$ both in probability
and after averaging over records. This includes noninteger powers.

## Why rare histories do not spoil these rates

The proof has three pieces.

1. **A deterministic comparison.** Put $d_i=i^{-b}$ and
   $v_i=i^{-\alpha}f$. Total energy is $\sum_i v_i^2/2$. Separation
   is $(\sum_i d_i\tanh v_i)^2/(8 B_n)$. For a fixed positive
   curvature constant $\kappa$ the [projection bounds](../RatiSLTExamples/HistoryInformation.lean)
   give
   $$
   \mathrm{energy}\le\tfrac12 B_n e^{2L_nG} f^2,\qquad
   \mathrm{separation}\ge \tfrac{\kappa^2}{72} B_n e^{L_nG} f^2.
   $$
   The [nested integral estimate](../RatiSLT/NestedLaplace.lean)
   integrates the signal first. Exponentially increasing its information
   reduces its Laplace scale exponentially in $L_nG$. Integrating the
   gap gives the second factor in $R_n$.
2. **Control of the denominator.** Let $Z_n^-$ use the reflected
   predictor $-v$. By [reflection](../RatiSLT/EvidenceComparison.lean),
   $Z_n Z_n^-$ is at least the square of the integrated
   $e^{-\mathrm{energy}}$. For a record of signs $a_i$, multiply
   each evidence by $W=\exp(-(\sum_i d_i a_i)^2/(4B_n))$.
   Both resulting expectations are at most $\sqrt2$ times the integral
   of $e^{-\mathrm{separation}}$, while $\mathbb E_0 W^{-1}\le\sqrt2$.
   The same reasoning works for the fourth power of a cost in the
   numerator. [Two elementary inequalities](../RatiSLT/EvidenceMean.lean)
   then control its posterior mean.
3. **An exponential tail.** With
   $$
   D_n=\tfrac{\kappa^2}{576}B_n n^G f^2+
       \tfrac{\lambda}{16} L_nG,
   $$
   the [envelope](../RatiSLTExamples/HistoryEnvelope.lean) gives
   $\mathbb E_0\mathbb E_{\pi_n}e^{D_n}\le C$ for all large $n$.
   Thus $\mathbb E_0\pi_n(D_n\ge t)\le Ce^{-t}$. In particular
   $$
   \mathbb E_0\pi_n(\alpha\le b-\delta)
     \le C n^{-\lambda\delta/16},\qquad \delta\ge0.
   $$
   This [exclusion bound](../RatiSLTExamples/HistoryTails.lean) is
   conservative. It applies even for $p=0$.

For squared reward the [maximal score estimate](../RatiSLTExamples/HistoryUpper.lean)
also gives upper bounds uniform in the endpoint and the speed weights,
including weights chosen from the observed record. Sharp lower orders
here use the stated fixed priors. For arbitrary speed priors, including
ones above $1/2$, see the [almost sure boundary](SLT_HISTORY_BOUNDARY.md).

If the learner also assigns prior probabilities to the direct and latent
models, [model choice](SLT_MODEL_CHOICE.md) relates their Bayes factor
to these costs and gives the leading constants.
