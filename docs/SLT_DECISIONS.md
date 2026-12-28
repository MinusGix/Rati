# Decision-relevant singular learning

Consider an action with uncertain cost $g(w)\geq 0$ and a safe alternative with
known cost $c>0$. The Bayes action depends on which side of $c$ the posterior
mean of $g$ falls. Two experiments can agree on the marginal probability of
every dataset and give opposite answers to this question.

## Measure the loss twice

Fix a parameter region $W$, a prior $\mu$, and a population excess loss $K$.
Let $(\lambda,m)$ describe the mass of good fits under $\mu$ and
$(\lambda_g,m_g)$ the mass of those same fits under $g\,d\mu$. Thus

$$
\int_{W\cap\{K\leq t\}} g\,d\mu
=\Theta\big(t^{\lambda_g}|\log t|^{m_g-1}\big)
\qquad (t\downarrow 0).
$$

The posterior mean is a ratio of partition functions. For the population
Gibbs posterior, [`gibbsCost_rate`](../RatiSLT/Decision.lean) proves

$$
\frac{\int_W g(w)e^{-nK(w)}\,d\mu(w)}{\int_W e^{-nK(w)}\,d\mu(w)}
=\Theta\big(n^{\lambda-\lambda_g}(\log n)^{m_g-m}\big).
$$

The cost may vanish at every optimum. Such vanishing is precisely what can
change the exponents. The same calculation works for a nonnegative prediction
error or regret if its weighted volume scaling can be established.

## Random datasets

For a random sample, write $r_n=n^{\lambda-\lambda_g}(\log n)^{m_g-m}$.
[`HasRateInProbability`](../RatiSLT/Empirical.lean) means that for each
$\varepsilon>0$ there are constants $a,b>0$ such that at every sufficiently
large $n$,

$$
P\{a r_n\leq E_{\pi_n}[g]\leq b r_n\}\geq 1-\varepsilon.
$$

Lean bounds the outer probability of the exceptional set. The posterior
expectation averages over parameters given a dataset. The probability
above is over repeated datasets. This probability estimate by itself
leaves open almost sure behavior, dataset-averaged costs and convergence
in law. [Moment bounds](SLT_EMPIRICAL_MOMENTS.md) give stronger results
for finite observations and sub-Gaussian feature expansions.

### Finite observations

[`samplePosteriorCost_rate`](../RatiSLT/IID.lean) uses the ordinary product of
likelihoods $\prod_{j<n}p(X_j\mid w)$ and arbitrary parameter priors with
finite mass and finite cost integral on the region. It assumes IID data
from a finite distribution $q$, measurable model probabilities, support
containment at the reference and on $W$, the two volume laws, and SLT's
relatively finite variance condition. For
$f(x,w)=\log(p(x\mid w_0)/p(x\mid w))$ and $K(w)=E_q[f(X,w)]$ this last
condition requires $E_q[f(X,w)^2]\leq C K(w)$ uniformly on $W$.
The data law may lie outside the model.

The proof controls the empirical average $K_n$ on one event for every
parameter. Standardize the centered count of each outcome by dividing
by $\sqrt{q(x)}$, omitting cells of zero probability. The squared norm
of this vector has expectation of order at most $n$. Markov's inequality
and Cauchy–Schwarz give, with arbitrarily high probability,

$$
(nK_n(w)-nK(w))^2\leq D nK(w)
\qquad\text{for all }w\in W.
$$

On this event the likelihood ratio is bounded between
$e^{-D}e^{-2nK}$ and $e^D e^{-nK/2}$. This argument works for both integrals
on the same dataset. The more general `relativeFluctuations_of_features`
allows continuous observations when the centered log ratios have a finite
expansion in square-integrable features with the stated coefficient bound.
[`empiricalCost_rate`](../RatiSLT/Empirical.lean) also accepts a direct proof
of the uniform fluctuation bound.

### Analytic models

Import [`RatiSLT.Analytic`](../RatiSLT/Analytic.lean) to use the full SLT
free-energy theorem on an arbitrary observation space. The model must
satisfy `StandingAssumptions 2`. Both prior densities $\varphi$ and
$g\varphi$ must satisfy `FundamentalConditionII` and `ZeroSetConditions`.
In particular, a general discontinuous decision loss needs a separate
argument to apply this route.

`exists_temperedCost_rate` proves that both exponent pairs exist and work
for every fixed inverse temperature $\beta>0$. Use `temperedCost_rate`
when the exponents are already known. Subtracting the two free energies
cancels the random reference likelihood. The remainders are each tight
by convergence in distribution. A union bound controls their difference
without any assumption of independence or joint convergence.

## A decision separation

[The original coin](../RatiSLTExamples/ProbeRates.lean) uses deterministic
heads at the origin. [The noisy probes](../RatiSLTExamples/EmpiricalProbes.lean)
use genuinely random binary actions. Both have a uniform prior on the square
and cost $x^2$. In the noisy model each action has log odds twice the signal.
Paired actions are conditionally independent, with an added action at known
unit mismatch or known unit reward.

| Observed signals | Ordinary pair | Cost-weighted pair | Empirical rate |
| --- | --- | --- | --- |
| $xy$ | $(1/2,2)$ | $(1/2,1)$ | $\Theta_P(1/\log n)$ |
| $xy$ and $x$ | $(1/2,1)$ | $(3/2,1)$ | $\Theta_P(1/n)$ |
| $xy$ and $y$ | $(1/2,1)$ | $(1/2,1)$ | $\Theta_P(1)$ |

Swapping the coordinates preserves the prior and exchanges the two paired
likelihoods. Their evidence agrees for every sample, even away from typical
datasets. Each pair Blackwell-dominates the original behavior channel.

`different_empirical_decisions` couples the three procedures on the same fair
action pairs at the origin. For each confidence level, a fixed safe cost
exists such that at each sufficiently large sample size, with at least that
confidence, behavior alone and the reward probe favor deployment while
calibration favors the safe action. The chosen cost can depend on the
confidence level. This is a pointwise comparison at a singular truth.
Blackwell's guarantee concerns optimal value averaged over the prior.

See [discount mismatch and reward recovery](SLT_IRRATIONALITY.md) for the
Bellman model and the distinction between reward recovery and policy value.
