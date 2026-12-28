# What if zero reward has positive prior probability?

Consider the [discount experiment](SLT_VANISHING.md). The true reward
coefficient is zero, so each action is fair. The learner knows the
mismatch multipliers $d_i$. It now gives positive prior probability to
the exact hypothesis $x=0$. The remaining prior is uniform on the square
$(x,y)\in[-1,1]^2$. All fixed positive odds between these hypotheses work.

Let $t=2+\sum_i d_i^2$. A posterior draw with reward coefficient $x$ has
deployment cost $x^2$. Write $Y$ for the posterior mean of that cost.
With an [atom at zero](../RatiSLTExamples/AtomicReward.lean), the
following are two-sided orders. The mean averages over the observed
actions at the fixed truth.

| Signal | Continuous prior, both orders | With atom, typical $Y$ | With atom, $\mathbb E Y$ |
| --- | --- | --- | --- |
| Known mismatch $x$ | $1/t$ | $t^{-3/2}$ | $(\log t/t)^{3/2}$ |
| Latent amplitude $xy$ | $1/\log t$ | $t^{-1/2}$ | $(\log t/t)^{1/2}$ |

The atom makes an especially large difference with latent amplitude.
A small product can come from large reward and small amplitude. Giving
the exact zero-reward hypothesis its own mass lets the learner reject
much of this ambiguity. This is a **pointwise** result at zero. It gives
no uniform advantage over nonzero rewards. The posterior cost also
differs from the squared posterior mean and from policy regret at the
original discount.

For the [exact leading constants](SLT_CUTOFF.md) and a description of
which alternatives contribute to the mean, use the stronger cutoff
theorem. It takes the discrepancy at zero signal to be $f^2/2$ per
unit of information.

## How much history to retain

[AtomicSchedules](../RatiSLTExamples/AtomicSchedules.lean) proves that
$Y/\mathbb E Y$ tends to zero in probability **if and only if** the
squared mismatch sum tends to infinity. The criterion allows changing
designs, including designs whose information decreases on some rows.
In the polynomial case with $\alpha\ge0$ it gives the following comparison.

| Design at horizon $n$ | When the gap diverges | Information scale then |
| --- | --- | --- |
| All probes use $n^{-\alpha}$ | $\alpha<1/2$ | $n^{1-2\alpha}$ |
| Keep probe $i$ at $i^{-\alpha}$ | $\alpha\le1/2$ | $n^{1-2\alpha}$ below the boundary and $\log n$ at it |

For example, with latent amplitude and retained history at $\alpha=1/2$,
the typical cost has order $1/\sqrt{\log n}$. The mean has order
$\sqrt{\log\log n/\log n}$. Consider a safe action costing

$$
s_n=\frac{(\log\log n)^{1/4}}{\sqrt{\log n}}.
$$

* Averaging the two posterior costs before choosing favors safety for
  all sufficiently large $n$.
* Choosing the cheaper action after seeing the record favors deployment
  with probability tending to one. The mean assessed cost of this rule,
  $\mathbb E\min(Y_n,s_n)$, is $o(s_n)$.
* The records on which safety is at least as attractive carry an
  asymptotically unit fraction of $\mathbb E Y_n$.

These are [comparisons of posterior assessments](../RatiSLT/SpikeActions.lean)
under the fair sampling law. At the fixed truth the actual deployment
cost is zero. A prior-predictive evaluation would average over possible
truths as well.

[Allowing both continuous models](SLT_NULL_CHOICE.md) gives a second
way for averaging to hide a decision change. The latent model can have
negligible posterior odds on every record and a negligible effect on
the mean cost while reversing the action with high probability.

## A general first-moment theorem

Use likelihood ratios $F_t(w)$ relative to a reference parameter $w_0$.
The unnormalized prior is $\delta_{w_0}+\mu$. This normalizes the atom's
mass to one and absorbs the odds into the alternative measure $\mu$.
Write $K\ge0$ for the population loss, $g$ for a bounded nonnegative
cost vanishing at $w_0$, and $\nu=g\mu$. Suppose

$$
\begin{aligned}
\mu\{K\le z\}&=\Theta(z^\lambda(-\log z)^{m-1}),\qquad \lambda>0,\\
\nu\{K\le z\}&=\Theta(z^u(-\log z)^{v-1}).
\end{aligned}
$$

All masses and integrals are restricted to the chosen parameter region.
The [atom](../RatiSLT/SpikePrior.lean) changes the ordinary exponents to
$(0,1)$ and leaves the cost-weighted exponents unchanged. Put
$R_t=t^{-u}(\log t)^{v-1}$. Then

$$
Y_t=\frac{\int F_t\,d\nu}{1+\int F_t\,d\mu},
\qquad
\boxed{\mathbb E Y_t=\Theta(R_t(\log t)^u).}
$$

The [mean theorem](../RatiSLT/SpikeMean.lean) works uniformly over
[experiments](../RatiSLT/SpikeExperiment.lean) satisfying, for positive
constants $c,C,p$,

$$
\mathbb E F_t(w)=1,\quad
\mathbb E F_t(w)^2\le e^{CtK(w)},\quad
F_t(w)\le e^{D_t-ctK(w)},\quad
\sup_t\mathbb E e^{pD_t}<\infty .
$$

The likelihoods are jointly measurable and nonnegative. The upper
bound holds simultaneously over the region almost surely. The proof
also works for the posterior probability of the alternative component,
using $\nu=\mu$. For typical costs a lower likelihood estimate matters
as well. The IID and discount applications supply it.

### Why the logarithm appears

1. With high probability the alternatives' evidence is below the mass
   of the atom. The [probability of failure](../RatiSLT/SpikeEvidence.lean)
   is at most a negative power of $t$.
2. For $K\le d\log t/t$ with $d>0$ small, the second moment bound means
   at least half of each likelihood ratio's expectation survives after
   discarding that event. The denominator is at most two on the
   remaining records. This gives a [lower bound](../RatiSLT/SpikeLower.lean)
   of a quarter of the weighted mass in that sublevel set.
3. For the [upper bound](../RatiSLT/SpikeUpper.lean) use a larger fixed
   multiple of $\log t/t$. Inside, average the likelihood ratios exactly.
   Outside, the likelihood bound and bounded cost make the contribution
   negligible. [Enlarging the sublevel](../RatiSLT/SpikeScale.lean) from
   $1/t$ to $\log t/t$ explains the entire extra log power.

## What happens to the fractional moments?

For a finite observation alphabet, [Spike.compact_rates](../RatiSLT/SpikeFinite.lean)
assumes a true reference, common support, continuous sampling
probabilities, and a compact region. For ordinary product likelihoods
and $t=n$ it gives both the mean above and

$$
\mathbb E\exp(q|\log(Y_n/R_n)|)=O(1)\qquad(0<q<1).
$$

In particular $Y_n=\Theta_P(R_n)$. If $u>0$,
[Rates.no_endpoint](../RatiSLT/SpikeRates.lean) rules out every $q\ge1$.
The [warm posterior](SLT_CENTRAL.md) has the ordinary mean order
$\Theta(R_n)$ at each fixed inverse temperature below one.

[Spike.iid_rates](../RatiSLT/SpikeFinite.lean) also allows misspecification
under relative finite variance, measurable probabilities, coverage of the
data support and $\mathbb E_Q[p_w/p_0]=1$ for each alternative. The
[second-moment proof](../RatiSLT/SpikeSecond.lean) uses finiteness of the
alphabet. Even with a true reference, candidates assigning mass outside
the data support can have a strictly smaller mean likelihood ratio.
The mean theorem above uses equality. The fractional-moment result
only needs the [central inequality](SLT_CENTRAL.md).

For discount probes the observations need not be identically distributed.
[ProbeSpike](../RatiSLT/ProbeSpike.lean) verifies the experiment assumptions
with $K=(f(w)-u_0)^2$ for any true signal $u_0\in[-1,1]$ and candidate
signals in this interval. [ProbeSpikeRates](../RatiSLT/ProbeSpikeRates.lean)
gives the typical and arithmetic orders even for bounded information.
The [known and latent exponents](../RatiSLTExamples/ProbeRates.lean)
after weighting by $x^2$ are $(3/2,1)$ and $(1/2,1)$.

Run `lake build RatiSLT.SpikeFinite RatiSLTExamples.AtomicSchedules` to check
the finite-observation and discount applications.
