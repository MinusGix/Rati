# What KL agreement guarantees for a decision

Two learners use the same likelihood and the same loss. They can
agree to high precision about the population before and after seeing
the data, yet one pays arbitrarily many times the other's regret.

Here is one [example](../RatiSLTExamples/EntropySeparation.lean).
Take $t=\sqrt{\log B}$, where $B$ is total exposure. Give the two
learners prior odds $e^{-2t}$ and $e^{-t}$ on a pure population.
Set the price two transition widths above the critical price.

| Comparison | Limit as exposure grows |
| --- | --- |
| KL between priors, in either direction | $0$ |
| KL between laws of the entire data record | $0$ |
| Expected KL between posterior distributions | $0$ |
| Expected squared supremum of the posterior probability difference over events | $0$ |
| Maximum absolute regret of either learner over all evaluation weights | $0$ |
| Lighter learner's regret divided by heavier learner's, evaluated under the heavier prior | $\exp((1+o(1))t)$ |
| Heavier learner's regret divided by lighter learner's, evaluated under the lighter prior | $2+o(1)$ |

Each KL comparison uses the first distribution for expectations.
Both directions work, with their respective expectations. Each
regret comparison keeps the evaluation distribution fixed across
the two learners. The price and priors vary with the horizon.
For a related failure with two fixed priors and a different price,
see [rare mistakes and unbounded regret](SLT_EQUIVALENT_PRIORS.md).

If the learner knows only that its weight is between the two,
[the best worst ratio](SLT_INTERVAL_DECISION.md) tends to two.
The heavier posterior achieves that guarantee.
For a [KL budget around a reference weight](SLT_KL_RADIUS.md),
the minimax answer depends on the direction of the divergence.

## What passes from priors to posteriors

For a measurable state space, a finite observation and prior laws
$\mu,\nu$, write $m_\mu,m_\nu$ for the predictive probabilities
and $\mu_y,\nu_y$ for the [posterior measures](../RatiSLT/PosteriorMeasure.lean).
Suppose $D(\mu\Vert\nu)<\infty$. Wherever $m_\mu(y)>0$, the
[posterior likelihood ratio](../RatiSLT/PosteriorDensityRatio.lean)
satisfies, $\mu_y$-almost everywhere,

$$
 \log\frac{d\mu_y}{d\nu_y}(w)=
 \log\frac{d\mu}{d\nu}(w)-\log\frac{m_\mu(y)}{m_\nu(y)}.
$$

The common likelihood cancels. The zero measure at an impossible
observation agrees with Rati's convention for posterior reports.
Averaging gives the [KL chain rule](../RatiSLT/PosteriorEntropy.lean)

$$
 D(\mu\Vert\nu)=D(m_\mu\Vert m_\nu)+
 \mathbb E_{m_\mu}D(\mu_Y\Vert\nu_Y).
$$

Write $V$ for the supremum of absolute probability differences
over measurable events. [Pinsker's inequality](../RatiSLT/PosteriorPinsker.lean)
applied to binary reports gives

$$
 2\left(V(m_\mu,m_\nu)^2+\mathbb E_{m_\mu}V(\mu_Y,\nu_Y)^2\right)
 \le D(\mu\Vert\nu).
$$

Consequently, [`MergesInKL`](../RatiSLT/PosteriorKLMerge.lean)
implies convergence of both KL terms and the two variation
terms for **any sequence of common finite experiments**. Their
alphabets can change. The posterior results are averages over records.
They impose no pointwise guarantee on a rare record.

## Why the two rates can be chosen separately

Use the [retained signs model](SLT_RECORD_INFORMATION.md) with
bounded information per person, $B\to\infty$ and endpoint Fisher
information $J$. At contamination fraction $s$ the sign of a new
person is low with probability $s$. Predicting high costs $4Cs$
in expectation, predicting low costs $4(1-s)$. Regret subtracts
the smaller cost. The prior $\pi_p$ places mass $p$ at $s=0$
and otherwise draws $s$ uniformly on $[0,1]$.

For any $r,d>0$, set $u=r+1+d$ and use

$$
 C=\frac{\sqrt J}{t}+u\frac{\sqrt J}{t^2},\qquad
 \frac{p}{1-p}=e^{-ut},\qquad \frac{q}{1-q}=e^{-(r+1)t}.
$$

Both weights vanish. For a common slab giving zero mass to the
spike, [the full measure KL is binary KL](../RatiSLT/SpikePriorKL.lean).
Adding the two directions gives the exact identity

$$
 D(\pi_p\Vert\pi_q)+D(\pi_q\Vert\pi_p)
 =(q-p)\log\frac{q/(1-q)}{p/(1-p)}
 =(q-p)dt=o(e^{-rt}).
$$

[The decay bound](../RatiSLTExamples/PriorEntropyRate.lean)
also works for general negative log odds offsets. Increasing $r$
shrinks both weights faster. The gap between the offsets stays $d$.

Write $f_p$ for the posterior rule and $R_f(q)$ for its expected
regret under $\pi_q$. The [protection floor](SLT_PROTECTION_FLOOR.md)
puts the light learner exactly on the boundary where the endpoint
starts to affect leading cost. The heavy learner is $d$ units above
it. By [`entropy_separation`](../RatiSLTExamples/EntropySeparation.lean),

$$
 \frac{R_{f_p}(q)}{R_{f_q}(q)}=\exp((d+o(1))t),\qquad
 \frac{R_{f_q}(p)}{R_{f_p}(p)}\longrightarrow 1+d^2.
$$

The extra regret of the light learner comes from predicting low at
the pure population. That event is rare under both priors. Its cost
is large compared with the heavy learner's very small regret.

## Absolute regret

For effective training displacement $v$ and ordinary evaluation
log odds displacement $z$, the [absolute rate](../RatiSLTExamples/AbsoluteMismatch.lean)
is

$$
 \log R_{f_p}(q)=-\tfrac12\log B +
 \big[(z-v)_+-z_+\big]t+o(t).
$$

At each horizon, $R_f(q)$ is affine in $q$. Its
[maximum](../RatiSLTExamples/MaximumPriorRisk.lean) is attained
at an endpoint and is at most twice $R_f(1/2)$. This gives a
[uniform rate](../RatiSLTExamples/UniformMismatch.lean), even
for evaluation weights with no limiting displacement,

$$
 \log\max_{0\le q\le1}R_{f_p}(q)
 =-\tfrac12\log B+(-v)_+t+o(t).
$$

In particular every power $B^\alpha$ with $\alpha<1/2$ times the
maximum tends to zero. The maximum varies the spike weight while
keeping the uniform slab. [Worst-population regret](SLT_WORST_POPULATION.md)
also allows individual populations inside that slab.

## Fixed priors with a common mean law

We can also vary the [conditional distribution](../RatiSLT/ConditionalMixture.lean)
of the population at a given mean. Keep a spike of mass $p$ at
the pure high population. On the remaining mass draw $u$ uniformly
on $[0,1]$. Both [shapes](../RatiSLTExamples/ConditionalShapes.lean)
have mean $1-2u$. One puts a fraction $u$ at $-1$ and the rest at
$+1$. The other puts everyone at the mean.

The reference $\rho$ picks the first shape with probability $u$
for $0<u<1$. The alternative $\nu$ always picks it. For fixed
$0<h<1$ set $\sigma_h=(1-h)\rho+h\nu$. The spike and mean law
are unchanged. The [KL bounds](../RatiSLTExamples/ShapeEntropy.lean)
are

$$
 D(\sigma_h\Vert\rho)\le h(1-p),\qquad
 D(\rho\Vert\sigma_h)\le -\log(1-h).
$$

The first bound uses $\int_0^1-\log u\,du=1$ and
[convexity](../RatiSLT/EntropyMixture.lean). The second follows
from the retained fraction $1-h$. These bounds apply at every
sample size to the sum of predictive KL and mean posterior KL.
The regret results above concern varying spike weights. The
fixed-shape mixture here has only been checked for prior and
information guarantees.

Run `lake build RatiSLTExamples.EntropySeparation` to check the
example and `bash tools/check_slt.sh` for the full proof audit.
