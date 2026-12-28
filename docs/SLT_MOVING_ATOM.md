# How a moving prior atom changes the averaged posterior

Suppose a learner gives a distinguished model prior mass $R_t$ and
uses a fixed, unnormalized measure $\mu$ for the alternatives. A
decreasing $R_t$ can still make the distinguished model dominate
on most records. Its size **relative to the concentration volume**
determines which alternatives survive averaging over data.

## The loss threshold

Use the [likelihood assumptions](SLT_CUTOFF.md#likelihood-conditions)
for an information scale $t\to\infty$ and a nonnegative discrepancy
$K$. Assume the simultaneous likelihood tests also hold at powers of
$U_t$ below. This follows for [binary probes](../RatiSLT/ProbeCutoff.lean)
and [finite-alphabet IID observations](../RatiSLT/FiniteCutoff.lean).
All prior measures are restricted to the measurable parameter region
$S$, with $\mu(S)<\infty$. Suppose $\lambda>0$ and

$$
\mu\{K\le z\}\asymp z^\lambda(-\log z)^{m-1}
\quad\text{as }z\downarrow0.
$$

Put $L_{\lambda,m}(t)=t^{-\lambda}(\log t)^{m-1}$ and define

$$
U_t=\frac{R_t}{L_{\lambda,m}(t)},\qquad
h_t=\frac{\log U_t}{t},\qquad J_t=\frac{1}{h_t}.
$$

The [moving cutoff](../RatiSLT/MovingWindow.lean) requires
$U_t\to\infty$ and $h_t\to0$. These conditions allow $R_t$ to shrink,
stay fixed or grow. They exclude the case where the ratio $U_t$
stays bounded and the case of atom mass growing at a positive
exponential rate in $t$. For the binary discount experiment a
[uniform Gaussian approximation](SLT_MOVING_ODDS.md) also covers
bounded and oscillating $U_t$.
A [joint simulation theorem](SLT_RECORD_SHARES.md#a-general-simulation-theorem)
also describes the records and posterior draws contributing to a cost.

For likelihood ratios $F_t(w)$ relative to the distinguished model,
the posterior alternative density with respect to $\mu$ is
$F_t(w)/(R_t+\int F_t\,d\mu)$. Write

$$
q_t(w)=\mathbb E\left[\frac{R_t F_t(w)}{R_t+\int F_t\,d\mu}\right].
$$

The expectation is over data. For a nonnegative cost $g$ vanishing
at the atom, let $\nu=g\mu$. Suppose $\nu(S)<\infty$,
$g\le B K^p$ for some $p\ge0$, and

$$
\nu\{K\le z\}\sim C_g z^{\lambda+p}(-\log z)^{m-1},\qquad C_g>0.
$$

Then [`Window.cutoff_l1`](../RatiSLT/MovingCutoff.lean) proves

$$
\int \left|q_t-\mathbf 1_{\{K\le h_t\}}\right|\,d\nu
=o\!\left(L_{\lambda+p,m}(J_t)\right).
$$

In particular $\mathbb E\Pi_t[g]\sim C_g L_{\lambda+p,m}(J_t)/R_t$.
The absolute error in replacing $R_t\mathbb E\Pi_t[g\mathbf 1_A]$
by $\nu(A\cap\{K\le h_t\})$ is bounded by the same integral for every
measurable $A$, including choices of $A$ varying with $t$.

## Sampling data and then drawing from the posterior

Suppose the original volume has leading constant $C_0>0$. The
[power formulas](../RatiSLT/MovingPowers.lean) require only a finite
prior moment of order $p\ge0$ in addition to the ordinary volume law.
Assign zero cost to the atom even when $p=0$, so that power zero
counts draws from the alternative model.

$$
\mathbb E\Pi_t[K^p;\mathrm{alternative}]
\sim\frac{C_0}{R_t}\frac{\lambda}{\lambda+p}
       h_t^{\lambda+p}(-\log h_t)^{m-1}.
$$

Condition the resulting draw on the alternative. For $0<x\le1$ the
conditional probability of $K/h_t\le x$ tends to $x^\lambda$.
The conditional moments tend to $\lambda/(\lambda+p)$ for the
orders above. This sampling scheme weights records by the posterior
probability of the alternative. Conditioning separately on each
record gives a different distribution.

The [finite-alphabet theorems](../RatiSLT/MovingFinite.lean) use the
product posterior with prior $R_n\delta_{w_0}+\mu$, $t=n$ and
$K(w)=\mathbb E_Q\log(p_{w_0}/p_w)$. The
[usual reference and support conditions](SLT_CUTOFF.md#finite-alphabet-iid-data)
apply. For compact realizable families with continuous sampling
probabilities and common support, `compact_moving_power` takes the
volume law and the two growth conditions on $U_n$ directly.

## Three ways the threshold can move

| Atom mass | Leading threshold $h_t$ |
| --- | --- |
| Fixed positive $R$ | $\lambda\log(t)/t$ |
| $t^{-b}$ with $0<b<\lambda$ | $(\lambda-b)\log(t)/t$ |
| $L_{\lambda,m}(t)(\log t)^a$ with $a>0$ | $a\log\log(t)/t$ |

The third line shows where simply substituting a new weight in the
[fixed-atom formula](SLT_CUTOFF.md) can give the wrong order.
For another example, $L_{\lambda,m}(t)\exp(t^\beta)$ with
$0<\beta<1$ gives $h_t=t^{\beta-1}$. Here $-\log h_t$ brings a factor
of $1-\beta$ into the logarithmic term of the mean.

## Why the proof works

Evaluating the original volume scale at $J_t$ in place of $t$ changes
it by less than any positive power of $U_t$. This lets the proof
compare likelihoods with powers of $U_t$ even if that ratio diverges
very slowly.

* [Inside the threshold](../RatiSLT/MovingInterior.lean), on every
  region $K\le a h_t$ with $0<a<1$, $q_t$ tends uniformly to one.
  The likelihood moment just above one controls the numerator.
* [Just outside](../RatiSLT/MovingExterior.lean), likelihood tests and
  a moment just below one control the records on a fixed shell.
* [Farther away](../RatiSLT/MovingTail.lean), the likelihood is either
  exponentially small or the random envelope is large. In the latter
  case retain the posterior denominator. Integrating its normalized
  kernel costs at most $R_t$, which allows unbounded costs under the
  stated prior moment condition.

Finally the volume law controls the shrinking gap between the inner
and outer thresholds. Run `lake build RatiSLT.MovingFinite` to check
the general theorem and the IID application.
