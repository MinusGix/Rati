# A price threshold from cost-weighted volume

Consider the [two-action problem](SLT_ENDPOINT_POSTERIOR.md) with
costs $a(w)$ and $c_n b(w)$, where $c_n\to\infty$ and the costly
action is free exactly at $x$. Fix a prior $\pi$ with atom
$p=\pi(\{x\})>0$. Write $R_n$ for the integrated regret of the
posterior optimal action against the optimum at the true state.

Suppose the data resolve a nonnegative discrepancy $K$ at scale
$1/T_n$, where $T_n\to\infty$. Use the **cost-weighted** volume

$$
V(r)=\int_{\{K\le r\}} b(w)\,d\pi(w)
=\Theta\bigl(r^\lambda(-\log r)^{m-1}\bigr),\qquad \lambda>0.
$$

This is the SLT library's `HasLLCExponentsOn` for
[`weightedPrior`](../RatiSLT/Decision.lean). The atom itself
contributes zero. The units of $K$ matter. For a signal
displacement the information often grows like $T_n^2$.

Under the experiment conditions below, define

$$
s_n=c_n T_n^{-\lambda}(\log T_n)^{m-1}.
$$

[`WeightedPrice`](../RatiSLT/WeightedPrice.lean) proves all three conclusions.

| Condition | Integrated regret |
| --- | --- |
| $s_n\to0$ | Exactly when $R_n\to0$ |
| $s_n\to\infty$ | Exactly when $R_n\to p\,a(x)$ |
| $s_n$ stays between two positive constants | Eventually $d\le R_n\le p\,a(x)-d$ for some $d>0$ |

For $0<p<1$, $p\,a(x)$ is this prior's limiting no-data regret.
The intermediate case requires no limiting distribution and gives
no specific limiting fraction. The logarithmic factor can decide
which regime occurs at a critical power of the sample size.

[A confidence constraint](SLT_CONFIDENCE.md) enlarges the relevant
radius. For sign records a miss tolerance $e^{-U_n}$ replaces
$T_n$ by $T_n/\sqrt{U_n}$, and a strictly positive endpoint mass
is no longer necessary for the learning criterion.

[The optimal rate below threshold](SLT_REGRET_CORRECTION.md)
is $s_n(\log(1/s_n))^{\lambda/2}$ up to constant factors when
the confidence bounds apply and the moving boundary contributes
negligibly.

## What the experiment must supply

Let $P_{n,w}$ be finite observation laws. Both the alphabets
and the laws may change with $n$. [`EndpointScale`](../RatiSLT/EndpointScale.lean)
asks for two properties of the measurable discrepancy $K\ge0$.

1. For every $\varepsilon>0$ there is a constant $c>0$ such
   that eventually $K(w)\le 1/(cT_n)$ implies
   $\mathrm{TV}(P_{n,x},P_{n,w})\le\varepsilon$.
2. For every $c>0$, eventually there is a positive weight $f_n$
   on records with $E_{n,x}f_n=1$, both $E_{n,x}f_n^2$ and
   $E_{n,x}(1/f_n)$ bounded by a constant depending on $c$,
   and $E_{n,w}f_n\le\exp(-cT_n K(w))$ for all $w$.

The second condition is a change of data law toward records
favoring the endpoint. The weight may depend on the desired
strength $c$. A single strength would give an upper quantile
bound, but would leave the converse at full risk open.

## Why the posterior has this scale

Let $Y_n=E_\pi[b(w)\mid\text{record}]$ and sample at $x$.
[`WeightedPrediction`](../RatiSLT/WeightedPrediction.lean) gives
two finite inequalities. For a set $A$ within total variation
$\varepsilon$ of the truth and $t\ge0$,

$$
\left(\int_A b\,d\pi\right)
\left(P_{n,x}(Y_n\le t)-\varepsilon\right)\le t,\qquad
p\,E_{n,x}[Y_n f_n]\le\int E_{n,w}f_n\, b(w)\,d\pi(w).
$$

The first inequality with $A=\{K\le 1/(cT_n)\}$ controls the
lower tail. The second is bounded by a Laplace integral.
[Rescaling](../RatiSLT/RescaledVolumes.lean) makes this integral
smaller than any specified positive multiple of $V(1/T_n)$
by taking $c$ large enough first.

The [two moment bounds](../Rati/Learning/TiltedChance.lean) on $f_n$ then give
[posterior quantile bounds](../RatiSLT/EndpointQuantiles.lean).

* With arbitrarily high probability, $Y_n$ lies between positive
  constant multiples of $V(1/T_n)$ for all sufficiently large
  sample sizes, with the probability evaluated separately at each size.
* For **every** $u>0$, the probability of $Y_n\le u V(1/T_n)$
  stays bounded away from zero.

The second fact rules out complete loss of value at bounded
$s_n$. [Clip the priced cost](../Rati/Learning/ClippedScale.lean)
at $a(x)$ and use $R_n=p E_{n,x}\min(a(x),c_nY_n)+o(1)$.
The proof does not replace this clipped expectation by a
function of the raw posterior cost averaged over records.

[Prediction from retained signs](SLT_PREDICTION_VOLUME.md) verifies
both experiment conditions even with variable record lengths.
