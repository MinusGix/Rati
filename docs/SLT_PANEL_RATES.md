# How accurately can we decide from a finite history?

Suppose people arrive in independent panels. A person in panel
$i$ has a hidden signal drawn from an unknown population $\mu$
and supplies one record $a$, possibly containing many actions.
Write $p_{i,\mu}(a)$ for its probability after averaging over
the signal. Let $N_i$ be the number of people in that panel.

For a continuous population average $g(\mu)$, the following
optimization determines the best possible worst-case squared
error within a factor of **four**, at every sample size.

1. Choose two populations $\mu,\nu$.
2. Keep the pair if the sum below, called triangular discrimination
   summed over people, is at most one. A zero over zero contributes zero.
3. Maximize $g(\mu)-g(\nu)$ over the remaining pairs. Call the result
   $\omega_n(g)$. The maximum is attained.

$$
D_n(\mu,\nu)=\sum_{i<n}N_i\sum_a
  \frac{(p_{i,\mu}(a)-p_{i,\nu}(a))^2}{p_{i,\mu}(a)+p_{i,\nu}(a)}.
$$

For example, $g$ can be a moment, the expected reward of a policy,
or a difference of two expected rewards. For one sign per person
the two probabilities are $(1\pm\int\tanh(d_i x)\,d\mu(x))/2$.
With longer records, use the probability of the **whole record**.
Actions of one individual are dependent after mixing over the signal.

For [moments under power-law mismatch](SLT_MOMENT_RATES.md), the
optimization gives explicit rates even with growing panel sizes.

[The retained-panel theorem](../RatiSLT/PooledModulus.lean) gives

$$
\frac{\omega_n(g)^2}{8}
 \le \inf_{\widehat g}\sup_\mu
  \mathbb E_\mu[(\widehat g-g(\mu))^2]
 \le\frac{\omega_n(g)^2}{2}.
$$

Each $N_i$, mismatch, and record length is arbitrary. No limit
or power law is required. The optimization needs only single-person
probabilities. It can still involve an infinite-dimensional pair
of populations.

For [a menu of actions](SLT_MENU_RATES.md), the largest modulus
of a payoff difference between essential actions determines
the order of worst prior regret.

## What this means for a posterior

Put equal prior mass on the maximizing pair. Every estimator,
including the posterior mean, has integrated squared error at least
$\omega_n(g)^2/8$ under this prior. The posterior mean under **every**
prior has integrated squared error at most $\omega_n(g)^2/2$.
Thus one two-point prior witnesses at least one quarter of the
worst Bayes risk. The pair may change with $n$. A question about
[one prior held fixed forever](SLT_POOLED_PRIOR.md) has different
quantifiers. See [PanelRisk](../RatiSLT/PanelRisk.lean).

## Why two populations suffice for a lower bound

[Triangular discrimination is subadditive](../Rati/Learning/TriangularLaw.lean)
under independent products. The proof handles zero probabilities.
For two factors the [pointwise inequality](../Rati/Math/TriangularProduct.lean)
includes signed terms whose sums vanish by normalization. Iterate it
over the factors to bound discrimination of the complete data laws
by $D_n$. For two laws $P,Q$ and two answers $a,b$, completing
the square gives the lower bound
$(2-D(P,Q))(a-b)^2/8$ for equally weighted squared error.
This part works for arbitrary continuous scalar answers.

## Why a sum of individual scores suffices

The upper bound uses convexity. Write $u_{ia}=N_i p_{i,\mu}(a)$
for expected counts. If the target and each probability are
affine under mixtures, the feasible pairs $(u,g)$ form a compact
convex set. For any two pairs write $D$ for the triangular
discrimination of the two count vectors. Blend them symmetrically
so their difference shrinks by $4/(4+D)$. Discrimination scales
quadratically, so the new pair has discrimination at most one.
Rearranging gives

$$
g(\mu)-g(\nu)\le \omega_n+\frac{\omega_n}{4}D_n(\mu,\nu).
$$

[The exact minimax duality](../Rati/Math/TriangularDual.lean)
turns this inequality into a constant $c$ and scores $s_{ia}\in[-1,1]$
such that, for every population,

$$
\left|g(\mu)-c-\frac{\omega_n}{2}\sum_{ia}u_{ia}s_{ia}\right|
+\frac{\omega_n}{4}\sum_{ia}u_{ia}s_{ia}^2 \le \frac{\omega_n}{2}.
$$

Replace expected counts by the observed counts in the first term.
The second term controls the estimator's variance, by independence
across people. [PanelEstimator](../Rati/Learning/PanelEstimator.lean)
combines both bounds and proves that the resulting estimator is
within a factor of four of minimax squared risk. The proof is
existential and supplies no numerical optimization routine.

The same argument works for any compact model with continuous
affine probabilities and a continuous affine target. For a general
nonlinear target the lower bound still holds. Applying the upper
bound to its ingredients requires a separate argument.
