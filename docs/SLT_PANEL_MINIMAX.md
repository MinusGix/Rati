# How much error remains when a decision cannot be learned?

With fresh panels, the [moment criterion](SLT_BATCH_MOMENTS.md)
determines when consistent learning is possible. In the regime where
record length limits learning, we can also compute the exact limiting
minimax squared error.

## Why the second action can be worth zero for one decision

Suppose the mean signal can be estimated consistently and eventually
everyone supplies at most two actions. The limiting minimax squared
error for the **third moment** is exactly $1/16$. The conclusion
includes schedules alternating between one and two actions.

For an upper bound, $|x^3-3x/4|\le 1/4$ throughout $[-1,1]$. Estimate
three quarters of the mean. In the limit even the largest bias costs
at most $1/16$ in squared loss. For the reverse inequality, consider the
following two signal distributions.

| Population | Mass $1/3$ at | Mass $2/3$ at | Mean | Second moment | Third moment |
| --- | --- | --- | --- | --- | --- |
| First | $-1$ | $1/2$ | $0$ | $1/2$ | $-1/4$ |
| Second | $1$ | $-1/2$ | $0$ | $1/2$ | $1/4$ |

Their first two moments agree. Guessing the midpoint leaves the
squared error $1/16$. In the two-action design [even these exact
populations can be distinguished](SLT_POPULATION_LISTS.md) with
enough people. The lower bound comes from fixed **priors near** the
two populations. They give nearly identical predictions while keeping
their third moments apart. [ThirdRisk](../RatiSLTExamples/ThirdRisk.lean)
proves that this bound and the upper bound coincide.

## The general formula

Let $g$ be any continuous real function of a population on $[-1,1]$.
For a positive integer $k$, set

$$
  R_k(g) = \tfrac12\max_{\mu,\nu}
    \big\{|g(\mu)-g(\nu)| : M_j(\mu)=M_j(\nu)
        \text{ for } 0\le j<k\big\}.
$$

[DecisionRadius](../RatiSLT/DecisionRadius.lean) proves the maximum
is attained. This radius measures the largest remaining uncertainty in
the decision after seeing the first $k-1$ moments exactly.

At each stage take the infimum over rules using the current panel,
with the worst case taken over all populations. Suppose the mismatch
vanishes through positive values and every positive order $j<k$ is
available. This means $m_i\ge j$ eventually and
$N_i\min(1,m_i d_i^2)^j\to\infty$. If $m_i<k$ eventually, then

$$
  \lim_{i\to\infty}\inf_f\sup_\mu
    \mathbb E_\mu\!\left[(f(Y_i)-g(\mu))^2\right] = R_k(g)^2 .
$$

If $m_i<k$ only infinitely often, replace the limit with a limit
superior. [PanelMinimax](../RatiSLT/PanelMinimax.lean) proves both
claims. The full limit statement covers a fixed record length
$k-1$ with enough people. This particular formula requires a shortage
of repeated actions. It does not compute the risk at an arbitrary
finite information budget.

### Why noisy moments suffice

[ScalarEstimation](../Rati/Learning/ScalarEstimation.lean) works on a
general compact parameter space. A finite selection of estimable tests
suffices to bound the residual range to any accuracy strictly above
the exact maximum width. Estimate them and retain the parameters whose
test results are within tolerance. Report the midpoint of the smallest
and largest compatible decisions. Give a bounded default answer if
there are no candidates. The error on a good estimate is at most half
the width up to arbitrarily small slack. The remaining contribution to
squared error tends to zero uniformly.

### Why a fixed prior suffices for the lower bound

Choose a pair attaining the radius. For any level below $R_k(g)^2$,
the [translation construction](SLT_PANEL_POSTERIOR.md#why-diffuse-priors-can-be-harder)
yields a fixed atomless prior whose Bayes risk exceeds that level on
all sufficiently late short stages. In particular `diffuse_limsup`
shows that the supremum over fixed atomless priors of the limit
superior of posterior risk is the same $R_k(g)^2$. Each prior stays
fixed as the sample size grows.

Run `lake build RatiSLTExamples.ThirdRisk` to check the example
together with the minimax theorem.
