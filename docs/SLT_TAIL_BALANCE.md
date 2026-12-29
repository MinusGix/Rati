# When does learning the magnitude settle the sign?

In the [latent discount model](SLT_VANISHING.md), actions reveal
the product $xy$ of reward and an unknown shared amplitude. Give
$y$ its uniform prior on $[-1,1]$. Let $\mu$ be any finite reward
prior with positive mass on $[-1,1]$, and restrict it to that interval
throughout. Write $R>0$ for the largest supported magnitude.

Suppose the posterior mean of $x^2$ tends to $R^2$. Look at the
positive fraction in progressively thinner prior tails,

$$
 q(t)=\frac{\mu\{x>t\}}{\mu\{|x|>t\}},\quad 0\le t<R,
 \qquad \ell=\liminf_{t\uparrow R}q(t),\quad h=\limsup_{t\uparrow R}q(t).
$$

If $q(t)\to p$, then for every continuous payoff $g$,

$$
 \mathbb E_n[g(x)]\longrightarrow p\,g(R)+(1-p)g(-R).
$$

For example, suppose the two tails have a constant mass ratio of
three to one. The limiting expected reward is $R/2$. The limiting
expected squared reward is $R^2$. At a guaranteed payoff strictly
below $R/2$ the learner eventually prefers the immediate reward.
An exact tie requires more information.

## If the tail share oscillates

For **any single history of bounded adaptive probes** on which the
square cost tends to $R^2$, there are $\ell\le a\le b\le h$ such
that the exact set of weak posterior limits is

$$
 \{s\,\delta_R+(1-s)\,\delta_{-R}:a\le s\le b\}.
$$

Each mixture is realized along a common subsequence for all continuous
tests. A continuous report settles precisely when $a=b$ or
$g(R)=g(-R)$. In particular the limiting signed means fill
$[(2a-1)R,(2b-1)R]$. The [small-step theorem](SLT_TRACKING.md)
is what rules out gaps between two recurrent means.

The prior bounds $\ell,h$ and the actual path endpoints $a,b$ have
different roles. The bounds enclose every history satisfying the
square-cost hypothesis. Equality requires an argument about how
the experiment visits the tails. A [diffuse prior](SLT_ENDPOINTS.md)
can realize the entire unit interval even at a fixed true signal.
[An arbitrarily small monotone drift](SLT_DRIFT.md) realizes both
bounds for every prior under the fair-action growth condition.

## A finite-sample certificate

Write $F(v)>0$ for the continuous likelihood of the signal and
$D(x)=\int_{-1}^1 F(xy)\,dy$ for the marginalized likelihood.
Let $Q$ denote the posterior mean of $x^2$. Fix $0\le t<R$.
Suppose a bounded payoff takes values in $[d,e]$ and **every**
prior conditional mean on $\{|x|>s\}$ for $t\le s<R$ is in $[l,u]$.
Then its posterior mean is in $[l-\Delta,u+\Delta]$, where

$$
 \Delta=(e-d)\,\frac{R^2-Q}{R^2-t^2}.
$$

For the sign indicator the prior means are exactly $q(s)$. If
$R=1$, $Q=0.9981$ and every tail beyond $0.9$ has positive share
between $0.73$ and $0.77$, the posterior positive probability lies
between $0.72$ and $0.78$.

The key identity is

$$
 \int_{|x|>t}g(x)|x|D(x)\,d\mu(x)
 =\int_{-1}^1 F(v)
    \left(\int_{|x|>\max(t,|v|)}g(x)\,d\mu(x)\right)dv.
$$

This turns the reweighted posterior into a positive mixture of prior
tails. The factor $|x|$ cancels the Jacobian of the amplitude change
of variables. For $|x|\le R$ the inequality
$R(x^2-t^2)\le(R^2-t^2)|x|\mathbf{1}_{|x|>t}$ controls the mass lost
by reweighting. It gives the certificate above, even for atomic priors.

## When the true signal drifts

The learner fits one fixed signal. The actual action log odds at step
$i$ may instead be $2d_i v_i$, where both $d_i$ and $v_i$ can depend
on earlier actions. For bounded probes $|d_i|\le1$, almost surely
the preceding conclusions apply whenever

$$
 B_n=\sum_{i<n}d_i^2\longrightarrow\infty,\qquad
 \frac{1}{B_n}\sum_{i<n}d_i^2 |v_i-u|\longrightarrow0,
 \qquad R\le |u|\le 1.
$$

The score fluctuation is sublinear in $B_n$. The remaining drift
is bounded by the weighted deviation because $\tanh$ is
1-Lipschitz. The fitted product approaches its closest feasible
value and the posterior square cost approaches $R^2$. The limiting
signal $u$ may depend on the path. Convergence of $v_i$ suffices,
and arbitrary values at times when $d_i=0$ have no effect.

## Lean results

| Question | Source |
| --- | --- |
| Why a mixture of prior tails? | [TailMixture](../RatiSLT/TailMixture.lean) |
| How large can the finite error be? | [TailError](../RatiSLT/TailError.lean) |
| What passes from tail limits to posterior limits? | [TailLimits](../RatiSLT/TailLimits.lean), [TailBalance](../RatiSLT/TailBalance.lean) |
| Which mixtures are possible? | [TailRange](../RatiSLT/TailRange.lean), [EndpointRange](../RatiSLT/EndpointRange.lean) |
| Which adaptive histories satisfy the hypotheses? | [MovingSignal](../RatiSLT/MovingSignal.lean), [MovingEndpoints](../RatiSLT/MovingEndpoints.lean) |
