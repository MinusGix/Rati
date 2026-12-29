# When the signal settles but the reward decision keeps changing

Consider the [critical schedule](SLT_VANISHING.md) $d_j=j^{-1/2}$
with true signal $u=1/2$. The learner models $v=xy$, where the
reward $x$ has equal prior mass at $1/2$ and $1$, and the amplitude
$y$ is independent and uniform on $[-1,1]$. The true signal is an
endpoint of the first reward's feasible interval. It is an interior
point for the second.

Let $Q_i$ be the direct posterior on $v$ under a uniform prior and
write $p_i=Q_i([-1/2,1/2])$. For **every finite history**, the
posterior expected square reward in the latent model is

$$
C_i=\frac{1+p_i/2}{1+2p_i}.
$$

[`half_cost` and `critical_edges`](../RatiSLTExamples/EdgeDecisions.lean)
show that almost surely every value in $[1/2,1]$ is a subsequential
limit of $C_i$. At a safe price $3/4$, deployment means $C_i<3/4$,
equivalently $p_i>1/4$. Both strict decisions occur infinitely often.
Deployment has limiting frequency **75%** when each doubling of
[offset Fisher information](SLT_FISHER.md) gets equal weight.

## Does the preferred action itself switch?

Yes. Keep the true signal $u$ positive and strictly below one. Give
reward $-u$ prior odds $a>0$ against reward $1$. With
$p_i=Q_i([-u,u])$, the [exact posterior mean](../RatiSLTExamples/EdgePair.lean)
of the signed reward is

$$
\mathbb E_i[x]=\frac{1-a p_i}{1+a p_i/u}.
$$

Its sign determines the [immediate transfer preference](SLT_SIGNED.md).
For $a\le1$ no record gives a strictly negative preference. For $a>1$
both strict preferences recur infinitely often and the negative one
has limiting Fisher-weighted frequency $1-1/a$. Thus any desired
frequency strictly between zero and one can arise on the same history
by changing only the prior odds. This is a statement about posterior
preferences. The observed actions need not be optimal for either
inferred reward.

## An arbitrary finite prior

Fix a bounded adaptive probe plan and $0<|u|=r<1$. On almost every
history with $\sum d_j^2=\infty$ the following results hold simultaneously
for finite reward priors $\mu$ on $[-1,1]$ with $\mu(|x|>r)>0$.
Keep the independent uniform amplitude assumption. Normalize the
marginal likelihood for each reward by the total direct likelihood.
The [slice identity](../RatiSLT/RadialDensity.lean) gives, for $x\ne0$,

$$
K_i(x)=Q_i([-|x|,|x|])/|x|.
$$

Write $p_i=Q_i([-r,r])$. The [posterior rank law](SLT_POSTERIOR_RANKS.md)
says that $p_i$ has uniform limiting frequencies on $[0,1]$ in
logarithmic Fisher time. The [posterior approximation](../RatiSLT/EdgeApproximation.lean)
replaces $K_i$ by

$$
W_{p_i}(x)=
\begin{cases}
0 & |x|<r,\\
p_i/r & |x|=r,\\
1/|x| & |x|>r.
\end{cases}
$$

After normalization against $\mu$ the error tends to zero uniformly
over measurable payoffs $|g|\le1$. A [density bound away from the
signal](../RatiSLT/FisherDensity.lean) handles rewards arbitrarily
close to zero and atoms at zero. The assumption of positive outer
mass keeps the approximate denominator bounded away from zero.

Let $M,B$ be the integrals of $1/|x|$ over $|x|>r$ and $|x|=r$
respectively, with $B=\mu(|x|=r)/r$. Let $A,D$ be the corresponding
integrals of $g(x)/|x|$. The [payoff response](../RatiSLT/EdgeReport.lean)
is

$$
F_g(p)=\frac{A+pD}{M+pB}.
$$

* The posterior expectation of $g$ converges exactly when $DM=AB$.
  This includes $B=0$. For $B>0$ it means the two conditional payoff
  averages agree after reciprocal weighting.
* For $g(x)=x^2$, the edge average is $r^2$ and the outer average
  strictly exceeds it. With an edge atom, $F_g$ decreases strictly.
  The full interval $[F_g(1),F_g(0)]$ is attained as subsequential
  limits. At price $F_g(p)$ the deployment frequency tends to $1-p$,
  uniformly in $p\in[0,1]$.
  [Ordinary counts](SLT_SIGNAL_COUNTS.md) give a different answer
  at critical decay, including every limiting frequency at each interior price.
* [Two priors on one history](../RatiSLT/RewardEdge.lean) have joint
  limiting costs exactly on the curve obtained by using the same $p$
  in both formulas. [Joint responses](../Rati/Learning/RankResponse.lean)
  and [price frequencies](../Rati/Learning/RankPrices.lean) only require
  a common calibrated rank and vanishing errors.

At $u=0$ the edge formula is singular. The [inverse-mass
criterion](SLT_REWARD_SUPPORT.md) handles that case separately.
The [complete cost classification](SLT_COST_LIMITS.md) also covers priors
with no outer mass and identifies every exceptional signal for a fixed prior.
