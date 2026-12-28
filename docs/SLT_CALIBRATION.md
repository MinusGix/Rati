# Learning the wrong reward with increasing confidence

The [vanishing mismatch experiment](SLT_VANISHING.md) gives the learner
the demonstrator's schedule. What if the learner knows the demonstrator is
approaching the task discount but gets the speed wrong?

Take a fresh batch of $n$ independent actions. The demonstrator uses discount
$1/2-n^{-\alpha}/4$ throughout the batch, with $0<\alpha<1/2$. For a fixed
reward coefficient $0<|x|<1$, each action has log odds $2n^{-\alpha}x$.
There is enough information to learn $x$ when the schedule is known.

The learner assumes a multiplier $n^{-\beta}$ with $\beta\ge 0$. The
**direct** model uses log odds $2n^{-\beta}u$. The **latent** model uses
$2n^{-\beta}uy$ with one shared bias $y$. Both give $u$ a uniform prior
on $[-1,1]$, and the latent model gives $y$ an independent uniform prior
on the same interval. Both compare the posterior mean of the deployment
cost $u^2$ with the price of a safe action.

## Two switches on the same observations

Set $x=1/2$ and choose a safe price near $0.341$. Hold the price and the
action record fixed while changing the assumed exponent.

| Assumption | Direct cost | Latent cost | Direct action | Latent action |
| --- | ---: | ---: | --- | --- |
| $\beta=\alpha$ | $0.250$ | $0.541$ | Deploy | Safe |
| $\beta=1-\alpha$ | $0.344$ | $0.337$ | Safe | Deploy |

The decimals illustrate the limiting costs. For an exact price take the
midpoint of the two costs in the second row. The
[reversal theorem](../RatiSLTExamples/TiltOrder.lean) proves that all
four strict comparisons hold simultaneously with probability tending to
one. The true deployment cost is $1/4$ in both rows.

## Five limits

The [classification](../RatiSLTExamples/Miscalibration.lean) gives
convergence in mean absolute deviation over the actual records. It also
gives convergence in probability for every realization of the experiments,
with arbitrary dependence between batches.

| Assumed exponent | Direct cost | Latent cost | Explanation |
| --- | ---: | ---: | --- |
| $\beta<\alpha$ | $0$ | $0$ | Learner attributes small action preferences to a small signal |
| $\beta=\alpha$ | $x^2$ | $G(x)$ | Both recover the signal |
| $\alpha<\beta<1-\alpha$ | $1$ | $1$ | The fit reaches the boundary |
| $\beta=1-\alpha$ | $D(x)$ | $L(x)$ | A finite exponential tilt survives |
| $\beta>1-\alpha$ | $1/3$ | $1/3$ | Both return to the prior |

The direct posterior's mean squared error about the true $x$ tends to
zero [exactly when $\beta=\alpha$](../RatiSLTExamples/CalibrationPowers.lean).
The table itself reports posterior means of $u^2$, which do not
distinguish opposite signs. At $x=0$ the action law is fair for every
$\alpha$ and the previous [zero-signal thresholds](SLT_VANISHING.md)
apply with the learner's exponent $\beta$.

### Why can the fit saturate when information vanishes?

Write $a_i\in\{-1,1\}$ for the actions. The learner's weighted sign
statistic $S_n=n^{-\beta}\sum_i a_i$ has

$$
\mathbb E_x S_n=n^{1-\beta}\tanh(n^{-\alpha}x)
  \sim x n^{1-\alpha-\beta},\qquad
\operatorname{Var}_x S_n\le B_n=n^{1-2\beta}.
$$

Here $B_n$ measures the curvature scale in the learner's log likelihood.
The linear term can dominate this curvature. If $\alpha=1/4$ and
$\beta=2/3$, then $B_n=n^{-1/3}$ tends to zero while the mean statistic
grows in magnitude like $|x|n^{1/12}$. The direct posterior concentrates
at the endpoint in the direction of $x$.

In the entire saturation regime the conditional mean squared error of a
posterior draw **about that endpoint** has order
$\Theta_P(n^{-2(1-\alpha-\beta)})$. The frequentist mean has the same
order. In the example it is $n^{-1/6}$ even though the endpoint is wrong.

### Why does the ordering reverse?

Given a learned product $z=uy$, independent uniform coordinates give
conditional second moment

$$
G(z)=\int_0^1(z^2)^t\,dt
     =\frac{1-z^2}{-2\log|z|}
\quad (0<|z|<1),\qquad G(0)=0,\quad G(\pm1)=1.
$$

For any continuous likelihood of the product, the posterior mean of
$u^2$ is **exactly** the posterior mean of $G(uy)$. The
[integral identity](../RatiSLT/ProductDecision.lean) avoids conditioning
on individual null sets. Since $z^2<G(z)<1$ on the nonzero interior,
learning the correct signal gives the latent model a higher limiting cost.

At $\beta=1-\alpha$, both $B_n$ and the variance vanish while the mean
statistic tends to $x$. For expectations under the uniform priors define

$$
D(x)=\frac{\mathbb E[u^2 e^{xu}]}{\mathbb E[e^{xu}]},
\qquad
L(x)=\frac{\mathbb E[u^2 e^{xuy}]}{\mathbb E[e^{xuy}]}.
$$

The [direct second moment](../RatiSLT/SymmetricTilt.lean) increases
strictly with the absolute tilt. The latent value averages $D(xy)$ over
$y$ with weights proportional to its evidence $\mathbb E_u[e^{xuy}]$.
Consequently $1/3<L(x)<D(x)<1$ for every $x\ne0$.

## A criterion for arbitrary independent action laws

These proofs also give a way to assess schedule errors beyond power laws.
In any finite row let $2v_i$ be the actual log odds, and let $2d_i u$ be
the direct model, $|d_i|\le1$. The $v_i$ are arbitrary real numbers.
Set

$$
B=\sum_i d_i^2,\qquad m=\sum_i d_i\tanh(v_i),
\qquad R(t)=t+\sum_i d_i\tanh(d_i t).
$$

To compute a deterministic comparison, solve $R(t)=m$ on $[-1,1]$,
clipping to the nearer endpoint if $m$ is out of range. Call the result
$w$ and put

$$
p=\sqrt{1+B}+(|m|-R(1))_+,\qquad
r(a)=\left(|w-a|+1/p\right)^2.
$$

The extra $t$ in $R(t)$ regularizes the comparison even at $B=0$. The
posterior itself still uses the original likelihood and uniform prior.
For any target $a$, even one changing with the row, the [posterior
squared error](../RatiSLT/CalibrationRisk.lean) has order $\Theta_P(r(a))$.
Its expectation lies between universal positive multiples of $r(a)$
for every finite design.

For a fixed interior target $|a|<1$, the [exact consistency
criterion](../RatiSLT/CalibrationLimits.lean) is

$$
B\longrightarrow\infty,\qquad
\frac{\sum_i d_i(\tanh v_i-\tanh(d_i a))}{1+B}\longrightarrow0.
$$

For endpoints use $w\to a$ and $p\to\infty$ directly. Excess drift
can supply precision there. The criterion allows errors that cancel
after projection onto the assumed design.

Two general results transfer this analysis to other parameterizations.

* If $r(a)\to0$, any finite prior giving mass to every signal neighborhood
  of $a$ learns every bounded cost locally determined by that signal
  [at $a$](../RatiSLT/CalibrationTransfer.lean). The formal statement
  uses signals in $[-1,1]$ and costs in $[0,1]$.
* If $B\to0$ and $m\to z$, every such bounded cost converges in mean
  absolute deviation to its expectation under the [prior tilted by
  $e^{z f}$](../RatiSLT/CalibrationTilt.lean), with $f$ the model's
  signal. This case only needs positive finite prior mass and measurability.

The observations within a row are independent throughout, given the
true exponent. [An unknown decay speed](SLT_UNKNOWN_SPEED.md) asks
what *any* learner can recover without seeing that exponent.
