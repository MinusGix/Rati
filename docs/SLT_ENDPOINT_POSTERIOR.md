# Read integrated regret from one data law

Take a fixed prior $\pi$ on a compact parameter space. Two actions
cost $a(w)$ and $c_n b(w)$, where $a,b$ are continuous and
nonnegative, $b$ vanishes only at $x$, $a(x)>0$, and $c_n\to\infty$.
Let $p=\pi(\{x\})$. Allow **any sequence of finite experiments**
with measurable data probabilities $P_{n,w}(y)$.

Given a record $y$, compute the posterior using the whole prior.
Let $Z_n(y)=c_n E_\pi[b(w)\mid y]$. To evaluate the result,
draw records from $P_{n,x}$ alone. The integrated regret of
the posterior optimal action relative to the statewise optimum is

$$
R_n(\pi)=p\,E_{n,x}\min\{a(x),Z_n\}+o(1).
$$

[`endpoint_approximation`](../RatiSLT/EndpointApproximation.lean)
gives an additive error uniform in the experiments for each fixed
prior. It does not give a relative error when regret tends to zero.

* If $p=0$, regret vanishes even if the experiments reveal nothing.
* If $p>0$, [regret vanishes](../RatiSLT/CostlyPosterior.lean)
  exactly when $Z_n\to0$ in probability under $P_{n,x}$.
* If $0<p<1$, the [same prior's no-data regret](../RatiSLT/OwnBaseline.lean)
  tends to $p\,a(x)$. The fraction of that regret remaining tends
  to one exactly when $P_{n,x}(Z_n\le a(x)-\varepsilon)\to0$
  for every $\varepsilon>0$.
* If $p=1$, the learner already knows the state.

For [sign prediction](../RatiSLTExamples/PosteriorPrediction.lean),
$x$ is the population concentrated at $+1$ and $a(x)=4$.
When the [all-priors criterion](SLT_FIXED_PRICE_PRIORS.md)
fails, choose any $0<p<1$. There is [one prior with that
mass](../RatiSLTExamples/OwnPriceRisk.lean) whose regret approaches
the **entire** no-data regret of that prior along a subsequence.

## Why clipping appears

Suppress $n$. Always taking the safe action incurs regret
$F(c)=\int(a-cb)_+\,d\pi$. For each record let $q_y$ be its
predictive mass, $t_y=pP_x(y)$ the part from the atom, and
$A_y=\int a(w)P_w(y)\,d\pi$. [Posterior optimization](../RatiSLT/PosteriorAdvantage.lean)
saves exactly $\sum_y(A_y-q_y Z_y)_+$ over the safe action.

Choose $M\ge\sup a$. Replacing each saving by
$t_y(a(x)-Z_y)_+$ gives zero error if $Z_y\ge M$, and
[error at most](../RatiSLT/EndpointAdvantage.lean) $M(q_y-t_y)$
otherwise. In the latter case use $q_y Z_y/r\le q_y M/r$.
Writing $U(s)=\int(M-sb)_+\,d\pi$ gives the
[finite bound](../RatiSLT/ClippedEndpoint.lean) for every $r>0$ and $c\ge0$,

$$
\left|R(\pi)-pE_x\min\{a(x),Z\}\right|
\le |F(c)-p\,a(x)|+U(c/r)-pM+M/r .
$$

Take $r=\sqrt c$ and use dominated convergence. Clipping keeps
the influence of rare, expensive records bounded even when the
unclipped posterior cost has no usable expectation limit.

For experiments admitting a quantitative change of sampling law,
[weighted volume exponents](SLT_WEIGHTED_PRICE.md) determine
when the clipped expectation reaches either extreme.
