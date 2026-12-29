# Same evidence, opposite transfer decisions

Consider a learner inferring a reward $x$ from a demonstrator whose
unobserved discount mismatch has an independent uniform multiplier
$y$. The likelihood of the actions is a positive continuous function
$F$ of $xy$. The [one-step transfer task](SLT_SIGNED.md) has immediate
reward gap $4x$ between its positive and negative actions.

Take two densities relative to the uniform probability on $[-1,1]$,

$$
w_+(x)=1+\frac{x(1-2x^2)}{3},\qquad w_-(x)=w_+(-x).
$$

Each assigns **half its mass to each sign**. For every record, even
the empty record, the [two learners](../RatiSLTExamples/BalancedTransfer.lean)
have the following properties.

| Quantity | Result |
|---|---|
| Evidence for the observed actions | Identical |
| Expected value of any continuous even payoff | Identical to the uniform-prior value |
| Preferred one-step action under $w_+$ | Strictly negative |
| Preferred one-step action under $w_-$ | Strictly positive |

In particular the two learners always agree on posterior squared
reward and on every price comparison using it. An observer who knew
even their full distributions of reward magnitude could not recover
the action preference. This is a disagreement about a transfer task.
At the true reward zero both actions have equal realized value.

## An exact identity

Write $E_D$ for the direct posterior expectation under likelihood
$F(x)$ and $E_L$ for the latent expectation under $F(xy)$, both
with uniform priors. Put $D=E_D[x^2]$, $L=E_L[x^2]$ and let $K$ be
the latent-to-direct Bayes factor. For a continuous function $h$ set

$$
H(u)=\int_0^u (h(x)-h(-x))\,dx .
$$

Then [integration by parts](../RatiSLT/FiberIntegral.lean) gives

$$
2K\,E_L[xh(x)]=H(1)-E_D[H(x)].
$$

The derivative of $x\int_{-1}^1 F(xy)\,dy$ is $F(x)+F(-x)$.
The derivative of $H$ is the difference of the two signed weights.
These two identities give the boundary contribution $H(1)$ and
the correction $E_D[H(x)]$ respectively. For $h(x)=x$ the formula
recovers the [second-moment identity](../RatiSLT/ProductOdds.lean)
$2KL=1-D$.

For $h=w_+$ we get $H(x)=x^2(1-x^2)/3$ and $H(1)=0$. Because the
latent likelihood averaged over $y$ is even, $E_L[w_+]=1$.
Consequently the posterior mean under $w_+$ is strictly negative.
[Reflection](../RatiSLT/PriorReflection.lean) reverses its sign.
The same argument shows why all even payoffs and the evidence stay
fixed when the two densities average to the constant one.

## How fast does the preference vanish?

Use the [bounded predictable probes](SLT_ANYTIME.md) at signal zero.
Let $t=2+\sum d_j^2$ and $Z=\sum d_j\sigma_j/\sqrt t$. The results
below hold almost surely on paths where $t\to\infty$. The same event
works for every fixed prior and payoff satisfying the assumptions.

Let $E_{L,w}$ denote the latent posterior expectation after changing
only the reward prior to a continuous nonnegative density $w$ with
$w(0)>0$. Multiplicative constants in $w$ cancel. Define the imbalance

$$
I(w)=\int_0^1(w(x)-w(-x))\,dx .
$$

[Two different limits](../RatiSLT/ProbePreference.lean) control the
direction of the inferred reward.

* In general, $(\log t) E_{L,w}[x]\to I(w)/w(0)$.
  A nonzero imbalance fixes the eventual direction.
* If $I(w)=0$ and $w$ is differentiable at zero, then
  $\frac{t\log t}{1+Z^2} E_{L,w}[x]\to -w'(0)/w(0)$.
  The minus sign comes from subtracting the contribution near zero.

For the displayed pair, the expected gaps are asymptotic to
$\mp 4(1+Z^2)/(3t\log t)$ respectively. If the derivative also
vanishes, this second limit alone does not give the sign.

### Arbitrarily high orders

For each integer $m\ge0$ take the [balanced density](../RatiSLT/BalancedPrior.lean)

$$
w_m(x)=1+\frac{x^{2m+1}((m+1)-(m+2)x^2)}{m+3}.
$$

The first example is $w_0$. All these densities are strictly
positive, normalized, balanced between signs, and average to
one with their mirrors. With $M_j=E_D[x^{2j}]$, the
[finite-record formula](../RatiSLT/BalancedPreference.lean) is

$$
2K\,E_{L,w_m}[x]=\frac{M_{m+2}-M_{m+1}}{m+3}<0.
$$

Let $N_j(z)=\mathbb E[(z+G)^{2j}]$ for a standard normal $G$.
[Approximating the direct moments](../RatiSLT/EvenNormal.lean)
gives a scale observable from the record,

$$
\frac{t^{m+1}\log t}{N_{m+1}(Z)} E_{L,w_m}[4x]\longrightarrow
-\frac{4}{m+3}.
$$

Thus there are arbitrarily many different decay orders among priors
with identical latent evidence and identical magnitude posteriors.
The [critical example](../RatiSLTExamples/BalancedTransfer.lean)
takes $d_j=1/\sqrt{j}$, so $t$ grows only logarithmically in sample
size.

## Payoffs beyond the sign of reward

Let $g$ be continuous and differentiable at zero. Use
$h(x)=w(x)(g(x)-g(0))/x$ with its continuous extension at zero.
Write $J=H(1)$. Then

$$
\frac{E_{L,w}[g]-g(0)}{L}\longrightarrow\frac{J}{w(0)}.
$$

[This limit](../RatiSLT/FiberLimit.lean) requires only $D\to0$
for a sequence of positive continuous likelihoods. This already
[implies](../RatiSLT/DirectConcentration.lean) $L\to0$. For the
empirical probes $L\log t\to1$, while the leading direct even
moments keep their Gaussian equivalents under every such prior.

If $J=0$ and $h(x)-h(-x)=(2m+2)x^{2m+1}v(x)$ for continuous $v$,
[the next limit](../RatiSLT/FiberCancellation.lean) is

$$
\frac{E_{L,w}[g]-g(0)}{L M_{m+1}}\longrightarrow -\frac{v(0)}{w(0)}
$$

provided $M_{m+2}/M_{m+1}\to0$. The factorization makes $H(x)$
equal to $x^{2m+2}$ times a continuous function taking the value
$v(0)$ at zero. [Concentration after weighting](../RatiSLT/PowerConcentration.lean)
by $x^{2m+2}$ then evaluates that function at zero.
[The moment ratios](../RatiSLT/ProbeMomentRatio.lean) vanish at
every fixed order for bounded probes whenever information grows
and the raw score divided by information tends to zero.
