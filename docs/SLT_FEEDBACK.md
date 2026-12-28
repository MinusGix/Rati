# When the next demonstration depends on earlier actions

Take a demonstrator at the correct discount and observe one action. In the
[shaping model](SLT_IRRATIONALITY.md) it is a fair coin at every reward.

* After one outcome, request $n$ demonstrations with mismatch multiplier
  $n^{-1/4}$.
* After the other, keep the discount matched.

Every multiplier tends to zero, even along the most informative records.
The expected sum of squared multipliers is $\sqrt n/2$. Yet on half the
records the learner keeps the entire prior, however long the experiment
runs. At zero reward, the posterior mean of $x^2$ averaged over the data
tends to **$1/6$**. The informative branch learns and the other branch
keeps the prior mean $1/3$. This applies both to a known mismatch and to an
unknown shared amplitude with a uniform square prior.
[The example](../RatiSLTExamples/Gated.lean) also rules out any estimator
that learns every signal.

## A criterion that survives feedback

For experiments that share one infinite history, the
[pathwise result](SLT_ANYTIME.md) tests information growth on each
realized path and covers decisions taken at data-dependent times.

Write $d_i$ for the multiplier selected at step $i$ and $a_i$ for the signed
action. The action law given the past has log odds $2d_i u$ at signal $u$.
Assume $|d_i|\le 1$. The learner observes the multipliers and the actions.
Define

$$
B_n=\sum_{i=1}^n d_i^2,\qquad W_{n,u}(K)=\Pr_u(B_n\le K).
$$

The criterion is **growth in probability**. For every fixed $K\ge0$,
$W_{n,u}(K)\to0$. It suffices to check at one signal, for instance the
fair law $u=0$. This implies growth at every fixed signal and uniformly
over $[-1,1]$. For fixed multipliers this reduces to the
[deterministic threshold](SLT_VANISHING.md).

Each row below is equivalent to the criterion. The last two rows use a
uniform prior on $[-1,1]^2$ at true reward zero.

| Question | Equivalent conclusion | Lean theorem |
| --- | --- | --- |
| Can we tell two signals apart? | Total variation tends to one for a single fixed distinct pair in $[-1,1]$. This then holds for every such pair. | [tv_tendsto_one_iff](../RatiSLT/ProtocolRisk.lean) |
| Can we estimate the signal? | One sequence of estimators has vanishing mean squared error at every $u\in[-1,1]$. Penalized maximum likelihood even works uniformly. | [consistent_iff and Grows.uniform_estimate](../RatiSLT/ProtocolRisk.lean) |
| Does the posterior learn zero when $u=x$? | $\mathbb E_0[\mathbb E[x^2\mid\text{record}]]\to0$ | [adaptive_known_iff](../RatiSLTExamples/Adaptive.lean) |
| What if $u=xy$? | The same conclusion for $x^2$, with the amplitude $y$ unknown | [adaptive_latent_iff](../RatiSLTExamples/Adaptive.lean) |

The point estimation statement concerns the **signal**. For a latent
amplitude, different rewards can have the same signal. Learning zero under
this particular prior does not resolve that ambiguity elsewhere.

## Why the criterion works

A [feedback plan](../Rati/Learning/Feedback.lean) selects each probe from
the strict prefix. Splitting off its first step gives Rati's
`adaptiveChannel`. A [protocol](../RatiSLT/Protocol.lean) allows any finite
record $z$ whose normalized law factors for all real $u$ as

$$
p_u(z)=w(z)\prod_i\frac{\exp(a_i(z)d_i(z)u)}{2\cosh(d_i(z)u)}.
$$

This covers fixed designs, feedback and independent randomization recorded
in the data. A stopped plan can use zeros for its remaining positions. The
factor $w(z)$ cancels from the posterior on the support. Real signals
outside the reward interval serve as auxiliary exponential tilts.

**Necessity.** On $B_n\le K$, reflecting $v$ about $u$ cancels the
linear score in the two likelihood ratios. The KL upper bound gives

$$
p_u(z)^2\le e^{K(v-u)^2}p_v(z)p_{2u-v}(z).
$$

[Summing](../RatiSLT/ProtocolTransfer.lean) yields both
$W_{n,u}(K)^2\le e^{K(v-u)^2}W_{n,v}(K)$ and

$$
W_{n,u}(K)^2\le (1+e^{K(v-u)^2})(1-\mathrm{TV}(p_u,p_v)).
$$

There is also a [finite lower bound on posterior cost](../RatiSLT/ProtocolPosterior.lean).
For any bounded signal map into $[-1,1]$, $|u|\le1$, finite positive
prior mass and measurable cost $0\le g\le1$,

$$
\mathbb E_u[\mathbb E[g\mid z]]\ \ge\
\tfrac12 e^{-12K}W_{n,u}(K)^2\,\mathbb E_{\rm prior}[g].
$$

Thus any such cost with positive prior mean requires growth to vanish.

**Sufficiency.** Conditioning on the entire selected design can reveal
the earlier actions. A fixed-design independence argument would therefore
be invalid. Instead the normalized likelihood at $u+\theta$ bounds
$\mathbb E_u\exp(\theta S-B_n\theta^2/2)$ by one, where $S$ is the score.
Integrating over a Gaussian tilt gives a [mixture bound](../RatiSLT/ScoreTails.lean)
at the realized strength. For example the risk of the penalized estimator
satisfies, with $\kappa=1/(2\cosh^2 1)$,

$$
\mathbb E_u(\hat u-u)^2\le 4 W_{n,u}(K)+\frac{16}{\kappa^2\sqrt{2+K}}.
$$

Take $K$ large and then let the horizon grow. The same argument gives
vanishing expected posterior squared signal error under the sublevel
volume hypotheses. For $xy$, a [separate integral inequality](../RatiSLTExamples/ProductRecovery.lean)
transfers this conclusion to $x^2$ under the uniform square prior. The
bounds here prove consistency. The sharper [fixed-design rates](SLT_MOMENTS.md)
use additional control on the design.
