# What a fresh batch reveals when the decay speed is unknown

Suppose the demonstrator uses discount $1/2-n^{-\alpha}/4$ for all $n$
observations in a fresh batch. At reward coefficient $x\in[-1,1]$ each
action has log odds $2n^{-\alpha}x$. The learner knows the functional form
and the batch size. The exponent is hidden.

With the [correct exponent](SLT_VANISHING.md), every $0\le\alpha<1/2$
allows consistent reward estimation. With an unknown exponent in an
interval of those same speeds, the most any rule can consistently learn
about the reward is **negative, zero, or positive**.
With [one action at each time](SLT_HISTORY_SPEED.md) instead, two
integer counts recover the reward itself through the critical speed.

## Which targets can a single rule learn?

For example, allow $\alpha\in[0.20,0.21]$. At every speed in that interval
the information for a learner told the exponent grows at least as
$n^{0.58}$. No single rule given just the batch can consistently estimate
even $x^2$ throughout the interval.

The [exact criterion](../RatiSLTExamples/SpeedSign.lean) holds for every
measurable set $S\subseteq[0,1/2)$ of positive Lebesgue measure and every
metric-space-valued target $g$. One sequence of rules estimates $g(x)$
in probability for each fixed $x$ and each fixed $\alpha\in S$ if and only
if $g$ is a function of the three signs on $[-1,1]$. This allows arbitrarily
slow convergence at different parameter values.

* For sufficiency, estimate the common half log odds $n^{-\alpha}x$
  with squared error of order at most $1/n$. Report zero within
  $\log(n)/\sqrt n$ of zero and the estimated sign otherwise. For every
  fixed $\alpha<1/2$, each nonzero signal eventually exceeds twice the
  threshold in magnitude.
* For necessity, multiplying $x$ by $k>0$ and adding
  $\delta_n=\log(k)/\log(n)$ to $\alpha$ gives exactly the same law of
  the entire record for $n>1$. These matching exponents move with $n$.
  By itself this rules out uniform estimation and leaves a question about
  pointwise estimation.

The extra step is to average the record law over $\alpha$ using the
same density $p$ at both rewards. The [translation bound](../RatiSLT/ShiftMixture.lean)
gives

$$
\operatorname{TV}(P_{n,x},P_{n,kx})
\le \frac12\int_{\mathbb R}|p(t)-p(t+\delta_n)|\,dt
\longrightarrow 0.
$$

The limit follows from continuity of translation in $L^1$. A rule
converging to two distinct targets would give a bounded test whose power
tends to zero and one respectively. Dominated convergence preserves
both limits when averaging over $S$, contradicting total variation.
This [pointwise argument](../RatiSLTExamples/SpeedObstruction.lean)
also rules out randomized tests with different limiting power almost
everywhere in the speed. The original experiment can have a fixed
unknown exponent. No sampling assumption on that exponent is needed
for the impossibility.

## The limiting experiment under a speed distribution

Now draw the exponent once per batch from any absolutely continuous
probability distribution $\mu$ on the nonnegative reals, independently
of the reward. This averages the full product law. Drawing afresh for
each action would give a different experiment.

Write $\rho=\mu\{\alpha<1/2\}$. The following three-output channel
captures the limiting decision value.

| Reward | Negative output | Zero output | Positive output |
| --- | ---: | ---: | ---: |
| $x<0$ | $\rho$ | $1-\rho$ | $0$ |
| $x=0$ | $0$ | $1$ | $0$ |
| $x>0$ | $0$ | $1-\rho$ | $\rho$ |

There is no separate flag for an erased sign. For a uniform speed on
$[1/4,3/4]$, half of the nonzero rewards produce the zero output.

The [simulation theorem](../RatiSLTExamples/SpeedExperiment.lean) constructs
both directions.

1. Apply the sign rule to the record. Below $1/2$ it recovers the sign.
   Above $1/2$ the entire record approaches a fair batch in total
   variation, and the rule reports zero. Absolute continuity gives the
   critical exponent probability zero.
2. From a nonzero label, sample a speed conditional on being subcritical
   and generate actions using the representative reward $+1$ or $-1$.
   From a zero label, generate fair actions. Translation controls the
   cost of replacing the true magnitude by one.

Both simulators are independent of the true reward and have vanishing
error for each fixed reward. On any fixed finite menu this gives
vanishing [deficiency](../Rati/Learning/Deficiency.lean) in both directions.
The difference in optimal expected payoffs tends to zero for every
sequence of priors on the menu, finite action sets and payoffs in $[0,1]$.
The result does not assert uniform convergence over rewards arbitrarily
close to zero.

## What happens to posterior costs?

For a reward prior $\nu$ on $[-1,1]$ and measurable $0\le g\le1$, let
$m_n$ be the full posterior expectation of $g$, integrating over the
unknown speed. Let $m_*$ be the posterior expectation in the table above.
For a nonzero output it conditions on the corresponding sign. For a zero
output it weights zero rewards by one and nonzero rewards by $1-\rho$,
whenever that output has positive marginal probability.

The [posterior theorem](../RatiSLTExamples/SpeedPosterior.lean) gives

$$
\mathbb E\!\left[(m_n(A)-m_*(\widehat s_n(A)))^2\right]\longrightarrow 0,
$$

where $\widehat s_n$ is the sign rule. This holds under the prior predictive
law, including continuous reward priors. It also holds at every fixed
reward whose possible outputs in the table have positive marginal
probability under $\nu$. In the fixed-reward claim the expectation still
averages over $\mu$ and the actions.

For a uniform reward prior the expected square on either sign is $1/3$.
The [posterior mean of the squared reward](../RatiSLTExamples/SpeedSquare.lean)
therefore converges in mean square to **$1/3$ at each fixed nonzero reward**,
even if all speeds are subcritical. At zero the same argument applies
when $\rho<1$. At $\rho=1$ the limiting zero output has zero probability
under this prior, so the transfer argument is silent there.
A [separate analysis at zero](SLT_ZERO_SPEED.md) gives an exact
consistency test for arbitrary speed priors. The uniform prior on
$[0,1/2]$ yields a nonconstant limiting cost. A prior with exponentially
small mass near the same endpoint recovers zero.

## A reusable posterior comparison

The [finite-sample inequality](../RatiSLT/PosteriorSimulation.lean) applies
to any two finite observation models $P,Q$ on a common parameter space.
Take a prior $\nu$, possibly continuous, and a cost $g$ in $[0,1]$.
A channel $K$ converts a $P$ record into a simulated $Q$ record and $L$
converts in the reverse direction. Write

$$
D(P,Q,K)=\mathbb E_{\theta\sim\nu,\,A\sim P_\theta,\,B\sim K_A}
   [(m_P(A)-m_Q(B))^2].
$$

Then

$$
D(P,Q,K)+D(Q,P,L)
\le\mathbb E_{\theta\sim\nu}
  [\operatorname{TV}(K P_\theta,Q_\theta)
   +\operatorname{TV}(L Q_\theta,P_\theta)].
$$

The proof uses the exact [excess squared risk](../RatiSLT/PosteriorRisk.lean)
of replacing a posterior report by a randomized rule. The two optimal
risks cancel after adding the bounds in opposite directions.
[Support transfer](../RatiSLT/PosteriorSupport.lean) gives the fixed-truth
version when one experiment has a fixed finite alphabet.
