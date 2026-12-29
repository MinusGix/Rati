# How much is another action worth?

The [finite reward example](../RatiSLTExamples/FiniteReward.lean)
has four possible demonstrators. Pick a sign and one of these two
rows.

| Reward magnitude $\lvert x\rvert$ | Mismatch amplitude $y$ | Observable magnitude $\lvert xy\rvert$ |
|---|---|---|
| $1$ | $1/2$ | $1/2$ |
| $1/2$ | $1$ | $1/2$ |

The demonstrator uses discount $1/2-d_i y/4$ at action $i$. Both
amplitudes are positive. With $d_i=(i+1)^{-\alpha}$, for
$0<\alpha\le 1/2$, the mismatch vanishes and the records become
equivalent to knowing the sign exactly.

* **Sign.** A sufficiently long record recovers it to any prescribed
  accuracy, uniformly over the four states.
* **Magnitude.** The smallest worst-case error stays exactly $1/2$
  at every horizon, for every common feedback rule. If sign and
  magnitude have independent priors, every record leaves the magnitude
  prior intact. With equal magnitude weights the posterior mean of
  $x^2$ is always $5/8$.
* **Information.** With independent priors, the sum of all expected
  KL changes of the posterior equals the entropy of the sign. For
  a fair sign this is one bit, or $\log 2$ nats.

The distinction is operational. In the [shaped MDP](SLT_IRRATIONALITY.md)
the sign gives the better action for immediate reward. The size of
the immediate reward gap, $4|x|$, remains uncertain.

[Changing only the response curve](SLT_RESPONSE.md) gives a different
outcome for these four demonstrators. A saturating discount mismatch
reveals the magnitude through $\alpha=1/4$. Between $1/4$ and $1/2$
the sign can still be learned, and the remaining evidence carries
strictly positive information about magnitude.

## Which questions can the observer answer?

Give each of finitely many states $i$ a candidate feedback rule and
signal, with stream law $P_i$. Write $K_n$ for the finite experiment
that returns the first $n$ actions. For a finite answer $f(i)$,

$$
 \delta(K_n,f)\to 0
 \quad\Longleftrightarrow\quad
 P_i\perp P_j\quad\text{whenever } f(i)\ne f(j).
$$

Here $f$ denotes the deterministic channel reporting its value.
[LabelRecovery](../Rati/Learning/LabelRecovery.lean) uses maximum
likelihood followed by the answer map. Under state $i$ its error is
at most the sum of $1-\operatorname{TV}(K_n(i),K_n(j))$ over states
$j$ with a different answer. Conversely each such term is at most
twice the worst-case error of any randomized rule.
[FeedbackLabels](../RatiSLT/FeedbackLabels.lean) translates the
criterion into [cumulative Hellinger distance](SLT_IDENTIFICATION.md).
If laws within each answer also coincide, the answer is a
[limit experiment](../Rati/Learning/LabelLimit.lean). Observing it
suffices to reproduce the data at **every** horizon.

For a common power schedule with $\alpha\ge 0$ and a nonconstant
answer, recovery is equivalent to both $\alpha\le 1/2$ and the
condition that equal products $x_i y_i$ give equal answers. Above
the threshold no nonconstant question can be answered with vanishing
worst-case error. Constant answers require no observations.

With several observers, join two candidate worlds whenever any observer's
stream laws fail to be mutually singular. The [connected components](CONDENSATION_LEARNABLE.md)
give the most informative question each observer can learn separately.
Two demonstrators with different magnitudes can reveal a
common sign even though no finite history settles it with certainty.

## How much value can a summary lose?

Let $K$ have finite hidden state $\theta$ with prior $\pi$.
Write $Y$ for the observation, $Z$ for a randomized summary of $Y$,
and $L$ for the experiment returning $Z$. All information is in nats.
The loss $\Delta=I_\pi(K)-I_\pi(L)$ has two uses.

1. [Posterior change](../Rati/Learning/PosteriorGain.lean) gives
   $\Delta=\mathbb E D_{\rm KL}(\pi(\cdot\mid Y)\Vert\pi(\cdot\mid Z))$.
   It vanishes exactly when the two posteriors agree on every
   positive-probability pair.
2. [Bayes reversal](../Rati/Learning/BayesReverse.lean) draws a
   possible $Y$ given $Z$ under the original marginal. The resulting
   [reconstruction](../Rati/Learning/InformationRecovery.lean) has
   prior-averaged KL error at most $\Delta$. Pinsker's inequality
   bounds the improvement in **any** optimal expected payoff in
   $[0,1]$ under $\pi$ by $\sqrt{\Delta/2}$.

If every state has prior mass at least $c>0$, the same simulator has
worst-state error at most $\sqrt{\Delta/(2c)}$. Thus one full-support
prior suffices to test lossless compression when a summary relationship
is known. Equal information alone is insufficient without that
relationship. Two observations of different fair bits can have the
same information.

## Approximate summaries

Let $d$ be the number of states, $d\ge 2$, and put
$r=\min(\varepsilon,1-1/d)$. Define

$$
 \omega_d(\varepsilon)=h_2(r)+r\log(d-1),
 \qquad h_2(r)=-r\log r-(1-r)\log(1-r).
$$

For one state set $\omega_1=0$. If $\delta(K,L)\le\varepsilon$,
[ApproximateInformation](../Rati/Learning/ApproximateInformation.lean)
gives

$$
 I_\pi(L)-I_\pi(K)\le\omega_d(\varepsilon),\qquad
 \delta(L,K)\le\varepsilon+
 \sqrt{\frac{I_\pi(K)-I_\pi(L)+\omega_d(\varepsilon)}{2c}}.
$$

Only the second inequality needs a lower bound $c$ on prior masses.
The first is sharp. A uniform state observed through symmetric noise
of error $r$ attains it against a noiseless target. These estimates
use the [sharp conditional entropy bound](../Rati/Learning/EntropyContinuity.lean)
of [Alhejji and Smith](https://arxiv.org/abs/1909.00787). The Lean
proof [smooths a posterior](../Rati/Learning/SmoothedPosterior.lean)
by moving mass to uniformly chosen different states and compares
bounded log scores.

With one direction of simulation known to have vanishing error,
[InformationLimits](../Rati/Learning/InformationLimits.lean) shows
that a vanishing information gap under one full-support prior is
equivalent to vanishing error in reverse. The sizes of the observation
alphabets may grow without bound.

## The value of waiting

Let $K_n$ refine over time, so later observations can reproduce
earlier ones. Write $I_n=I_\pi(K_n)$ and $I_\infty=\sup_n I_n$.
[RefiningInformation](../Rati/Learning/RefiningInformation.lean)
bounds $\delta(K_n,K_m)$ by $\sqrt{(I_\infty-I_n)/(2c)}$ for
**every** $m$. This tends to zero even when learning the full state
is impossible. The simulation rule can depend on $n$ and $m$.

At transition $n$ choose any finite action set and payoff in $[0,1]$.
Use the same problem on the two sides of that transition. If $g_n$
is the increase in optimal payoff, then

$$
 2\sum_n g_n^2\le I_\infty-I_0\le H(\pi).
$$

In particular at most $H(\pi)/(2\varepsilon^2)$ transitions can improve
a decision by $\varepsilon>0$. The [budget](../Rati/Learning/InformationBudget.lean)
also applies along increasing subsequences. Allowing the prior to
change costs a factor $1/c$ in the bound via worst-case deficiency.
For [adaptive records](../RatiSLT/FeedbackInformation.lean) the
increments of $I_n$ are exactly the mean posterior updates.

Run `lake build RatiSLTExamples.FiniteReward` for the example and
`bash tools/check_slt.sh` for the full library and axiom audit.
