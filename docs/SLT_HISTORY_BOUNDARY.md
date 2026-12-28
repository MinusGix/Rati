# Can a little prior mass hide a reward forever?

Yes. Take the [retained history](SLT_HISTORY_SPEED.md) at true reward
zero. Actions are independent fair signs, whatever the actual speed.
The learner uses one hidden speed $\alpha$ for the whole history.
At age $i$ the action has log odds $2i^{-\alpha}f$.

* In the direct model the signal is $f=x$, with a uniform reward prior
  on $[-1,1]$.
* In the latent model it is $f=xy$, with an additional independent
  uniform amplitude $y$ on $[-1,1]$.

Use **any** fixed probability distribution $\nu$ on nonnegative speeds
independent of those coordinates. Write $C_n$ for the posterior mean
of $x^2$ given all $n$ actions. This is the posterior cost for transferring
the reward at zero.

## The boundary includes equality

The [joint theorem](../RatiSLTExamples/HistoryBoundary.lean) holds for
both models on the same probability-one event under fair histories.

| Prior mass on $\alpha>1/2$ | Almost sure cost limit | Posterior mass on $\alpha\le1/2$ |
| --- | --- | --- |
| Zero | Zero | One for all $n$ |
| Positive | Strictly positive, possibly history-dependent | Tends to zero |

For example, start with the uniform prior on $[0,1/2]$. Cost vanishes
almost surely. Replace one millionth of that prior by an atom at
$\alpha=0.6$. Now the posterior probability of the atom tends to one
and cost has a strictly positive limit. The same conclusion holds if the
atom is replaced by an interval above $1/2$, with posterior mass tending
to one on that interval. An atom at **exactly** $1/2$ keeps the
zero-cost guarantee when the rest of the prior is below $1/2$.

No data generated at zero can distinguish the actual exponents. The
posterior is comparing two explanations of fair actions. At a speed
through $1/2$, each fixed nonzero signal eventually becomes detectable.
A continuous reward prior gives zero probability to exactly zero signal.
Above $1/2$ even nonzero signals have finite total information, so this
whole region retains positive relative evidence.

## A criterion for dependent priors and other costs

Let $w$ have a finite prior measure $\mu$. Both $|f(w)|\le1$ and
$\alpha(w)\ge0$ can be arbitrary measurable functions of $w$. For a
nonnegative integrable cost $g$ and an observed history $a$, put

$$
V=\{w:f(w)=0\ \text{or}\ \alpha(w)>1/2\},\qquad
Z_n(g)=\int g(w)\,2^n p_w(a_1,\ldots,a_n)\,d\mu(w).
$$

The factor $2^n$ divides by the reference probability of the record.
The [evidence theorem](../RatiSLTExamples/HistoryVisibility.lean)
proves almost sure convergence to a finite limit and

$$
Z_\infty(g)>0\quad\Longleftrightarrow\quad
\mu(V\cap\{g>0\})>0.
$$

When $\mu(V)>0$, taking the ratio to $Z_n(1)$ gives the same criterion
for a strictly positive limit of the posterior report. A prior atom at
zero signal can matter. For instance, an atom on $y=0$ can support
nonzero rewards even at a slow speed. The [speed selection result](../RatiSLTExamples/HistorySelection.lean)
uses the absence of an atom at zero signal. When $\mu(V)=0$, both
evidences tend to zero. To compare them we use the separate
[quantitative estimates](SLT_HISTORY_SPEED.md#at-the-fixed-truth-of-zero-reward).
When the prior mass near its upper endpoint has sublevel exponents,
[the evidence expansion](SLT_HISTORY_EVIDENCE.md) gives sharp reward
rates and quantifies the posterior concentration near that endpoint.

## Three reusable arguments

1. **Convergence.** For weights $p_n(a)\ge0$ satisfying
   $p_{n+1}(a,+)+p_{n+1}(a,-)=p_n(a)$, the process $2^n p_n(a)$ is a
   [nonnegative martingale](../RatiSLT/BinaryEvidence.lean) under fair
   observations. It converges almost surely. Integrating a cost times
   a record probability gives such [coherent weights](../RatiSLT/BinaryMixture.lean).
2. **Positive limit.** For any half log odds $v_i$, reflect them to
   $-v_i$. With relative likelihoods $R_n^+$ and $R_n^-$ the random
   signs cancel from
   $$
   \sqrt{R_n^+R_n^-}=\prod_{i\le n}\frac1{\cosh v_i}
       \ge \exp\left(-\tfrac12\sum_{i\le n}v_i^2\right).
   $$
   If the energy is finite on positive cost-weighted prior mass, its
   integral has a positive lower bound $b$. For each $t>0$ the
   [reflection inequality](../RatiSLT/BinarySurvival.lean) yields
   $Z_n^+(g)+t^2 Z_n^-(g)\ge2tb$. Both sides' evidences converge to
   finite limits. Taking $t$ small gives strict positivity for the
   original mixture. No prior symmetry is needed.
3. **Zero limit.** A [test based on two integers](../RatiSLTExamples/HistoryTest.lean)
   accepts fair data with probability tending to one and rejects each
   fixed alternative outside $V$ with probability tending to one. If
   $g$ vanishes almost everywhere on $V$, the expected test errors
   bound $\mathbb E_{\rm fair}\min(1,Z_n(g))$ by a quantity tending to
   zero. Almost sure convergence then [forces the limit to vanish](../RatiSLT/BinaryElimination.lean).
   This argument needs no uniform rate over the alternatives.
