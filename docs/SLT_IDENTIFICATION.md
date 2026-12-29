# Which histories identify a signal?

A fair first action decides whether an observer keeps probing.
Suppose that continued probing would distinguish the two signals
almost surely. Even with infinitely many actions, the best error
probability for equally likely signals approaches **one quarter**.

* On half the histories, all subsequent probes are zero. Further
  actions are fair under either signal, so the error stays at one half.
* On the other half, the error tends to zero.

The [Lean example](../RatiSLTExamples/PartialLearning.lean) uses
probes that vanish on **every** history. The result also holds for
any bounded continuation that gathers infinite information almost
surely on independent fair actions.

## The general test

Compare two experiments on the same record. Write $P$ and $Q$ for
their laws on infinite action streams. At time $i$ their forecasts
after the observed prefix are $p_i(b)$ and $q_i(b)$, for
$b\in\{0,1\}$. These are logistic probabilities with arbitrary
finite half log odds. Both forecasts may use all previous actions.

Define the squared Hellinger distance and the overlap event by

$$
 h_i=1-\sum_b\sqrt{p_i(b)q_i(b)},\qquad A=\left\{\sum_i h_i<\infty\right\}.
$$

Let $L_n$ be the probability of the observed length-$n$ prefix
under $Q$ divided by its probability under $P$.
[The likelihood theorem](../RatiSLT/AdaptiveHellinger.lean) gives,
almost surely under $P$,

$$
 L_n\longrightarrow L<\infty,\qquad
 L>0\iff A,\qquad
 \sqrt{L_n}\le C\exp\left(-\sum_{i<n}h_i\right)
$$

for some finite history-dependent $C$. With positive prior weights
on both hypotheses, the posterior probability of $Q$ tends to a
value strictly between zero and one on $A$ and to zero on $A^c$.

[The stream decomposition](../RatiSLT/AdaptiveDecomposition.lean)
identifies exactly which histories carry the two parts of the law.
For every measurable event $E$,

$$
 \int_E L\,dP = Q(E\cap A),\qquad Q|_{A^c}\perp P.
$$

Consequently $P\ll Q$ iff $P(A)=1$, and $P\perp Q$ iff $P(A)=0$.
The two restrictions to $A$ have the same null events. In particular,
the expected limiting likelihood ratio may be below one. The missing
mass is exactly $Q(A^c)$. All statements hold with $P$ and $Q$
exchanged, with the direction of the likelihood ratio reversed.

## When squared probes suffice

For bounded half log odds $x_i,y_i$ the [logistic bounds](../RatiSLT/LogitHellinger.lean)
give $A=\{\sum_i(y_i-x_i)^2<\infty\}$. An exact identity behind
these bounds is

$$
 -\log(1-h_i)=\tfrac12\big[D(m_i\Vert p_i)+D(m_i\Vert q_i)\big],
$$

where $m_i$ predicts at the midpoint $(x_i+y_i)/2$ and $D$ is KL
divergence. This identity and the upper bound $h_i\le(y_i-x_i)^2/8$
are global. To see why a bound matters for the converse, take
$x_i=i$ and $y_i=i+1$. The sum of squared differences diverges.
Each experiment makes the negative action so unlikely that its
probabilities are summable, and the stream laws are equivalent.

For constant signals $u\ne v$ and the same bounded probing rule $d_i$,
the [separation test](../RatiSLT/FeedbackSeparation.lean) simplifies to

$$
 P_u\perp P_v\quad\Longleftrightarrow\quad
 \sum_i d_i^2=\infty\quad\text{almost surely on independent fair actions}.
$$

For a deterministic schedule the overlap event is either empty or
the whole stream space. The [product-law dichotomy](../RatiSLT/FixedHellinger.lean)
holds for arbitrary finite half log odds. With power probes
$d_i=(i+1)^{-\alpha}$, $\alpha\ge0$, perfect asymptotic testing is
possible exactly for $\alpha\le1/2$. This identifies the product
signal. [Reward identification](SLT_VANISHING.md) is a separate question
when the amplitude multiplying the reward is unknown.

## Limiting cost of a wrong decision

Give $P$ prior probability $t\in[0,1]$. The [two-state Bayes risk](../Rati/Learning/TwoStateRisk.lean)
of the two length-$n$ record laws converges to

$$
 R(t)=\mathbb E_P\min\{t,(1-t)L\}.
$$

[AdaptiveTesting](../RatiSLT/AdaptiveTesting.lean) uses Rati's
`Channel.posterior` and `Channel.TwoState.risk`. The limit vanishes
for any interior $t$ exactly when the two stream laws are singular.
For the [stopping rule](../RatiSLT/StoppingGate.lean) above, allow
an informative first action. If its probabilities of stopping under
the two signals are $a$ and $b$, the answer is $\min\{at,b(1-t)\}$.

## Proof and checks

The [predictable product bound](../RatiSLT/PredictableProduct.lean)
normalizes each positive payoff by its conditional price. For the
realized square root likelihood increment $z_i=\sqrt{q_i/p_i}$,
the three useful payoffs and prices are

| Payoff | Conditional price |
|---|---|
| $z_i$ | $1-h_i$ |
| $1+(z_i-1)^2$ | $1+2h_i$ |
| $2-z_i+2(z_i-1)^2$ | $1+5h_i$ |

The first gives exponential decay. When $\sum h_i<\infty$, the
second forces $z_i\to1$. The third dominates $1/z_i$ for
$z_i\ge1/2$, giving a positive lower bound on the product of the
$z_i$. See [one-step identities](../RatiSLT/HellingerBet.lean) and
[product estimates](../RatiSLT/HellingerProduct.lean).
[PrefixDensity](../RatiSLT/PrefixDensity.lean) then applies Fatou's
lemma on prefix events and extends the inequalities to all stream
events. On $A$ the forward and reverse densities are reciprocal.

Run `lake build RatiSLTExamples.PartialLearning` to check these
results and `bash tools/check_slt.sh` for the full library and its
axiom audit.
