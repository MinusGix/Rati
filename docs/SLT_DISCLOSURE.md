# What do inconclusive histories tell us?

Consider two distinct signals and power probes $d_i=(i+1)^{-\alpha}$,
with $0<\alpha\leq 1/2$. After $k$ actions, use a zero probe to toss
a fair coin. On heads, switch permanently to zero probes. On tails,
continue the original schedule.

* For each fixed $k$, exactly half the infinite records identify the
  signal. Every path has vanishing probe size.
* The stopped histories still contain $k$ informative actions. At
  equal prior weights the optimal limiting error is
  $(1-\operatorname{TV}(P_k,Q_k))/4$, where $P_k,Q_k$ are the two
  laws of the original prefix. At $k=0$ this is $1/4$. It tends to
  zero as $k$ grows.
* If the observer hears only the identified signal or a silence
  symbol, the error stays at $1/4$. The lost value tends to $1/4$
  even when we optimize over **all** priors and finite decision
  problems with payoffs in $[0,1]$.

[DelayedPower](../RatiSLTExamples/DelayedPower.lean) proves the
last statement for every observation horizon $N(k)\geq k$ eventually.
It compares the finite record with the ideal report defined from
the infinite record. For each fixed pair, the finite records approach
perfect information exactly when $0\leq\alpha\leq 1/2$ among
nonnegative exponents. The result gives no uniform rate over pairs
of arbitrarily close signals.

## The decision metric

Write $\delta(K,L)$ for the smallest worst-state total variation
error when simulating $L$ from $K$ by a randomized rule. This is the
largest possible gain in optimal expected payoff from using $L$
instead of $K$, with the above payoff range. See
[Deficiency](../Rati/Learning/Deficiency.lean).

For binary states let $R_K(t)$ be the optimal error in guessing
the state with prior probability $t$ on the first state. For any
two sequences of finite experiments with pointwise limiting errors
$R$ and $S$,

$$
 \lim_n\delta(K_n,L_n)=
 \max_{0\le t\le 1}\{R(t)-S(t)\}.
$$

The [risk profiles](../Rati/Learning/TwoStateLimit.lean) are concave
and bounded between zero and $\min(t,1-t)$. This makes them
[uniformly Lipschitz](../Rati/Math/TentLimit.lean) up to both
endpoints. In particular pointwise convergence suffices even if
the optimizing prior changes with $n$.

When observations [refine](../Rati/Learning/RefiningExperiments.lean)
over time, their errors decrease to a limit. Once a source experiment
has limiting error below the target's at every prior, a sufficiently
long source record can simulate **every** finite target horizon to
any given accuracy. The simulator may depend on the two horizons.
For a [finite limit experiment](../Rati/Learning/LimitExperiment.lean)
the deficiencies in both directions tend to zero. In the refining
case the limit can reproduce each finite stage exactly and every
experiment that can do this can also reproduce the limit.

## The exact cost of silence

For two adaptive laws $P,Q$, let $A$ be the finite cumulative
Hellinger event of the [identification theorem](SLT_IDENTIFICATION.md).
The [ideal report](../RatiSLT/OverlapReport.lean) $D$ reveals the
state on $A^c$ and is silent on $A$. Put $a=P(A)$ and $b=Q(A)$.
The full records $K_n$ can simulate $D$ with vanishing error. In
the other direction [OverlapVariation](../RatiSLT/OverlapVariation.lean)
proves

$$
 \lim_n\delta(D,K_n)=
 \frac{ab}{a+b}\,
 \operatorname{TV}\big(P(\cdot\mid A),Q(\cdot\mid A)\big).
$$

The answer is zero if there is no overlap. Otherwise the maximum
loss occurs at the prior $t=b/(a+b)$ where silence leaves a tie.
At that prior, [conditional total variation](../RatiSLT/ConditionalVariation.lean)
measures exactly how much the full record helps to break the tie.
The report is a limit experiment precisely when the conditional laws
agree, taking both to be zero in the null case.

An [initial stopping action](../RatiSLT/StoppingDisclosure.lean)
followed by fair noise on a stop has this property. Given a stop,
the first action is known and the rest has the same law under both
signals. The probability of stopping may itself carry information.
For distinct signals and a bounded continuation with almost sure
growth under fair actions, the ideal report retains the limiting
value even for sequences of changing priors, action sets and payoffs.

## Moving the coin

Now keep $k$ actions before the [fair stopping coin](../RatiSLT/DelayedStop.lean).
The continuation can be adaptive and can use the entire prefix.
For any bounded plan with almost sure growth under fair actions,
the [limit experiment](../RatiSLT/DelayedDecision.lean) consists of
the prefix plus an independent half chance of perfect disclosure.
Here $a=b=1/2$, so the loss from silence is exactly
$\operatorname{TV}(P_k,Q_k)/4$ in the infinite continuation limit.
In general, adding an independent disclosure with silence probability
$s$ to **both** experiments scales their
[deficiency](../Rati/Learning/DisclosureProduct.lean) by $s$, for
any finite number of states.

There is also a [finite bound](../RatiSLT/DelayedRecovery.lean).
If $e_k$ is the prefix deficiency relative to perfect information
and $E_{k,n}$ the delayed record at any $n\ge k$, then

$$
 \delta(E_{k,n},\mathrm{id})\le e_k,\qquad
 1/4-e_k\le\delta(D,E_{k,n})\le 1/4 .
$$

This follows by forgetting everything after the prefix and using
the triangle inequality. It explains why the two limits need no
restriction on how fast the observation horizon grows.

For a fixed schedule, [sequential simulation](../RatiSLT/SequentialSimulation.lean)
also gives an upper bound on what a stopped observer can learn.
Keep each scheduled action or replace it by a fair coin according
to the simulated history. [The resulting kernel](../RatiSLT/ProbeSimulation.lean)
works for all real signals at once. Thus a late stop has the same
limiting binary risk profile as the original schedule even above
the threshold, where perfect identification fails.

Run `lake build RatiSLTExamples.DelayedPower` for the example and
`bash tools/check_slt.sh` for the integration and axiom audit.
