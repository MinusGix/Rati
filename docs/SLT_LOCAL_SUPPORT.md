# What can happen after the score returns?

Fix a bounded, predictable probing plan and a real cutoff $a$ in the
[zero-signal experiment](SLT_ANYTIME.md). With signs $\sigma_j$ and
known mismatches $d_j$, write

$$
t_i=2+\sum_{j=1}^i d_j^2,\qquad S_i=\sum_{j=1}^i d_j\sigma_j,\qquad
Y_i=S_i-a\sqrt{t_i}.
$$

The [large-scale path theorem](SLT_RUNS.md) controls the standardized
score. Here we ask about distances of **one raw score unit**, or
$1/\sqrt{t_i}$ standardized units, from a moving threshold.

## Arbitrary continuous paths in a fixed interval

[`Follows.ae_offset`](../RatiSLT/OffsetSupport.lean) gives a
probability-one event on which the following holds whenever
$t_i\to\infty$ and $|d_i|\to0$. For every $C>0$, every continuous
$f:[0,C]\to\mathbb R$ and every $\varepsilon>0$, there are arbitrarily
late starting counts $i$ such that

$$
|Y_n-f(t_n-t_i)|<\varepsilon
\qquad(n\ge i,\ t_n-t_i\le C).
$$

The initial target $f(0)$ is arbitrary. The event may depend on
the plan and on $a$. It works for all continuous targets, durations
and tolerances at once. It controls the observed points without
asserting a distributional limit or a deterministic waiting time.

For example, take a constant target just below zero. The score
can remain just below $a\sqrt{t}$ for any fixed amount of information.
On a [harmonic clock](SLT_RECIPROCAL.md), the duration can cover all
counts from $i$ to $Ki$ for an arbitrary fixed multiplier $K$.
This proves the [converse to the price matching rule](SLT_TANGENT.md)
when two thresholds differ by even a fraction of a raw score unit.
[Changing to the log-count clock](SLT_CURVES.md) then lets us prescribe
when the decisions switch as fractions of the prefix length.

## Restarting after an observation

The proof gives a more general result.
[`Follows.ae_tracks`](../RatiSLT/OffsetSupport.lean) lets the
experimenter specify any test of the observed history. If the test
succeeds infinitely often, the score increments $S_n-S_i$ can
trace any continuous target starting at zero over arbitrarily late
intervals that begin at a success. The trigger can depend on the
whole observed history. The same growth and vanishing-step conditions
apply. Fix the test before taking the probability-one event.

1. [Start a trial](../Rati/Learning/TriggeredIntervals.lean) when the
   test succeeds outside the current interval. Keep the new label
   through the last parent clock at most $t_i+C$. On every branch
   of the [observation tree](../RatiSLT/ProbeTrials.lean), a trial
   collects at most $C+1$ information. Oversized probes can be
   skipped for the bound, and eventually no such skips occur on
   a path with vanishing steps.
2. For a Lipschitz target and fixed tolerance the
   [tracking potential](../RatiSLT/ProbeRestart.lean) starts at one,
   has conditional mean at least its current value and stays below
   a finite constant independent of the trial number. A zero value
   certifies exit from the permitted interval. A
   [fair bet](../RatiSLT/BinaryPotential.lean) dominated by the
   potential stays zero after an exit. Disjointness implies that
   infinitely many trials avoid exit. This uses no independence
   assumption on successive trials.
3. [Countable tests](../Rati/Learning/RestartSupport.lean) on integer
   horizons cover all continuous targets by uniform approximation.
   The same argument allows a predictable center whose change tends
   uniformly to zero over fixed information intervals, provided the
   centered process returns to every neighborhood.
4. For the center $a\sqrt{t}$, [both signs of the excursions](SLT_SWITCHING.md)
   cross each shifted level $a\sqrt{t}+b$ infinitely often. As jumps
   vanish, the [crossing points](../Rati/Learning/RootDrift.lean)
   approach the level in raw units. Trigger near rational values
   of $b$ and use the countable intersection.
