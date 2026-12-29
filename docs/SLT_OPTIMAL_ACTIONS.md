# How well can we act without identifying the reward?

Consider three [potential-shaped rewards](SLT_IRRATIONALITY.md).
The immediate gain from choosing `true` over `false` is $2$, $3$
or $4$. After a long record of actions, can an observer report
two numbers and be sure the right one is on the list?

In [ExclusionMDP](../RatiSLTExamples/ExclusionMDP.lean) the
demonstrator's discount converges to the environment discount
$1/2$. Write $\alpha>0$ for the rate exponent. Success below means
that under **each** demonstrator the reports are correct from some
finite time onward, almost surely. The time can depend on the record.

| Task | Result |
|---|---|
| Cover the true gap with at most two real numbers | Possible exactly when $\alpha\le 1/2$ |
| Estimate the gap with one number to tolerance $\varepsilon$ | Possible exactly when $\varepsilon\ge 1$ |
| Recover a fixed finite label of the reward with vanishing worst-case error | Only constant labels |

Always reporting $3$ attains the one-number bound. With two numbers
and $\alpha\le 1/2$ the learner can eventually exclude a wrong gap,
even though *which* wrong gap can be excluded depends on the record.

**What should the observer save?** For $0<\alpha\le1/2$, [one, three and six labels](CONDENSATION_RECORDS.md) are the respective minima for retaining every learnable fact, every reliable choice and every bounded decision value. A three-label report can settle permanently, almost surely, even though the observer need never know when the last revision has happened.

For $\alpha>1/2$ a constant record suffices for every reliable choice. Retaining all values with vanishing error now requires and suffices that the number of available labels tend to infinity. The [forecast guide](LEARNING_FORECAST_MEMORY.md) and [`storage_threshold`](../RatiSLTExamples/ExclusionThreshold.lean) give both sides, including what happens for a varying alphabet.

## Where the information comes from

The unknown hypothesis specifies both the reward coefficient
$x_i=(2+i)/4$ for $i=0,1,2$ and a feedback law for the discount.
The first two actions are fair coins. They nominate state 0 when
the first is true, state 1 when only the second is true and state
2 when both are false. Denote the nomination by $T$.

At each step $n\ge 2$ set $d_n=(n+1)^{-\alpha}$ and use

$$
 c_i(T)=
 \begin{cases}1/2 & i=T,\\1/4 & i\ne T,\end{cases}
 \qquad
 y_n=\frac{d_n c_i(T)}{x_i},\qquad
 \gamma_n=\frac12-\frac{y_n}4.
$$

The proof checks $|y_n|\le1$ on every history and verifies the
planner's fixed-point policy. Its half log odds are exactly
$x_i y_n=d_n c_i(T)$. In the original environment potential shaping
preserves policy value. The decision here concerns the immediate
reward gap $4x_i$, which does depend on the shaping.

When $\sum d_n^2=\infty$ the continuation reveals whether $i=T$.
A negative answer lets us exclude $T$. A positive answer lets us
exclude either other state. Every pair of states can give the same
answer to some nomination of positive probability. In particular
the extreme gaps can remain indistinguishable, forcing the tolerance
of any single estimate to be at least half their separation.

For $d\ge 2$ equally likely states, any nomination based on an
independent finite fair record gives the same limits under a
bounded continuation with divergent squared strength almost surely
on fair histories.

| Quantity | Limit |
|---|---|
| Best probability of avoiding the forbidden action $i$ | $1$ |
| Best probability of identifying $i$ | $2/d$ |
| Mutual information in nats | $h_2(1/d)$ |

Here $h_2(p)=-p\log p-(1-p)\log(1-p)$. The two guesses that can
score, one for each answer, account for $2/d$. The absence of
recoverable nonconstant labels additionally requires that for each
pair some nomination misses both. See [ExclusionDecision](../RatiSLT/ExclusionDecision.lean),
[ExclusionInformation](../RatiSLT/ExclusionInformation.lean) and
[the three-state example](../RatiSLTExamples/Exclusion.lean).

## A decision criterion for arbitrary feedback laws

Let the finite set of candidates have prior $\pi$. Each candidate
$i$ gives a possibly different predictable sequence of binary action
probabilities, with finite half log odds, and a stream law $P_i$.
Let $S_i(s)$ consist of the candidates $j$ with positive prior whose
[cumulative Hellinger gap](SLT_IDENTIFICATION.md) from $i$ is finite
along history $s$. The true candidate has positive prior throughout
the following statements.

1. [The empirical posterior](../RatiSLT/RecordPosterior.lean) converges
   $P_i$-almost surely to a probability vector $q$. Its support is
   exactly $S_i(s)$. Its weights are proportional to $\pi_j$ times
   the limiting likelihood ratio of $j$ to $i$.
2. [Every bounded continuous posterior statistic](../RatiSLT/RecordValues.lean)
   converges in prior predictive mean. For actions in a nonempty finite
   set with payoffs $w(j,a)$, the limiting expected cost of incomplete
   information is
   $$
   \mathbb E\left[
    \sum_j q_j\max_a w(j,a) - \max_a\sum_j q_j w(j,a)
   \right].
   $$
3. [This cost is zero](../RatiSLT/OptimalActions.lean) exactly when
   the states in $S_i(s)$ have at least one common optimal action
   almost surely for every supported $i$. Equivalently, some
   [observation-based rule](../RatiSLT/DecisionLearnability.lean)
   eventually chooses an optimal action almost surely for each such
   state. Then **every** posterior maximizer succeeds, whatever
   the tie-breaking rule. The action itself can keep changing.
4. For [one common bounded plan](../RatiSLT/SignalDecisions.lean)
   and candidate signals $x_i$, this reduces to a simple alternative.
   A single action suffices throughout the prior support, or squared
   strength diverges almost surely on fair histories and the states
   at each supported signal have a common optimum.

[FeasibleReports](../RatiSLT/FeasibleReports.lean) permits any report
space and any acceptance relation. The same criterion holds with a
common *accepted report* for the surviving states. The proof uses
one representative report for each feasible subset of the finite
hypothesis set. Two consequences in [Precision](../RatiSLT/Precision.lean)
clarify the difference between an estimate and a list.

* An eventual interval constraint $l_i\le z\le u_i$ can be met exactly
  when $l_i\le u_j$ for every ordered pair of supported states with
  non-mutually-singular laws. For a target $g$ and tolerance
  $\varepsilon$ this is $|g_i-g_j|\le2\varepsilon$ on all such pairs.
* A list of at most $m$ entries can eventually include $g_i$ exactly
  when $|\{g_j:j\in S_i(s)\}|\le m$ almost surely for each supported
  $i$. The whole set of joint survivors matters. Checking pairs alone
  would lose the distinction in the three-state example.

## The experiment selected by the first observations

In the general [follow-up construction](../RatiSLT/FollowupProbe.lean),
the first $k$ observations $Y$ can carry information about $i$.
They select a question $f_Y(i)$. Later half log odds are the product
of a common feedback plan and a number encoding that answer, with
equal numbers exactly for equal answers at the chosen prefix.

Under boundedness and almost sure growth on fair histories, the
[limit experiment](../RatiSLT/FollowupDecision.lean) is
$(Y,f_Y(i))$. It can reproduce every finite record exactly. In
the other direction the worst-case total variation simulation
error tends to zero. The [information gain](../Rati/Learning/AdaptiveQuestion.lean)
beyond the prefix is $H(f_Y(i)\mid Y)$. The value is the average
of the answer experiments evaluated under the posterior given $Y$.

[FollowupAnswers](../RatiSLT/FollowupAnswers.lean) shows that to
learn a fixed label, **every** possible question must determine it.
For a decision, each answer class at each prefix only needs a common
optimum among supported states. If squared strength stays finite
on all paths, success requires a single common optimum across the
entire prior support.

Run `lake build RatiSLTExamples.ExclusionMDP` for the example or
`bash tools/check_slt.sh` for the combined build and axiom audit.
