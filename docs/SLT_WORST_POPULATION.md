# No fixed population witnesses the worst loss

At a price just a constant factor above the critical price, the
posterior learns at every fixed population. Its average regret
vanishes. Its worst regret has a **positive limit**. Both the
size and the location of this failure follow from the record design.

Use the [contamination family](SLT_SEGMENT_MAXIMUM.md). The true
fraction of low-signal people is $v$. Predicting high costs $4Cv$
in expectation and predicting low costs $4(1-v)$. The prior places a
fixed mass $0<p<1$ at $v=0$ and spreads the rest uniformly. Let
$R(v)$ be the expected regret of the posterior action at this $v$,
averaging only over the recorded signs. Write $R$ for its prior
average and $W_p=\max_v R(v)$.

## Three ways to evaluate the same posterior

Assume $\sup_i m_i d_i^2<\infty$ and
$B=\sum_{i<n}N_i m_i d_i^2\to\infty$. Write

$$
 J=\sum_{i<n}N_i\big[(1+4\sinh^2 d_i)^{m_i}-1\big],\qquad
 C_*=\sqrt{J/\log B}.
$$

When $C/C_*\to b\in(0,\infty)$, Lean proves the following limits.

| Evaluation | Limit | Proof |
| --- | --- | --- |
| Fixed population $v$, including zero | $R(v)\to0$ | [`fixed_population_limit`](../RatiSLTExamples/FixedPopulation.lean) |
| Whole prior | $C_*R\to 2(1-p)b(1-1/b)_+^2$ | [`transition_limit`](../RatiSLTExamples/TransitionCurve.lean) |
| Worst population | $W_p\to 4(b-1)_+$ | [`maximum_critical_limit`](../RatiSLTExamples/CriticalMaximum.lean) |
| Worst population with the uniform-prior rule | $W_0\to0$ | [`prediction_split`](../RatiSLTExamples/PredictionSplit.lean) |

The last line shows that the worst loss is avoidable. In the
[matched example](../RatiSLTExamples/UnitMaximum.lean), keep
$d_i=1/\sqrt i$, $i$ signs per round, and $C=3\sqrt{n/\log n}$.
Recording one sign per person gives $b=3/2$ and worst regret tending
to **2**. Grouping the same signs by person gives
$b=3/\sqrt{e^4-1}<1$ and worst regret tending to **0**.

The [regret frontier](SLT_REGRET_FRONTIER.md) gives the cost of
repairing this failure with any rule, including randomized ones.
For separate records the best average exponent under uniform
success drops to $2/9$. For grouped records it remains $1/2$.

## The moving populations

Measure fractions in units of the oracle cutoff, $r=(1+C)v$.
The oracle predicts high below $r=1$. The
[effective cutoff](../RatiSLTExamples/ActionLimit.lean) in these
units tends to $z=\max(1,b)$. For $r_n\to a$ on either side,
[the action limits](../RatiSLTExamples/MovingPopulation.lean) are

| Location | Posterior action with probability tending to one | Limiting $R(v_n)$ |
| --- | --- | --- |
| $a<z$ | High | $4(a-1)_+$ |
| $a>z$ | Low | $0$ |

For $b>1$ and $1<a<b$ the posterior reliably takes the wrong action.
The boundary $a=b$ requires more precision. Every sequence satisfying
$R(v_n)\to4(b-1)$ must obey

$$
 v_n\to0,\qquad (1+C_n)v_n\to b,\qquad
 P_{v_n}(\text{predict high})\to1.
$$

The oracle eventually predicts low. [`adverse_exists` and
`adverse_limits`](../RatiSLTExamples/WorstPopulation.lean) give both
existence and necessity. No assertion of sufficiency is made from
$(1+C_n)v_n\to b$ alone.

## Testing prices without a limiting ratio

For $C\ge2$ eventually and fixed $0<p<1$, the exact
[uniform consistency criterion](../RatiSLTExamples/CriticalMaximum.lean)
is

$$
 W_p\to0\quad\Longleftrightarrow\quad(C/C_*-1)_+\to0.
$$

In fact, if $t=(1+C)/\sqrt B\to0$ then
[`maximum_root`](../RatiSLTExamples/MaximumCurve.lean) gives
$\sqrt{W_p}-2\sqrt{(C/C_*-1)_+}\to0$. Prices can cross the
threshold repeatedly. The cost $t$ tending to zero is necessary
for any rule to learn uniformly on this family.

## A critical radius for a changing prior

Allow the atom mass to change too. For $p<1$, compute a budget from
the prior and the design **before** choosing $C$.

$$
 \Lambda=\log\left(1+\frac{p\sqrt B}{1-p}\right),\qquad
 D(v)=D_{\rm KL}(P_v\Vert P_0),\qquad
 D(\rho)=\min\{\Lambda,D(1/2)\},\quad 0\le\rho\le1/2.
$$

The [design criterion](../RatiSLTExamples/DesignMaximum.lean) says
$W_p\to0$ exactly when all three conditions hold.

1. $p<1$ eventually.
2. $t\to0$.
3. $((1+C)\rho-1)_+\to0$.

At $p=0$ the last condition is automatic. At the cap, it rules out
uniform learning if $C\ge2$. For the proof, the price-dependent
budget $U$ in the [original criterion](SLT_SEGMENT_MAXIMUM.md)
satisfies $0\le U-\Lambda\le 1/t$ for $0<t\le1$.
[Quadratic KL growth](../RatiSLT/RadiusChange.lean) then bounds
the discrepancy in threshold units by $\sqrt{t/k}$ for a fixed
design constant $k>0$. This comparison is uniform in prior odds.
