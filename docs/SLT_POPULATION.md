# Identifying a population from vanishing irrationality

What can be learned about a population when a single demonstrator
approaches rationality too quickly to identify their reward?

In the [saturating model](SLT_RESPONSE.md), a demonstrator has reward
$x$ and discount-error amplitude $y$. At time $i$ the half log odds
of their next action are $xy d_i/(1+y d_i)$, where $d_i=i^{-\alpha}$
and $\alpha>0$. Write

$$
       P=xy,\qquad Q=xy^2,\qquad V=(P,Q).
$$

A population is a joint law $\mu$ of $(x,y)$. For each length $n$ let
$A_n(\mu)$ be its law of action records. Draw one person from $\mu$,
then generate all $n$ actions from that same person. Integrating over a
fresh person at each action would give a different experiment.
See [independent panels](SLT_PANELS.md) for the sample sizes needed
to estimate a population from repeated records.

## What the record laws determine

Assume $y\ge0$ almost surely and that $P,Q$ are essentially bounded
under each population. Neither parameter has to be bounded separately.
The populations can be discrete, diffuse, or mixtures.

[PopulationReward](../RatiSLTExamples/PopulationReward.lean) proves
the following equivalence for **every positive decay exponent**.

$$
  \big(\forall n,\ A_n(\mu)=A_n(\nu)\big)
  \quad\Longleftrightarrow\quad
  \operatorname{Law}_\mu(V)=\operatorname{Law}_\nu(V).
$$

* Away from $P=0$, the inverse is $x=P^2/Q$ and $y=Q/P$. Two
  distinct populations there must disagree on the probability of
  some particular finite action record.
* With positive amplitude, the reward law is determined even with
  mass at $x=0$. The amplitude distribution among those zero-reward
  demonstrators can be changed arbitrarily. Their actions are fair.
* Allowing zero amplitude makes the entire union of the two axes a
  single class. Its total mass is determined. Its internal split
  cannot be detected, even from the family of all record laws.

The reverse implication needs no boundedness. Equal coefficients give
identical action probabilities. Boundedness enters the forward proof.
The theorem does not supply a common finite distinguishing length or
a lower bound on the difference in probabilities.

## What one history is worth

The [single-history classification](SLT_CONTINUOUS_PRIORS.md) and
[decision-value theorem](../RatiSLTExamples/PopulationValue.lean)
give a different answer for one person sampled from a known prior.
Use any measurable score $g\in[0,1]$ determined by $V$. Off the axes
this covers every measurable task scored by squared error. With
$y>0$ it covers every question about the reward, including whether
$x$ belongs to a given interval.

Write $S$ for the action stream. Let $R_Z$ be the optimal expected
squared error using $Z$, and $R_{\rm prior}$ the optimal constant risk.

| Exponent | Exactly recoverable label | Risk for a score still uncertain given the label |
| --- | --- | --- |
| $0<\alpha\le1/4$ | Both coefficients | Every score considered here has $R_S=0$ |
| $1/4<\alpha\le1/2$ | Product $P$ | $0<R_S<R_P$ |
| $1/2<\alpha$ | A constant | $0<R_S<R_{\rm prior}$ |

In the last two rows the strict upper bound is already achieved by
the ordinary posterior mean after sufficiently many actions for each
fixed task. This holds for **nonmonotone tasks** as well. In the
[ordered case](SLT_RESIDUAL_VALUE.md) we have a simpler one-action
witness and can dispense with the coefficient bounds.

For a score that varies inside the zero-product class the exact rule
uses $b=\mathbb E[g\mid V]$. Every finite posterior report for $g$
agrees with the corresponding report for $b$. The
[risk decomposition](../RatiSLT/FeatureRisk.lean) is

$$
        R_S(g)=R_V(g)+R_S(b).
$$

For a revealed label $L$ determined by the coefficients, $R_S(g)=R_L(g)$
exactly when $b=\mathbb E[g\mid L]$ almost surely. In particular the
inability to detect an internal split on the axes can be relevant to a
decision even when every observable aspect of the population is known.

## Why late actions still matter

Fix any record $a$ and denote its conditional probability by $q_a$.
Suppose an integrable signed weight $h$ gives
$\mathbb E[h q_a]=0$ for all records. For any later probe $d_i$, add
the sign of action $i$ and sum out the intervening actions. The
[finite-record identity](../RatiSLT/RecordSteps.lean) gives

$$
  \mathbb E[h q_a m_i]=0,\qquad
  m_i=\tanh\!\left(\frac{P d_i}{1+y d_i}\right).
$$

Dividing by $d_i$ and passing to the limit shows that $hP$ has zero
record moments too. Subtract $P d_i$ from $m_i$, divide by $d_i^2$,
and pass to the limit again to get the same result for $-hQ$.
The [remainder estimates](../RatiSLT/SaturatingMoments.lean) justify
both limits for any fixed positive sequence $d_i\le1$ tending to zero.
They use $|\tanh z-z|\le |z|^3$. No divergent sum of squared probes is
needed for this calculation with exact probabilities.

Multipliers preserving all zero record moments form an
[algebra](../RatiSLT/RecordMoments.lean), and
[the two coefficients](../RatiSLT/SaturatingTests.lean) separate
points in the feature space. [SeparatingMoments](../Rati/Learning/SeparatingMoments.lean)
uses Stone–Weierstrass and approximation in integrated absolute error
to extend the result to every integrable function of $V$ for bounded
$h$. Two choices of $h$ yield the main applications.

1. For [two populations](../RatiSLT/PriorSeparation.lean), take the
   difference of their densities relative to $\mu+\nu$. Agreement on
   every record implies agreement on every measurable event of $V$.
2. For [one decision](../RatiSLT/PrefixValue.lean), take the residual
   $g-\mathbb E[g\mid L]$. If the history has no additional value, all
   its record moments vanish. When this residual is a function of $V$
   it must therefore be zero almost surely.

Run `lake build RatiSLTExamples.PopulationValue` for the application
or `bash tools/check_slt.sh` for the combined axiom audit.
