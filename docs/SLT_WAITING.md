# How long must a safe sign decision wait?

A learner must choose the sign of a reward contrast $x$ from independent
actions with log odds $2x i^{-b}$ at ages $i=1,2,\ldots$. It can wait
or give a sign after any prefix. The probability of **ever giving a wrong
sign** must be at most $\delta$, where $0<\delta<1/2$. Both signs are
allowed arbitrarily close to zero. Let $T$ be the first time it gives
an answer, including $\infty$ if it never does.

At speed $1/2$, even a signal of magnitude one can require an
**infinite mean waiting time**. The same rule can still terminate
almost surely at every nonzero signal through that speed.

## The moment cutoff

For any $0<|x|\le1$, $b\ge0$, and $p>0$, [Lean proves](../RatiSLTExamples/SignMoments.lean)
the following classification.

| Speed | Can a safe rule stop almost surely? | When can it have finite $E[T^p]$? |
| --- | --- | --- |
| $0\le b<1/2$ | Yes | Every $p>0$ |
| $b=1/2$ | Yes | Exactly $p<x^2/2$ |
| $b>1/2$ | No | No $p>0$ |

The impossibilities hold even if the rule knows the true speed and
needs to be safe only at that speed. One [rule](../RatiSLTExamples/SignStopping.lean)
per error budget achieves every attainable moment simultaneously,
without the speed or a positive lower bound on $|x|$. At $x=0$,
neither sign is required. The guarantee on nearby signals forces
the chance of **any** answer under fair actions to be at most $2\delta$.

For example, at $x=1/2$ and $b=1/2$ the rule can have finite
$E[T^{1/10}]$. Every safe rule has infinite $E[T^{1/8}]$.
At $b=0.49$ the same procedure has finite moments of all positive
orders at this signal. These are results at fixed truths, with no
uniform bound on the size of those moments.

## The optimal leading exponent

Write $u_i=x i^{-b}$, $B_n=\sum_{i\le n}i^{-2b}$ and

$$
D_n=\mathrm{KL}(P_0^{(n)}\,\Vert\,P_u^{(n)})
=\sum_{i\le n}\log\cosh u_i .
$$

The order of the laws matters. This divergence measures how unlikely
a typical fair history would be under the signal.

* [Every safe rule](../RatiSLTExamples/SignFair.lean) satisfies
  $P_u(T>n)\ge c\exp(-D_n)$ for all sufficiently large $n$,
  with $c>0$ depending on the rule and signal path.
* For every $n\ge1$, $0<|x|\le1$ and $0\le b\le1/2$, the
  [grid rule](../RatiSLTExamples/SignTail.lean) satisfies

$$
P_u(T>n)\le
\exp\left(-D_n+(19+2|\log\delta|)|x|
\sqrt{B_n(1+\tfrac12\log B_n)}\right).
$$

Thus $-\log P_u(T>n)/D_n\to1$ for this rule whenever $x\ne0$
and $b\le1/2$ ([exponent and termination](../RatiSLTExamples/SignExponent.lean)).
For $b=0$ the divergence is $n\log\cosh x$. For $0<b\le1/2$
it is [asymptotic to](../RatiSLTExamples/SignPowers.lean) $x^2 B_n/2$.
At $b=1/2$ this gives $P_u(T>n)=n^{-x^2/2+o(1)}$.
The exponent alone would leave the endpoint moment unresolved.
The lower bound and $D_n\le x^2(1+\log(n+1))/2$ force divergence
also at equality.

## Where the bounds come from

**Lower bound.** Continuity of prefix probabilities lets the signal
approach zero from both directions. Under fair actions, the probability
of ever announcing either given sign is at most $\delta$. Put
$r=P_0(T=\infty)>0$. Choose $k$ with $P_0(T>k)<3r/2$. Keep the
first $k$ actions and flip every subsequent sign through $n$.
Both records have equal fair probability. The chance both are still
waiting at $n$ is at least $2P_0(T>n)-P_0(T>k)>r/2$. On one record
the suffix contribution to the log likelihood ratio is nonnegative.
The first $k$ actions can cost at most $\sum_{i\le k}|u_i|$.
This [reflection argument](../RatiSLT/BinaryReflection.lean)
works for every sequence of real binary predictors.

**Upper bound.** For each sign $z\in\{-1,1\}$ and positive integer
$s\le n+1$, try the models

$$
v_i=\frac{z}{s}i^{-k/s^5},\quad 0\le k\le s^5,
\qquad
\eta_s=\frac{\delta}{s(s+1)(s^5+1)} .
$$

Announce a sign when one of its likelihood ratios against fair actions
reaches $1/\eta_s$. Use the positive sign on ties. The [crossing
bound](../RatiSLT/BinaryAlarm.lean) charges at most $\eta_s$ over all
time for each test on the wrong side. These charges sum to $\delta$
for one sign. The search is finite at each horizon and can be large.
The proof concerns statistical efficiency.

For the delay bound, analyze the level just above
$\sqrt{B_n/(1+\log B_n/2)}$. The [mesh](../RatiSLTExamples/SignGrid.lean)
then approximates the signal shape up to relative error $1/s$.
If its test has not fired, the matched score is bounded. Changing
measure leaves a squared approximation cost and a
[threshold penalty](../RatiSLTExamples/SignBalance.lean). The
learner does not need $B_n$ to pick a level.

## Reusable results

The [moment formula](../Rati/Learning/PassageMoments.lean) applies to
any prefix event on a countable observation alphabet and any stream
law. It uses the nonnegative integral, so never stopping on a set of
positive probability always gives an infinite positive moment. For
$p>0$ and a probability law,

$$
E[T^p]=\sum_{n\ge0}((n+1)^p-n^p)P(T>n).
$$

Finiteness is [equivalent](../Rati/Learning/PassagePowers.lean) to
summability with weights $(n+1)^{p-1}$. [Polynomial tail tests](../Rati/Learning/PassageRates.lean)
give both sides of the cutoff. The [binary KL limit](../RatiSLT/BinaryCurvature.lean)
requires only $u_i\to0$ and $\sum_i u_i^2=\infty$.

See also [safe irreversible decisions](SLT_STOPPING.md) and
[fixed-horizon risk with unknown speed](SLT_SPEED_BANDS.md).
