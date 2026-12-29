# A common score for nearby populations

In the [retained sign model](SLT_RECORD_INFORMATION.md), a fraction
$v$ of people have low signal. The record law of a single high or
low person is $p_i$ or $q_i$ at design point $i$. Write $P_v$ for
the full sampling law and $N_i$ for the number of people.
The log likelihood of an alternative fraction $s$ against zero is

$$
 \ell_s(X)=\log\frac{P_s(X)}{P_0(X)}.
$$

A KL estimate gives the mean when $X\sim P_s$. Here the sampling
fraction can differ from the alternative, and the approximation
retains the fluctuation of the likelihood.

## A finite error estimate

Couple $X\sim P_v$ with $X_0\sim P_0$. For each person start with
a high-signal record. With probability $v$ replace it by a fresh
low-signal record. Make all pairs independently. Define

$$
 Z=\sum_{i,j}\left(\frac{q_i(X_{0,ij})}{p_i(X_{0,ij})}-1\right),
 \qquad
 J=\sum_i N_i \,\mathbb E_{p_i}\!\left[(q_i/p_i-1)^2\right].
$$

The score $Z$ has mean zero and variance $J$. For retained signs,
$J=\sum_i N_i[(1+4\sinh^2 d_i)^{m_i}-1]$. The
[approximation](../RatiSLT/CoupledLikelihood.lean) uses the same
coupling for **all** $0\le s\le1/2$ at the specified $0\le v\le1$.

$$
 \mathbb E\left|\ell_s(X)-sZ-Js(v-s/2)\right|
 \le \sqrt{H s^2(v+s^2)}+H s^2(v+s).
$$

For arbitrary positive finite endpoint laws the
[panel theorem](../RatiSLT/MixtureExpansion.lean) allows

$$
 H=256\sum_i N_i\left(\mathbb E_{p_i}[(q_i/p_i)^5]-1\right).
$$

For retained signs with $\sup_i m_i d_i^2<\infty$,
[`contamination_score`](../RatiSLTExamples/ContaminationScore.lean)
allows $H=KJ$ with a single constant at every horizon. If both
fractions are at most $r\le1/2$, the error is at most
$\sqrt{2KJr^3}+2KJr^3$. This goes to zero when $Jr^3\to0$,
including the scale $r=O(\sqrt{\log J/J})$.
The [finite Bayes risk bounds](SLT_FINITE_PROFILE.md) use this
coupling to compare decisions under different sampling fractions.
For rare endpoint mistakes the [observed likelihood](SLT_PROTECTION_FLOOR.md)
instead gives a pathwise score constraint under the pure population.

The score depends on the reference sample in a proof coupling.
It need not be computable from the learner's data alone.

## Why the errors add

* The [fifth moment bound](../RatiSLT/FifthRatio.lean) controls
  the second, third and fourth score moments, even under a
  different sampling fraction. Subtracting one makes the bound
  vanish when the two endpoint laws agree.
* For one person, the [bias](../RatiSLT/MixtureLogBias.lean) is
  cubic near zero. In the [coupling](../RatiSLT/MixtureCoupling.lean),
  the squared error is of order $s^4$ on the common record and
  $s^2$ on the refreshed record, which has probability $v$.
* [Products](../RatiSLT/ProductScore.lean) add the biases and
  centered second moments of the discrepancies. They also add the
  [fourth cumulants](../Rati/Learning/ProductFourth.lean).
  The resulting [fourth moment bounds](../RatiSLT/QuadraticScore.lean)
  are $\mathbb E Z^4\le H+3J^2$ and
  $\mathbb E_v(\ell_s-\mathbb E_v\ell_s)^4\le(H+3H^2)s^4$.

The result bounds the mean absolute error for each alternative
with a common coupling. An expected supremum over alternatives
would be a stronger assertion.
