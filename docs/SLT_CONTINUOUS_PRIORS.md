# Which posteriors concentrate as irrationality vanishes?

A demonstrator has an unknown signed reward parameter $x$ and an
unknown positive mismatch amplitude $y$. Draw them once from a joint
prior $\nu$. Use the [saturating discount](SLT_RESPONSE.md) and retain
all actions. At time $i\ge1$ the probe is $d_i=i^{-\alpha}$ with
$\alpha>0$. The conditional log odds of the positive action are

$$
2 f(d_i) = 2 x \frac{y d_i}{1+y d_i}.
$$

**With a joint density, the reward posterior concentrates exactly
through $\alpha=1/4$. With known nonzero amplitude it can do so through
$\alpha=1/2$.** This is a difference in which variables can be recovered
under the prior. The likelihood formula and the action protocol stay fixed.

## What a posterior can learn

Let $g$ be a measurable target. Concentration means weak convergence
of its posterior distribution to the point mass at $g(x,y)$, almost
surely along actions at prior-almost every draw of $(x,y)$. For every
probability prior the following [classification](../RatiSLTExamples/SaturatingPosterior.lean)
is exact. For a real target the posterior concentrates iff $g$ is a
measurable function of the indicated data up to a prior-null set.

| Decay exponent | Exactly recoverable data | Consequences for $y>0$ |
| --- | --- | --- |
| $0<\alpha\le 1/4$ | $(xy,xy^2)$ | Recovers $x$ even at zero and both parameters off $x=0$. |
| $1/4<\alpha\le 1/2$ | $xy$ | Recovers the reward sign. Magnitude depends on the prior. |
| $1/2<\alpha$ | A constant | Only prior-almost-sure constants are learned exactly. |

At either critical exponent the relevant sum is harmonic and still
diverges. Both coefficient statements hold even if the prior allows
zero amplitude. When $xy=0$ the action law is fair for every pair on
that axis, so recovering the two coefficients need not recover the pair.

For example, with a known amplitude $y=c\ne0$, division by $c$ decodes
the reward in the middle regime. More generally a prior supported on
$x=b(xy)$ for measurable $b$ suffices there. For any proposed decoder
the graph $x=b(p)$ has area zero in $(p,x)$ coordinates by Fubini.
Taking its preimage under $(x,y)\mapsto(xy,x)$ preserves null sets
because for each $x\ne0$ the map $y\mapsto xy$ is a nonzero scaling.
The [diffuse-prior proof](../RatiSLTExamples/DiffuseReward.lean)
therefore rules out reward consistency even for a mixture containing
a nonzero two-dimensional component, assuming $y\ne0$ almost surely.
Under absolute continuity with respect to area, the same sharp
quarter-power threshold holds for amplitude and for the pair.

Exact learning is a stringent criterion. Other features can retain
decision value without concentrating. See the [finite reward
example](SLT_RESPONSE.md) for strict bounds on this residual information.
The [limiting posterior and precision results](SLT_PRECISION.md)
characterize which events retain positive probability and show why
small reports fail for an observer with a diffuse prior.

## From actions to posterior distributions

The [model](../RatiSLT/HistoryModel.lean) has a prior $\nu$ on a
measurable space $W$, finite record probabilities $p_n(a\mid w)$
and a compatible law $P_w$ of the binary stream $S$. Measurability
of [prefix probabilities](../Rati/Learning/StreamKernel.lean)
gives a measurable kernel of stream laws. The joint law is
$\nu(dw) P_w(ds)$. This preserves dependence caused by drawing the
parameter once and by feedback in the probes.

For integrable real $g$, the existing RatiSLT posterior report

$$
  \frac{\int g(w) p_n(a\mid w)\,\nu(dw)}
       {\int p_n(a\mid w)\,\nu(dw)}
$$

is the conditional expectation given the first $n$ actions. The proof
treats zero marginal likelihood separately. Both unnormalized integrals
then vanish, and the record has joint probability zero.

* [PosteriorRecovery](../RatiSLT/PosteriorRecovery.lean) proves
  almost sure and $L^1$ convergence to the conditional expectation
  given the whole stream. `Reveals` means one measurable readout of
  the stream recovers the target. `Learns` means posterior-mean
  consistency. For integrable measurable real targets these are equivalent.
* [ConditionalLawLimit](../Rati/Learning/ConditionalLawLimit.lean)
  proves almost sure weak convergence of conditional laws for a
  general increasing sequence of observations. A countable algebra
  containing a topological basis gives simultaneous convergence of
  event probabilities on one full-measure set. The portmanteau theorem
  then gives weak convergence.
* [HistoryPosterior](../RatiSLT/HistoryPosterior.lean) applies this to
  action histories and identifies the limiting distribution with the
  conditional law given the stream. [PosteriorConcentration](../RatiSLT/PosteriorConcentration.lean)
  proves that concentration is equivalent to `Reveals`, including for
  unbounded targets without moment assumptions. This works in particular
  for nonempty Polish target spaces with their Borel sigma algebras.

These are joint-law statements. They do not assert consistency at every
fixed truth for an arbitrarily chosen prior. A point prior on the wrong
reward illustrates why that stronger conclusion could fail. The
[derivative estimators](../RatiSLT/LogitEstimator.lean) themselves
work at each fixed analytic truth under the stated visibility conditions.

## When feedback changes what is observable

Let the half log odds be $f_w(d)$, measurable in $w$ for each input
and analytic at zero for almost every $w$. The known strategy can
select each input using the earlier actions. Suppose the inputs tend
to zero almost surely at almost every truth. Order $k$ is visible on
a given stream when $\sum_i d_i^{2k}=\infty$. At every order the
[observed data](../RatiSLT/ResponseHistory.lean) record a visibility
flag and, if visible, the limiting estimate of $f_w^{(k)}(0)$.

For a standard Borel parameter space the [adaptive criterion](../RatiSLT/ResponseIdentification.lean)
says one measurable decoder of these random data must work on almost
every joint draw, and that this is sufficient. To see necessity, if
two stream laws are singular, take the first derivative where the
responses differ. That order is visible almost surely under the first
law. A rational interval around the first derivative value excluding
the second gives a separating test, requiring visibility as well as
membership in the interval.

There are only countably many tests. Thus on a single full-measure
set, two equal summaries imply that the corresponding stream laws
overlap. A perfect readout must agree at such truths. Conditioning on
the summary turns this agreement into a measurable decoder. This
[separation argument](../RatiSLT/SeparatingHistory.lean) does not
require overlap to be transitive. A deterministic label can also be
handled by [resampling conditionally](../RatiSLT/ConditionalIdentification.lean)
or by a [reference kernel](../RatiSLT/RecoverableLabel.lean).

For a [power schedule](../RatiSLTExamples/PowerPosterior.lean), the
visible orders are exactly $\alpha k\le1/2$. The random summary reduces
to a finite list of Taylor derivatives of the true response. There is
no assumption of global analyticity or a discrete parameter prior.

Run `lake build RatiSLTExamples.DiffuseReward` for the worked example
and `bash tools/check_slt.sh` for the combined audit.
