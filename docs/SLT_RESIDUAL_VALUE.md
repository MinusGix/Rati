# What are the actions worth after learning the product?

Imagine two people trying to predict a reward. One is told the exact
product of reward and discount-error amplitude. The other watches the
demonstrator. In the middle regime, the product determines everything
the observer can learn **exactly**. Yet the observer can achieve
strictly smaller expected squared error.

## The experiment

Draw a signed reward $x$ and a positive amplitude $y$ once. They can
be dependent. The [saturating model](SLT_RESPONSE.md) uses probe
$d_i=i^{-\alpha}$ for $i=1,2,\ldots$ and action log odds
$2xy d_i/(1+y d_i)$. Write $P=xy$ and $S$ for the complete action
stream. For a reward score $g(x)\in[0,1]$, let $R_Z$ be the minimum
expected squared error of a report based on $Z$. The expectation
averages over both the prior and the actions. A threshold indicator
$g(x)=1_{\{x>t\}}$ makes this the Brier risk of predicting that event.

[RewardValue](../RatiSLTExamples/RewardValue.lean) proves the following.

* With $1/4<\alpha\le1/2$, for **every nondecreasing reward score**
  that is not already a function of $P$ almost surely,

  $$
       0 < R_S < R_P.
  $$

  Even giving the first action to the person who knows $P$ strictly
  improves their risk. This last fact holds for every exponent.
* For all sufficiently large $n$, the ordinary posterior report from
  $n$ actions has lower risk than **every** unit-valued product-based
  report. One time threshold works for all competitors. It may depend
  on the prior and the task.
* A prior with any two-dimensional density component leaves every
  strictly increasing score unresolved given $P$. One example for
  $|x|\le1$ is $(x+1)/2$. Undoing this affine scaling multiplies
  squared errors by four. This covers estimation of the signed reward
  itself and, by further scaling, the immediate reward gap.
* The sign question $x>0$ has zero limiting risk through $\alpha=1/2$
  because the product gives the answer. Above $1/2$, if both answers
  have positive prior probability, then for every $n\ge1$,

  $$
       0 < R_S \le R_{S_{1:n}} < R_{\rm prior}.
  $$

  The first action already gives a strict gain over the best constant
  forecast. No amount of additional data removes all error.

For bounded response coefficients, [population identification](SLT_POPULATION.md)
extends the strict gain to nonmonotone scores, with a finite witness
that can depend on the task.

These comparisons concern expected losses. A particular action can
still move a forecast away from the truth. For contrast, the
[precision results](SLT_PRECISION.md) give vanishing coverage for every
shrinking reward interval above $1/4$ under a joint density.

## How a single action certifies improvement

Write $q(w)=\Pr(S_1=+1\mid w)$, where $w=(x,y)$. At a fixed product,
the half log odds are $P/(1+y)$. For two draws with $xy=x'y'=P$,

$$
  \frac{P}{1+y'}-\frac{P}{1+y}
     = \frac{yy'(x'-x)}{(1+y)(1+y')}.
$$

Thus $q$ increases with $x$ within each product class, including on
the negative side. When two rewards give different scores, their
first-action probabilities differ in the same direction.

More generally, let $L$ be any parameter label, $b=\mathbb E[g\mid L]$,
and $Y(S)\in[0,1]$ a measurable test with sampling mean
$q(w)=\mathbb E[Y(S)\mid w]$. For observations $Z$ from which $b$ and
$Y$ are available, [ResidualValue](../RatiSLT/ResidualValue.lean)
proves

$$
  R_L-R_Z \ \ge\ 4\big(\mathbb E[q(w)(g(w)-b(w))]\big)^2 .
$$

Use the [conditional resampling law](../RatiSLT/LabelResampling.lean)
to draw $w'$ independently from the prior given $L(w)$. The right-hand
side equals

$$
  \big(\mathbb E[(q(w)-q(w'))(g(w)-g(w'))]\big)^2.
$$

Both draws have the original prior, share the label, and disagree on
$g$ with positive probability exactly when $g$ does not factor through
$L$. The [ordered test criterion](../RatiSLT/OrderedValue.lean) now
gives strict improvement. We can take $Z=(P,S_1)$, or the full stream
when the stream reveals $P$.

## When is a label enough?

Suppose $L$ is recoverable from the full stream of a general
[history model](../RatiSLT/HistoryModel.lean). Let $q_a(w)$ be the
probability of a particular finite prefix $a$ given $w$.
[PrefixValue](../RatiSLT/PrefixValue.lean) gives exact tests.

* **One target.** $R_S=R_L$ if and only if
  $\mathbb E[q_a(g-b)]=0$ for every prefix $a$ of every length.
  A single nonzero moment witnesses strict improvement and gives a
  quantitative lower bound.
* **All unit targets.** Equality for every target is equivalent to
  every $q_a$ being a measurable function of $L$ almost surely.
  To test necessity, choose $g=q_a$. The risk gain for that target is
  at least $4R_L^2$.
* **Finite decisions.** [HistoryRisk](../RatiSLT/HistoryRisk.lean)
  proves that the finite likelihood formula gives risks decreasing
  to $R_S$. The [quadratic projection](../RatiSLT/QuadraticDecision.lean)
  and [label](../RatiSLT/LabelRisk.lean) results identify the risk
  difference with the mean squared difference of the two optimal
  reports.

Run `lake build RatiSLTExamples.RewardValue` for the application or
`bash tools/check_slt.sh` for the full SLT build and axiom audit.
