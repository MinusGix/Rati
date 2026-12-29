# How can we tell whether a record ever proves a claim?

Imagine comparing two instruments before buying one. You can specify a million different decisions, their costs and the prior odds in each. The manufacturer supplies the **exact** value of using a single reading on each decision. You can also request the exact output frequencies on a fair source and how much of the variance of the bit the reading explains.

Even with only **six possible readings**, the two instruments can tie on all these tests. One can supply a fresh sample with two readings per requested bit. The other needs more than every fixed multiple of the square of the requested sample size. Both can read an individual bit with error below one in a million.

Here a fixed instrument is used on independent bits at an unknown common bias between zero and one half. We want the law of a whole fresh sample uniformly in that bias. See [the binary recovery theorem](LEARNING_BINARY_RECOVERY.md) for the precise criterion. This guide describes how to measure the missing quantity.

## Try raising the price of a mistake

Let $P_i$ and $Q_i$ be the probabilities of reading $i$ when the bit is false and true respectively. A **certificate** is a reading possible only on true. Its total probability, given true, is $C=\sum_{P_i=0} Q_i$. The linear yield is the smaller of $C$ and the fair survey strength. If the rows differ and $C=0$, a linear supply never suffices.

After seeing one reading, claim true or abstain. Pay one unit for a correct claim, charge $k$ units for a false claim, and give zero for abstention. Add the two conditional expected payoffs, so the result is twice the value for a fair prior. The best score is

$$
G(k)=\sum_i \max(Q_i-kP_i,0).
$$

Evaluate at $k=1,2,\dots$ until two consecutive scores agree. The first score is positive exactly when the rows differ. The repeated score is **exactly $C$**.

Why is it safe to stop? Every term decreases until it hits zero, except for a term with $P_i=0$, which stays constant. Thus $G(k)=G(l)$ for any $k<l$ precisely when $Q_i\le kP_i$ for every $i$ with $P_i>0$. For a finite instrument this must happen eventually. If every positive $P_i$ is at least $d$, one test at $k=1/d$ already gives $C$. [CertificateTest](../Rati/Learning/CertificateTest.lean) proves the threshold, termination and the resulting sample classification.

The equality is between **exact optimal values**. A small change between empirical estimates does not certify an exact zero.

## Why no list chosen in advance works

The [six-label theorem](../Rati/Learning/TagSix.lean) works for any prescribed $0<w<1$. The first instrument needs an asymptotic ratio of at least $1/w$ readings per requested bit, including equality. The second needs $M/N^2\to\infty$. The [agreement statement](../Rati/Learning/TagDecisions.lean) allows any finite action set for each problem. Incorporate its prior into the payoffs.

The construction uses three tags. Independently of the bit, choose a tag and tell the user which one it is. A tag of reliability $r$ also reports a bit which is correct with probability $(1+r)/2$. For each decision, the value at the tag is the sum of two maxima of finitely many affine functions of $r$, one maximum for each reported bit. There is a [common interval](../Rati/Learning/TagInterval.lean) ending at one where all these functions of optimal value are affine. An action optimal at perfect accuracy can break ties using its payoff on the other bit.

Write $r=1-dz$ with $d>0$ small enough to stay in that interval. Use the following [three tags](../Rati/Learning/TagTriple.lean) with $q=(1-w)/(1+3w)$.

| Tag probability | $z$ in the first instrument | $z$ in the second |
|---|---:|---:|
| $w$ | $0$ | $(1-w)/2$ |
| $q$ | $1$ | $1+w$ |
| $1-w-q$ | $1$ | $(1-w)/2$ |

Both columns give $\mathbb E z=\mathbb E z^2=1-w$. The matching mean of $r$ gives identical payoffs on the whole list. The matching second moment of $r$ gives [identical survey strength](../Rati/Learning/TagLink.lean). A fair input produces each report bit with equal probability given its tag. Yet only the first column has any probability at $z=0$. Taking $d$ small makes both instruments arbitrarily accurate. The list is fixed **before** choosing $d$.

A [convexity argument](../Rati/Math/EndpointMixture.lean) gives another version if more tags are allowed. Even the averages of any finite list of functions of reliability continuous at one can be [matched exactly](../Rati/Learning/TagAverages.lean). The indicator of a perfect tag is discontinuous there.

This is consistent with [short tests for decision equivalence](LEARNING_DECISION_TESTS.md). In those tests the reference experiment is known before designing the payoff tables. Here the same list has to work for every pair of instruments.

## What if we can also ask for labeled examples?

Take any finite number $n$ of independent readings on known false bits and the same number on known true bits. Keep all the exact summaries above. The six-label pair can be chosen so that **every randomized test** guessing the instrument, with equal prior odds, has error above any specified $c<1/2$. The pair may be chosen after $n$, even if the test is chosen after the pair.

For estimating $C$, the worst-case mean squared error of the best estimator is **exactly $1/4$**. Always answering $1/2$ gives that guarantee. To see the obstruction, place all reliabilities in $[a,1]$. The total variation distance between the two labeled data laws is at most $n(1-a)$. The two answers to the question about certificates differ by $w$. A two-point lower bound gives worst-case error at least

$$
\frac{w^2}{4}\bigl(1-n(1-a)\bigr).
$$

We can take both $w$ and $a$ arbitrarily close to one. [TagValidation](../Rati/Learning/TagValidation.lean) proves the bounds. This is a failure of a **uniform** sample guarantee. For each fixed finite instrument, every possible false-input label eventually appears with probability one.

What improves with a quantitative assumption? Give every positive $P_i$ a known floor $d>0$. The [calibration guide](LEARNING_CERTIFICATE_CALIBRATION.md) computes exact errors. In one two-label example with 100 true inputs, nine false inputs buy the full value of knowing $P$. Eight leave strictly higher error.

```sh
lake build Rati.Learning.TagValidation Rati.Learning.CertificateTest
lake build examples.Condensation examples.CondensationAudit
```
