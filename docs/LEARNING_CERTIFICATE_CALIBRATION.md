# How much should we trust a label we have never seen?

A sensor produces one of finitely many labels. On a false bit it has law $P$, on a true bit law $Q$. We would like to know

$$
C=\sum_{i:P_i=0} Q_i,
$$

the chance that a true bit produces proof that it was true. This is one of the [two numbers needed to price a fresh sample](LEARNING_BINARY_RECOVERY.md). Estimating $C$ and deciding whether it is **exactly** zero are different problems.

Take $m$ readings on known false inputs and $n$ on known true inputs. All draws are independent. Assume that if $P_i>0$ then $P_i\ge d$, with $0<d\le 1/2$. There is no restriction on $Q$. The error below is expected squared error, maximized over the allowed pairs of laws. Without a floor, the [best uniform guarantee](LEARNING_CERTIFICATE_TESTS.md) is $1/4$ at every finite sample size.

## A small design problem with an exact solution

Suppose there are two possible readings, every nonzero $P_i$ is at least $1/2$, and we have **100 true examples**. How many false examples should we buy?

| False examples | Best worst-case squared error | A rule attaining it |
|---|---:|---|
| $0\le m\le 7$ | $1/(1+2^{m/2})^2$ | Discount the fraction of true examples whose label was missing on false |
| $m=8$ | $1/289$ | Use a corrected count |
| $m\ge 9$ | $1/484$ | Treat the observed false labels as the entire support, then use the minimax coin rule |

The [whole curve is a theorem](../Rati/Learning/CertificateHundred.lean). At eight, when both labels have already appeared on false, return zero. Otherwise count how many true examples report the other label. If the count $k$ is zero, return zero. If it is positive, return $1/17+(15/17)(k/100)$. The single correction at zero is important. The [risk calculation](../Rati/Learning/CertificateCorrection.lean) works for every underlying bias.

The ninth false example brings the error all the way down to what could be achieved if $P$ were known exactly. Additional false examples have zero minimax value at this design. This conclusion is about the worst case. An individual sensor can be easier to calibrate.

Allow just **one more label** and the conclusion reverses. With three or more possible readings [every finite false sample](LEARNING_CERTIFICATE_LABELS.md) leaves a strict gap above $1/484$. The same guide gives a formula for the leading error that works even when the number of labels grows.

## The prices of the two sources of uncertainty

Let $q=(1-d)^m$ be the largest probability of missing one possible label. Write $w=1/(1+\sqrt q)$. Consider a finite alphabet with at least two labels.

### If the true-input law is known

Add up the $Q$ probabilities of the labels which did not appear in the false sample and multiply by $w$. The [exact minimax error](../Rati/Learning/CertificateMinimax.lean) is

$$
R_-=(1-w)^2=w^2q=\frac{q}{(1+\sqrt q)^2}.
$$

A label impossible on false gets weight $w$ in place of one. A possible label incorrectly gets weight $w$ with probability at most $q$. The [two costs balance](../Rati/Learning/CertificateEstimate.lean). Taking a weighted average under $Q$ can only reduce the error bound. For necessity, make $Q$ put all its mass on one label. Give that label probability either zero or $d$ on false. When all $m$ readings are the other label, any answer $z$ costs at least $\max\{(1-z)^2,qz^2\}$ in one of the two worlds.

### If the false-input law is known

We need only its support. Count the $k$ true examples with a label outside the support. For $n>0$ use

$$
\widehat C=\frac{k+\sqrt n/2}{n+\sqrt n},
\qquad R_+=\frac{1}{4(1+\sqrt n)^2}.
$$

This is the classical minimax estimator for a binomial proportion. [Hodges and Lehmann](https://www.jstor.org/stable/2236900) and [Stoye, Example 1](https://stoye.economics.cornell.edu/docs/ARE.pdf#page=18) give historical context. The [reduction in both directions](../Rati/Learning/CertificateCoin.lean) includes a two-label experiment with any chosen coin bias.

There is a short way to see the lower bound without integrating a prior. Given a full word $W$ of $n$ coin tosses, let $s(W)=(k+a)/(n+a+b)$ for any positive $a,b$. For every function $g$ of the word there is a bias $t$ strictly between zero and one where

$$
\mathbb E_t\big[(s(W)-t)g(W)\big]=0.
$$

Apply [Rolle's theorem](../Rati/Math/WeightedRolle.lean) to $t^a(1-t)^b\mathbb E_t g$. Differentiate the finite product for each word. [CoinStationary](../Rati/Learning/CoinStationary.lean) checks this calculation. Taking $g=f-s$ for any competing rule $f$, its error at that bias is the error of $s$ **plus** the mean square of their difference. Every word has positive probability. When $a=b=\sqrt n/2$ the risk of $s$ is constant, which proves [uniqueness and optimality](../Rati/Learning/CoinMinimax.lean) even among estimators that use the ordering of the data.

## Two finite samples

Every uniform guarantee costs at least $\max\{R_-,R_+\}$. Replacing the known $Q$ probabilities by frequencies costs [at most](../Rati/Learning/CertificateSamples.lean) $R_-+w^2/(4n)$. Two results say when one source of uncertainty can be ignored in the worst case.

* **Any finite alphabet with at least two labels.** If $2nq\ge 1$, the exact error is $R_-$. The discounted empirical fraction attains it. This is a [sufficient condition](../Rati/Learning/CertificatePlateau.lean). Conditional on the false sample, let $Z$ be the true probability of all unseen labels. Then $C\le Z\le1$ almost surely and $\mathbb E Z\le C+q(1-C)$. The conditional error $(wZ-C)^2+w^2 Z(1-Z)/n$ is convex in $Z$. A line through its endpoint values, or a constant if it slopes down, gives the result.
* **Two labels, $m,n>0$.** The error $R_+$ is achievable [if and only if](../Rati/Learning/CertificateOracle.lean)
  $$
  (1-d)^m(1+2\sqrt n)^2+d^m\le 1.
  $$
  The optimal coin rule is forced on each constant false sample. If both labels are seen on false, report zero. The largest remaining error comes from a false row of probabilities $1-d,d$ and a true row concentrated on the rarer label. For $d=1/2$ and $n=100$, the test becomes $2^m\ge442$.

These conditions leave intermediate sample sizes. For two labels a [corrected rule](../Rati/Learning/CertificateOverlap.lean) covers some of them, including eight in the worked example. We do not have a formula for the exact finite error for all $d,m,n$.

```sh
lake build Rati.Learning.CertificateHundred Rati.Learning.CoinMinimax
lake build examples.Condensation examples.CondensationAudit
```
