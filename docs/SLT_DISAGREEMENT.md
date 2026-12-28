# How often does a latent model change the decision?

An agent compares the posterior expectation of $x^2$, the cost of
deployment, with a fixed price for safety. How often would adding a latent explanation
of the demonstrator's actions change the answer? At the critical odds,
a **single price chosen before seeing the data** can give any desired
limiting reversal probability strictly between zero and one, by tuning
the weight on that explanation.

Use [the null, direct and latent models](SLT_NULL_CHOICE.md) with
prior odds $r:1:\rho_n$ and fixed $r>0$. Under the null the actions
are independent fair coins within a row. The known discount adjustments
satisfy $|d_i|\le1$ and $t=2+\sum_i d_i^2\to\infty$. Write $Y$ for
posterior squared reward with the first two models and $A$ for the
cost with all three. Both use the same actions. A strict reversal
at price $p$ means $Y<p<A$.

This is a sensitivity criterion. Under the null the actual cost of
deployment is zero, so a reversal toward paying for safety increases
the realized cost there.

## The sampling law

Suppose $t\rho_n\to c$ with $0<c<\infty$. Write $Z_t$ for the
[standardized score](SLT_RECORDS.md), $Z\sim N(0,1)$ and

$$
H_r(z)=\frac{\sqrt{\pi/2}}r\,e^{z^2/2},\qquad
B_c(z)=H_r(z)(1+z^2+c/2).
$$

The [joint limit](../RatiSLT/LocalDecision.lean) is

$$
\left(Z_t,\ t\sqrt t\,Y,\ t\sqrt t\,A,\ 1-Y/A\right)
\ \Rightarrow\
\left(Z,\ B_0(Z),\ B_c(Z),\ \frac{c}{2(1+Z^2)+c}\right).
$$

The same $Z$ drives all four coordinates. A more general version
allows the scaled weight to track a continuous nonnegative function
$c(Z_t)$ in probability and allows the null odds to converge in
probability to $r$. The [scaling theorem](../RatiSLT/LocalScales.lean)
also allows different units in the numerator and denominator.

For deterministic $\rho_n$, the [original experiment](../RatiSLTExamples/RecordProfile.lean)
gives three simultaneous conclusions.

* Posterior odds of latent against direct vanish uniformly in every
  possible action record.
* The relative change $1-\mathbb E Y/\mathbb E A$ in mean risk goes to zero.
* The relative change $1-Y/A$ on individual records has a nonconstant
  limiting law. It cannot converge in probability to a constant.

The [mean relative change](SLT_AVERAGES.md) also has a limit. It
remains strictly positive even as the relative change in mean risk
vanishes.

## Optimal price chosen before the record

For a scaled price $s=t\sqrt t\,p$, put

$$
G_c(s)=\Pr\{B_0(Z)<s<B_c(Z)\}.
$$

[Convergence is uniform](../RatiSLT/UniformReversal.lean) over all
real prices, including prices that change with sample size. The
[limiting event](../RatiSLT/LocalPrice.lean) has positive probability
exactly for $s>B_0(0)$ when $c>0$. Its unique maximizer is

$$
s_* = B_c(0)=\frac{\sqrt{\pi/2}}r(1+c/2).
$$

To compute the [maximum](../RatiSLT/OptimalPrice.lean), solve for the
unique $b>0$ satisfying

$$
e^{b^2/2}(1+b^2)=1+c/2.
$$

At $s_*$ the reversal set is $0<|Z|<b$. If the price is lower, its
outer radius shrinks. If the price is higher, write $s=B_c(d)$ for
$d>0$. Then $B_0(d+b)\ge B_c(d)$ and a reversal requires
$d<|Z|<d+b$. Moving a band of fixed width away from zero
[strictly decreases its Gaussian mass](../RatiSLT/NormalBand.lean).

Let $V_n=\sup_p\Pr\{Y<p<A\}$. The supremum is outside the probability.
For $0<c<\infty$,

$$
V_n\to G_c(s_*)=\Pr(|Z|<b)\in(0,1).
$$

A deterministic sequence of prices reaches this limit **if and only if**
$t\sqrt t\,p_n\to s_*$. In contrast, if the agent can set a price after
observing the score, the [midpoint price](../RatiSLT/LocalReversal.lean)
$B_{c/2}(Z_t)/(t\sqrt t)$ makes the probability tend to one.

## Calibration in both directions

To target a limiting probability $\alpha\in(0,1)$ at the best fixed
price, take the absolute normal quantile $\Pr(|Z|<b)=\alpha$ and set

$$
c=2\big(e^{b^2/2}(1+b^2)-1\big),\qquad
\rho_n=c/t,\qquad p_n=B_c(0)/(t\sqrt t).
$$

The weight $c$ is independent of $r$. The price depends on $r$.
For arbitrary deterministic nonnegative odds, the
[inverse result](../RatiSLT/ReversalCurve.lean) gives

| Observed optimal reversal rate | Necessary and sufficient condition |
| --- | --- |
| $V_n\to0$ | $t\rho_n\to0$ |
| $V_n\to\alpha\in(0,1)$ | $t\rho_n\to c$ as calibrated above |
| $V_n\to1$ | $t\rho_n\to\infty$ |

No limit assumption on $t\rho_n$ is needed in the reverse directions.
For each finite sample, increasing the latent weight preserves every
strict reversal that has already occurred. The cost itself can move
either way across different records. The proof uses this monotonicity
of the **event** and calibrates on the compact probability interval.

## Reusable arguments

* [Strict comparisons](../Rati/Learning/DecisionBoundary.lean)
  follow from joint weak convergence when ties have probability zero.
* [Uniformity over prices](../Rati/Learning/UniformPrice.lean) uses
  an increasing bounded transformation and atomless limiting costs.
* [Optimization under uniform convergence](../Rati/Learning/UniformOptimum.lean)
  allows discontinuous finite objectives and unattained suprema.
* [Inverting monotone curves](../Rati/Learning/CalibrationCurve.lean)
  gives uniform approximation on the entire nonnegative half-line
  as well as both endpoint tests.

Run `lake build RatiSLTExamples.RecordProfile` to check the proofs.
