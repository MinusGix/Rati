# What high-probability rates say about averages

In the [discount experiment](SLT_VANISHING.md), first sample the action
record under the true signal $u$. Then draw a parameter $w$ from the
posterior given this record. Write

$$
K(w)=(f(w)-u)^2,\qquad t=2+\sum_i d_i^2.
$$

Assume the prior has finite mass on the parameter region, $f$ is
measurable, $|u|,|f|,|d_i|\le1$, and the sublevel volumes satisfy

$$
\mu\{K\le s\}\asymp s^\lambda(-\log s)^{m-1}
\quad(s\downarrow0).
$$

The following statements are uniform over finite deterministic designs.

* [The joint tail](../RatiSLT/ProbeMoments.lean) satisfies
  $\Pr(tK\ge z)\le A\exp(-\kappa^2 z/16)$, with
  $\kappa=1/(2\cosh^2(1))$.
* If $\lambda>0$, then for every fixed $r\ge0$,
  $\mathbb E[K^r]\asymp t^{-r}$. The same order holds in probability
  for the [conditional posterior moment](../RatiSLT/ProbeExpectation.lean).
  The constants may depend on the prior, the signal, the truth and $r$.
* [For the uniform square](../RatiSLTExamples/ExpectedCosts.lean) at
  $x=0$, the expected posterior mean of $x^2$ is of order $1/t$ with
  known mismatch and $1/\log t$ with a shared unknown amplitude.

The exponential bound concerns the signal. A coordinate can be much
less certain when many parameters give the same signal.

## Lower bounds by weighting

[Weighting the prior by $K^r$](../RatiSLT/LossWeight.lean) changes
$(\lambda,m)$ to $(\lambda+r,m)$ when $\lambda>0$. Choose a fixed $c>1$
large enough that at most half the volume of $\{K\le s\}$ comes from
$\{K\le s/c\}$ at small $s$. This is possible because the ratio of the
model scales tends to $c^{-\lambda}$. On the outer shell the weight
is at least $(s/c)^r$, and on the full sublevel it is at most $s^r$.

For any nonnegative cost with a weighted sublevel law, the pathwise
lower bound holds on the event $S^2\le 2t$, where $S$ is the centered
score. Its second moment is at most $t$, so the event has probability
at least $1/2$. This gives the same lower order in expectation.

## Upper bounds by tilting

For a likelihood ratio $F$ satisfying

$$
e^{-D-CtK}\le F\le e^{D-ctK},
$$

the [posterior envelope](../RatiSLT/MeanLoss.lean) gives a uniform bound
on the posterior mean of $\exp(ctK/2-2D)$. Indeed the tilted numerator
is at most $e^{-D}$ times a Laplace integral at scale $ct/2$. The
denominator is at least $e^{-D}$ times a Laplace integral at scale $Ct$.
Their ratio is bounded independently of $D$ and $t\ge2$.
Using $x\le e^x$ gives $ct\,\mathbb E[K\mid\text{data}]/2\le2D+A$.

For the probes, $c=\kappa/2$ and $D=S^2/(2\kappa t)+8\kappa$.
The first moment of $D$ suffices for the mean squared signal error.
To control larger losses, take a fraction $\kappa/4$ of the tilt.
The remaining random factor is a constant times $\exp(S^2/(4t))$.

[The score identity](../RatiSLT/ScoreTails.lean) uses the full real
signal family. Summing the likelihood ratio at $u+\theta$ under the
law at $u$ gives

$$
\mathbb E_u e^{\theta S}
= \exp D_{\rm KL}(P_u\Vert P_{u+\theta})
\le \exp(B\theta^2/2).
$$

Integrating this inequality against a Gaussian weight and completing
the square gives $\mathbb E_u\exp(S^2/(4t))\le\sqrt{2}$. This controls
the posterior exponential moment even after averaging over all data.
For the latent reward, the [coordinate inequality](../RatiSLTExamples/ProductRecovery.lean)
with $\delta=t^{-1/4}$ converts the product moment bound to the desired
logarithmic upper bound.
