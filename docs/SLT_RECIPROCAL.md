# Calibrating the latent learner by a reciprocal price

At [critical decay](SLT_CRITICAL_PRICES.md), discarding the later terms
in a price expansion can change almost every decision on a long prefix.
There is a simple way to restore agreement. For each positive absolute
score cutoff $a$, put $b=g(a)=2\,\mathbb E\log|a+N|$ with $N$ standard
normal. Use

$$
\text{direct price}=\frac{1+a^2}{t},\qquad
\text{latent price}=\frac{1}{\log t-b}.
$$

On almost every history the fraction of disagreements, including all
ties, tends to zero by **ordinary count**. Each learner can still have
[every subsequential deployment frequency](SLT_RUNS.md) at the
inverse-square-root schedule.

## Which price works?

For $d_j=1/\sqrt j$, [`critical_reciprocal`](../RatiSLTExamples/ReciprocalPrices.lean)
compares two latent prices with the same direct price. Each entry gives
the set of subsequential limits of the ordinary fraction of disagreements
or ties. The statements hold simultaneously for every fixed $a>0$.

| Latent price | $g(a)=0$ | $g(a)\ne0$ |
|---|---|---|
| $1/\log t+g(a)/(\log t)^2$ | $\{0\}$ | $[0,1]$ |
| $1/(\log t-g(a))$ | $\{0\}$ | $\{0\}$ |

There is [exactly one](../RatiSLTExamples/ReciprocalPrices.lean)
positive $a$ with $g(a)=0$. Both prices there equal the
[leading price](SLT_LATENT_PRICE.md). The zero cutoff $a=0$ is
different. Both learners eventually choose safety at their two-term
prices. The reciprocal result above requires $a>0$.
At zero the [original reciprocal price](SLT_ORIGIN.md) gives the
full interval of frequencies. A correction to the numerator restores
agreement while leaving the direct price unchanged.

## Precision and feedback

Fix any predictable bounded plan in the [zero-signal experiment](SLT_ANYTIME.md).
There is one event of probability one on which these results hold
whenever, eventually on the realized path,

$$
0<A\le (i+1)d_{i+1}^2\le B<\infty.
$$

The [two constants](../Rati/Learning/HarmonicOrder.lean) can depend
on the path. The mismatches can change sign and magnitude. Information
$t_i=2+\sum_{j=1}^i d_j^2$ necessarily diverges, and multiplying the
number of observations by a fixed factor adds a bounded amount of
information.

Vary the inverse price level to $b+c/t^r$. For large $t$, the latent
price is $1/(\log t-b-c/t^r)$. With $a>0$ fixed, [the power
comparison](../RatiSLT/PricePowers.lean) gives

| Condition | Ordinary count |
|---|---|
| $r>1/2$, any $c$ | Fraction of disagreements or ties tends to zero |
| $0<r\le 1/2$, $c<0$ | Direct deployment alone has all subsequential frequencies |
| $0<r\le 1/2$, $c>0$ | Latent deployment alone has all subsequential frequencies |

In the last two rows the opposite reversal eventually disappears.
At $r=1/2$ the [slope matching rule](SLT_TANGENT.md) gives the
result for each fixed $a>0$. It also gives the shift in direct price
needed to recover agreement. The event for the converse can depend on $a$.

There is also a uniform robustness result. Use prices
$u/t$ and $1/\max(1,\log t-v)$. The cap keeps the price in range
for large $v$ since the posterior cost is strictly between zero
and one. For each fixed cutoff the cap is eventually inactive for
bounded $v$. Let $1/2<q<1$ and allow

$$
|u-(1+a^2)|\le t^{-q},\qquad |v-g(a)|\le t^{-q}.
$$

[`HarmonicPath.robust`](../RatiSLT/ReciprocalDecision.lean) bounds
the fraction of indices at which **any** such errors could cause a tie
or disagreement. It tends to zero uniformly over $a\ge\delta$ for any
$\delta>0$. The perturbations may vary from one index to the next.
The cutoff is shared by the whole prefix. A
[shrinking lower bound](../RatiSLT/ProbeMargins.lean) also works if
we count only indices with $a\ge t_i^{-s}$ and $s+1/2<q$.

## Why ordinary counts become possible

* The [inverse price approximation](../RatiSLT/InversePrice.lean)
  and [margin inequality](../RatiSLT/PriceMargin.lean) force every
  late exception into the thin band
  $\big||Z_i|-a\big|\sqrt{t_i}(\log t_i)^2\le1$,
  where $Z_i$ is the standardized score.
* On a fixed length interval of the information clock, the
  [local grid](../Rati/Learning/HuberLocalGrid.lean) has spacing
  $1/k$ with $k$ the integer part of the starting clock.
  The [smoothed absolute value](../Rati/Learning/HuberLocalCount.lean)
  bounds the **total** information arriving in any such band, for a
  signed cutoff, by $6(5+8C)/\log k$ eventually on intervals of
  length at most $C$. The [probability bound](../RatiSLT/ProbeLocalGrid.lean)
  uses the same fair law for each predictable transform.
* Keep the counts from $\lfloor n/K\rfloor$ to $n$ for any fixed
  integer $K>1$. This interval has bounded information length.
  Each count has weight at most $d_{i+1}^2/A$ after normalization
  by $n$. The [transfer argument](../Rati/Learning/LocallyRare.lean)
  makes this part negligible. The earlier counts contribute at most
  $1/K$, which can be made arbitrarily small.
