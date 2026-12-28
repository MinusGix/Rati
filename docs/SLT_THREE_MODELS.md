# Which records matter after adding a latent model?

In the [binary experiment](SLT_VANISHING.md) at true reward zero,
keep just the records with $Z_t^2\le\frac14\log t$. These are almost
all action records under the data law. When the null and direct
models have equal prior weight, they carry **one eighth** of the mean
posterior squared reward. Give an additional model with unknown
response multiplier the same prior weight. Now those very records
carry **one half** of the mean squared reward.

The [example](../RatiSLTExamples/ThreeModels.lean) proves both
limits on the same sample. The one-half limit holds for every fixed
positive power of absolute reward in the three-model experiment.
These statements concern fractions of two different means.
Within the same three-model posterior, the [signal loss](SLT_HIDDEN_REWARD.md)
has a different curve. Those records still account for just one
eighth of the mean squared signal.

## A common scale for all reward losses

Use the [three models](SLT_NULL_CHOICE.md) with prior weights
$r:1:\rho$. The signal is $0$, $x$, or $xy$, respectively, for
independent uniform $x,y\in[-1,1]$ in the last model. The known
probe multipliers satisfy $|d_i|\le1$,
$t=2+\sum_i d_i^2\to\infty$, and the actions in each row are
independent fair choices. The odds are nonnegative and deterministic
within a row. Let $A_p$ be the full posterior mean of $|x|^p$ for
a fixed real $p>0$, with zero cost at the atom. Set

$$
 v=\frac{r}{1+\rho(\frac12\log t+e^{1/2})},\quad
 U=\sqrt t\,v,\quad J=\frac{t}{\log U},\quad
 w=\sqrt{2/J}.
$$

Assume $U\to\infty$ and $\log U=o(t)$. There is no separate upper
bound on $\rho$. The [mean equivalent](../RatiSLT/AdjustedRecords.lean) is

$$
 r\,\mathbb E A_p \sim w\left(\frac{w^p}{p+1}+\frac{\rho}{p}\right).
$$

At $p=2$ the right side is $w(2/(3J)+\rho/2)$. The two terms
balance when $\rho$ has order $J^{-1}$. For absolute error they
balance at order $J^{-1/2}$. The loss being evaluated therefore
matters even when the prior odds and action data are fixed.

## Which score thresholds capture the mean?

Let $X=Z_t^2/(2\log U)$ and define

$$
 z=\frac{\rho/p}{w^p/(p+1)+\rho/p}.
$$

For $0\le x_0\le1$ the [score curve](../RatiSLT/AdjustedCurves.lean) is

$$
 \frac{\mathbb E[A_p\,1_{\{X\le x_0\}}]}{\mathbb E A_p}
   =(1-z)x_0^{(p+1)/2}+z\sqrt{x_0}+o(1).
$$

The error tends to zero uniformly over all real thresholds, clipping
$x_0$ to $[0,1]$ on the right. No limit of $z$ is required.
At $p=2$ we have $z=3J\rho/(4+3J\rho)$.
More generally, for every [record retention rule](SLT_RECORD_SELECTION.md),
its share of the full mean is, up to uniform $o(1)$, the same convex
combination of its two shares $C_p$ and $C_0$ computed in the baseline
comparison with null odds **$v$**.

The [adjustment lemma](../RatiSLT/AdjustedOdds.lean) allows the original
score scale when $\sqrt t\,r$ is in the moving window and the logarithm
of the adjustment factor is $o(\log(\sqrt t\,r))$. Equal weights
satisfy this condition. Then the original quarter cutoff has limiting
normalized position $1/4$, and $z\to1$.

## How the approximation works

Write $K$ for the latent to direct evidence ratio on a record and
$M_p(v)$ for the direct contribution at baseline odds $v:1$.
The [exact comparison](../RatiSLT/AdjustedMoment.lean) at
$u=r/(1+\rho K)$ gives

$$
 r A_p=u M_p(u)+\frac{\rho}{p}u\big(M_0(u)-M_p(u)\big).
$$

The right side increases with $u$ for a fixed record. The upper
bound on $K$ gives $u\ge v$. On the range
$Z_t^2/4\le\sqrt J\log U$, the [lower bound on evidence](../RatiSLT/AdjustedFactor.lean)
gives $u\le v\log U$. Both deterministic odds have the same leading
[direct moment scales](../RatiSLT/AdjustedScale.lean). Beyond that
range, the [exponential score bound](../RatiSLT/AdjustedTail.lean)
controls the entire contribution even relative to the small mean.

The resulting [integrated error](../RatiSLT/AdjustedMean.lean)
between $r A_p$ and $v M_p(v)+(\rho/p)v M_0(v)$ is little-o of
the displayed mean scale in absolute $L^1$. Two general lemmas on
[changes of weight](../Rati/Learning/LeadingWeight.lean) and
[moving mixtures](../Rati/Learning/WeightMixture.lean) pass this
comparison to all bounded retention decisions.

Run `lake build RatiSLTExamples.ThreeModels` for the example.
