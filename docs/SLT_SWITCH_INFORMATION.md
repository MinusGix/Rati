# A sharp regret formula from two data laws

For a moving decision threshold, one can locate the transition
using just the data law at the threshold and the data law at
the pure population. Their KL divergence enters the rate **with
coefficient one**. This distinguishes prices inside the gap left by
[exposure bounds](SLT_MOVING_SWITCH.md#finite-bounds-with-a-moving-prior-and-price).

## Evaluate the rate

The population has fraction $v$ of people with signal $-1$ and
the rest with signal $+1$. With probability $p$ it is pure ($v=0$).
Otherwise $v$ is uniform on $[0,1]$. Predicting $+1$ costs $4Cv$
in expectation, predicting $-1$ costs $4(1-v)$. Regret is measured
against the best action knowing the population.

In the [retained experiment](SLT_PREDICTION_VOLUME.md), let $P_v$
be the law of all observed records, with exposure
$B=\sum_{i<n}N_i m_i d_i^2>0$ and bounded $m_i d_i^2$. At any
price $C\ge 2$ and any $0\le p<1$, compute

$$
w=\frac{1}{1+C},\quad s=\frac{(1-p)(1+C)}{B},\quad
U=\log(1+p/s),\quad D=D_{\rm KL}(P_w\Vert P_0).
$$

Then the posterior-optimal integrated regret has order

$$
\boxed{\displaystyle
R\asymp s\left[\min\{Bw^2,1\}
+\min\{B,(\sqrt U-\sqrt D)_+^2\}\right].}
$$

The constants can depend on the schedule's bound on information per
person. They are uniform in $n,p,C$, including when the price and
atom mass vary together. At $p=1$, always predicting $+1$ has zero
regret. The [Lean definition](../RatiSLTExamples/SwitchFormula.lean)
returns zero there as well. The formula gives a two-sided bound.
It does not give the leading multiplicative constant of $R$.
A [root approximation](SLT_EFFECTIVE_SWITCH.md) gives that
constant when the displacement grows on the resolution scale
and the information budget is attained by the radius.

To compute $D$, let $H_i$ and $L_i$ be the laws of one person's
$m_i$ signs given signal $+1$ and $-1$, respectively. Then

$$
D=\sum_{i<n}N_i\,D_{\rm KL}\big((1-w)H_i+w L_i\Vert H_i\big).
$$

[`contamination_kl`](../RatiSLTExamples/SwitchInformation.lean)
avoids the much larger space of full histories. The order of the
two arguments in the divergence matters. The signs from one person
share a latent signal, so mixing occurs after forming that person's
record law.
When $U=O(\sqrt B)$, including any fixed $p<1$, the
[record Fisher formula](SLT_RECORD_INFORMATION.md) avoids even that
sum over record outcomes.

## Reading the transition

* $D\ge U$ means that learning the interior switch already protects
  the endpoint well enough. Only the first term is needed.
* If $Bw^2\ge1$, a bounded positive gap in **square roots** still
  costs order $s$. For example when $D\to\infty$, even a positive
  difference $U-D$ of order $\sqrt D$ can leave this rate unchanged.
* If $D\le(1-\varepsilon)U$ for fixed $\varepsilon>0$, the
  second term has order $\min(B,U)$. In particular when $1\ll U\ll B$
  the regret has order $sU$.

For $p$ fixed in $(0,1)$ and $C$ comparable to
$\sqrt{B/\log B}$, both $D$ and $U$ have order $\log B$.
Replacing either by its order alone erases precisely the distinction
at issue. The formula compares their actual values.

## Why the square roots appear

Write $D(v)=D_{\rm KL}(P_v\Vert P_0)$. Define the information
radius $t$ by $D(t)=\min\{U,D(1/2)\}$ on $[0,1/2]$. The
[radius exists and is unique](../RatiSLT/InformationRadius.lean).
The [finite regret theorem](../RatiSLTExamples/SharpSwitch.lean) gives

$$
R\asymp s\,[\min(Bw^2,1)+B(t-w)_+^2].
$$

The first term is the price of resolving the switch locally.
The second is the cost of predicting $+1$ past the switch to
avoid rejecting the pure population too often. The
[increment bounds](../RatiSLT/PanelCurvature.lean) say that for
$0\le u\le v\le1/2$,

$$
 D(v)-D(u)\asymp B(v^2-u^2).
$$

Dividing by $\sqrt{D(v)}+\sqrt{D(u)}$ shows that the difference
of the square roots is comparable to $\sqrt B(v-u)$.
[`gap_bounds`](../RatiSLT/EntropyGap.lean) handles the cap and
positive part as well. The same expression with $\sqrt{D(w)}$
replaced by an unspecified multiple of $\sqrt B w$ would lose
the location of the transition.

## Proof of the radius bound

The proof concerns deterministic decisions because a posterior
optimum exists among them. It uses the original observation law
at every sample size.

1. **Control the log likelihood.** A
   [general theorem for finite panels](../RatiSLT/PanelGeometry.lean)
   uses a lower bound on the sum of one-person triangular
   discriminations and an upper bound on the corresponding sum
   of chi-squared distances relative to $H_i$. In this model these
   bounds are multiples of $B$. They give the increment bounds
   above and a variance bound of order $Bv^2$ for
   $\log(P_v/P_0)$ under $P_v$.
2. **Protect the pure population.** Set $z=\max(w,t)$.
   If $t<1/2$, predict $-1$ only if an ordinary
   [threshold test](../RatiSLT/PanelThreshold.lean) at $z$ does so
   and $\log(P_z/P_0)\ge D(z)$. The probability of a miss at
   zero is at most $e^{-D(z)}\le e^{-U}$. The
   [one-sided exponential bound](../RatiSLT/PanelLikelihoodTest.lean)
   controls the additional errors above $z$. The integrated loss
   is at most order $s[1+B(z-w)^2]$. For tiny or very large stakes,
   a [constant decision](../RatiSLT/RadiusUpper.lean) completes the bound.
3. **Show the cost is necessary.** Suppose $t>w$ by many
   resolutions. On an interval between $w$ and $(w+t)/2$, the
   mean log likelihood remains below $U$ by enough to absorb
   its fluctuations. The [transfer inequality](../RatiSLT/LikelihoodTransfer.lean)
   forces a rule with small misses at zero to keep predicting $+1$
   with probability at least $1/2$ on that interval. Integrating
   gives the squared distance. The bound also covers
   [short intervals](../RatiSLT/RadiusFloor.lean) and combines with
   [local testing at the switch](../RatiSLT/RadiusLower.lean).

For the proofs from the original sign experiment through the
final formula, build `RatiSLTExamples.SwitchFormula`.
