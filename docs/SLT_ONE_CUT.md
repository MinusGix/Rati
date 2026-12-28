# When one score threshold suffices

For absolute or squared reward loss with equal null and direct prior
weights, keep the original [saddle cutoff](SLT_SADDLE.md). It works
for every admissible latent prior. For loss $|x|^{1/4}$ no single
threshold can give that guarantee, even with arbitrary tie breaking.
The [randomized rule](SLT_UNKNOWN_ODDS.md) works in all three cases.
A [deterministic rule on the full record](SLT_ROUNDING.md) also
works in all three cases.

## The criterion

Take independent fair choices $a_i$ within each row at zero reward,
$|d_i|\le1$, and $t=2+\sum_i d_i^2\to\infty$. Write

$$
 Z=\sum_i d_i(2a_i-1)/\sqrt t,\qquad
 U_0=r\sqrt t,\qquad U=\frac{U_0}{1+\rho(\tfrac12\log t+e^{1/2})}.
$$

The deterministic prior weights are $r:1:\rho$ for null, direct and
latent. Assume $U_0\to\infty$ and $\log U_0=o(t)$. The analyst knows
$r$ and the power $p>0$. One rule has to work for every sequence
$\rho\ge0$ with $U\to\infty$.

Let $C_F(h)=\mathbb E[hF]/\mathbb E[F]$. The posterior reports
$B_0$ and $A_p$ are the probability of a non-null branch and the
posterior mean of $|x|^p$, respectively. For the
[constants](SLT_SADDLE.md#the-constants) $b_*,g_*,k_*$, the goal is

$$
 \liminf\frac{C_{B_0}(h)-C_{A_p}(h)}{u_p}\ge g_*,
 \qquad u_p=\sqrt{\frac p{p+1}}
   \left(\frac{2\log U_0}{t}\right)^{p/4}.
$$

Among single thresholds on $|Z|$, this is
[feasible exactly when](../RatiSLT/ThresholdCriterion.lean)

$$
 4b_*^2\limsup\frac{\log U_0}{\log t}\le p.
$$

Lean uses an equivalent eventual formulation. For each fixed
$0<c<b_*$, eventually $c^2\log U_0\le(p/4)\log t$.
Weights may oscillate. The quantifiers allow a different threshold
on each row and arbitrary record-dependent retention probabilities
at ties. If the bound fails, the obstruction applies to this class
of rules. It leaves room for rules that use several thresholds or
other information in the record.

For $r=1$ the condition is $2b_*^2\le p$. The
[example](../RatiSLTExamples/OneCut.lean) proves strict feasibility
for $p\ge1$ and impossibility for $0<p\le1/4$. These are convenient
ranges. The criterion itself covers the intermediate powers.

## A rule including equality

Retain the record when

$$
 |Z|\le\min\{b_*\sqrt{2\log U_0},\ \sqrt{(p/2)\log t}-6\}.
$$

This describes the [implementation](../RatiSLT/ThresholdWindow.lean)
on all sufficiently late rows. With a strict margin the cap eventually
has no effect. At the boundary it changes the reference share by
$o(1)$. The offset six is sufficient. We have no optimality claim for
the offset or for the uncapped rule at equality.

The gain divided by $u_p$ converges to $g_*$ exactly when
$\rho/u_p\to k_*$. The retained non-null share can vary across
other priors, so this is a guarantee with a free budget.

## Why the exponent is sharp

1. Under the [least favorable prior](../RatiSLT/ThresholdPrice.lean)
   $\rho=k_*u_p$, any rule meeting the guarantee must retain a
   non-null share converging to $b_*$. A single threshold must
   [keep every record](../RatiSLT/ThresholdForce.lean) with
   $|Z|\le c\sqrt{2\log U_0}$ eventually for each $c<b_*$ in $(0,1)$.
2. Use the [other prior](../RatiSLT/AdverseOdds.lean)
   $\rho=U_0/(\log t)^2$. It still has $U\to\infty$, and eventually
   $\mathbb E[A_p]\ge1/(2p(\log t)^2)$. On rows with
   $c^2\log U_0\ge(p/4+q)\log t$ for a fixed $q>0$, the ordinary
   probability of the remaining tail is at most $2t^{-p/4-q}$.
   Since $A_p\le1$, the gain divided by $u_p$ is
   [at most](../RatiSLT/AdverseTail.lean) a constant times
   $(\log t)^2/t^q$. The guarantee cannot survive infinitely many
   such rows.
3. Conversely the [finite score bounds](../RatiSLT/ModerateScore.lean)
   give, for $z\ge0$ and $(z+3)(2+(z+3)^2)\le t$,

   $$
    \tfrac34 e^{-(z+3)^2/2-2(z+3)}
      \le\Pr(|Z|>z)\le2e^{-z^2/2}.
   $$

   The lower bound comes from changing the data law to a nearby
   signal and keeping a score window under that law. At the cap,
   the lower bound dominates $t^{-p/4}$ times
   [every fixed power](../RatiSLT/LogTail.lean) of $\log t$.
4. For $\rho\ge1/\log t$, start at a smaller cutoff on the adjusted
   scale with gain at least a constant times $1/\log t$. Moving
   right preserves at least this gain times the new upper tail share
   under $B_0$, by [likelihood ratio order](../Rati/Learning/TailShare.lean).
   That share dominates the ordinary tail probability because $B_0$
   increases in $|Z|$. Thus the [gain](../RatiSLT/HighCut.lean)
   exceeds every fixed multiple of $u_p$ on these rows. At smaller
   odds the [moving cutoff comparison](../RatiSLT/ReferenceCut.lean)
   gives the saddle guarantee directly.

Run `lake build RatiSLTExamples.OneCut` to check the example.
