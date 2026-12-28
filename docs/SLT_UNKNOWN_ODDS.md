# Protecting the score cutoff when the latent prior can grow

The [least favorable prior](SLT_SADDLE.md) determines a budget $b_*$
and a sharp constant $g_*$. Can a rule achieve this guarantee without
knowing how fast the latent prior grows? A small probability of
switching from a cutoff to gradual retention suffices.
For which losses can we keep a single cutoff? The
[threshold criterion](SLT_ONE_CUT.md) gives a sharp answer.

## A rule with no latent odds as input

Use the same independent fair observations at zero reward, with
$|d_i|\le1$, $t=2+\sum_i d_i^2\to\infty$, prior weights $1:1:\rho$,
and a fixed power $p>0$. Allow any deterministic sequence $\rho\ge0$
in the adjusted dominant regime. For these weights the condition is
[exactly](../RatiSLTExamples/UnknownOdds.lean)

$$
 \rho\log t/\sqrt t\longrightarrow0.
$$

Calculate $X=(\sum_i d_i(2a_i-1))^2/(t\log t)$ and
$\eta=\min(1,1/\log t)$. Retain the record with probability

$$
 H=(1-\eta)1_{\{X\le b_*^2\}}+\eta\max(0,1-X).
$$

This [rule](../RatiSLT/GuardedCut.lean) uses the observations, probe
design and power of the loss. The same formula works when the odds
change between rows or sometimes vanish.

For $C_F(H)=\mathbb E[HF]/\mathbb E F$, let
$\Delta(H)=C_{B_0}(H)-C_{A_p}(H)$ be the difference between the
retained non-null share and the retained reward-loss share. Let $D$
be its maximum over all measurable rules, including rules told the odds.
With $u_p=\sqrt{p/(p+1)}(\log t/t)^{p/4}$,

$$
 g_*-o(1)\le\Delta(H)/u_p\le D/u_p.
$$

The [equality cases](../RatiSLT/GuardEquality.lean) coincide,

$$
 \Delta(H)/u_p\to g_*
 \iff D/u_p\to g_*
 \iff \rho/u_p\to k_*.
$$

The sequence $\rho=k_*u_p$ attains all three limits. At these odds
a rule earns the same limiting gain exactly when its disagreement
with the original cutoff vanishes under the non-null-weighted law.
The optimization here allows a free budget. The retained non-null share
itself can change with the odds.

## Why a little randomization suffices

For each finite experiment the two sampling weights have a monotone
likelihood ratio in absolute score. Any decreasing retention rule
therefore has nonnegative gain. More quantitatively, if both endpoint
cutoffs on a score interval have gain at least $c\ge0$, a rule that
decreases by $\delta$ across the interval has gain at least $\delta c$.
This [inequality](../Rati/Learning/OrderedGain.lean) follows by centering
retention at a level separating the two signs of the normalized density
difference. It allows atoms and score ties.

The [proof](../RatiSLT/GuardGuarantee.lean) splits rows at
$\rho=1/\log t$. The rule itself never performs this split.

* Below the split the log adjustment is bounded. The unadjusted
  threshold preserves the sharp bound. Giving it weight $1-\eta$
  costs a vanishing fraction.
* Above the split the adjusted log size may be much smaller than the
  reference log size. At the adjusted cutoffs for shares $1/3$ and
  $2/3$ the gains are both bounded below by a constant times the
  [contrast scale](SLT_ENTROPY.md#two-thresholds). The gradual rule
  [drops by a known amount](../RatiSLT/ScoreMargin.lean) between
  these two cutoffs. Its mixing probability, the drop, and the gain
  scale each cost at most one factor of $\log t$. The resulting
  [lower bound](../RatiSLT/GuardScale.lean) of order $1/\log^3 t$
  dominates $u_p$ for every fixed $p>0$.

These eventual inequalities hold along any allowed odds sequence.
They do not assert a single finite sample size valid for all sequences.

## Moving null odds

For prior weights $r:1:\rho$, write $U_0=r\sqrt t$ and
$U=U_0/(1+\rho(\frac12\log t+e^{1/2}))$. The [general result](../RatiSLT/GuardEquality.lean)
assumes $U\to\infty$ and $U_0\le t^K$ eventually for some fixed $K>0$.
Use $2\log U_0$ in place of $\log t$ in $X$ and in the numerator
inside $u_p$. Keep $\eta$ unchanged. The same lower bound and
characterization of equality hold.

Run `lake build RatiSLTExamples.UnknownOdds` to check the example.
