# A deterministic rule beyond a single cutoff

The [threshold criterion](SLT_ONE_CUT.md) says that for loss
$|x|^{1/4}$ with equal null and direct weights, no single threshold
works for all admissible latent priors. Can we get the guarantee
without an external random draw? **Yes, if we can use the full
action record.** In the same experiment the deterministic rule
below achieves the sharp constant.

## A finite guarantee

Take the [fair experiment](SLT_VANISHING.md#experiment), with
known $|d_i|\le1$. Let $h(a)\in[0,1]$ be any retention probability
on binary action records $a$. Fix a set of $k$ positions. To decide
on one observed record, keep all other choices fixed and consider
the $2^k$ possible completions. Apply this procedure within the block.

1. Visit completions in decreasing order of
   $\left|\sum_i d_i(2a_i-1)\right|$, breaking ties consistently.
2. Start the discrepancy at zero. Add the current target $h(a)$.
3. If the discrepancy exceeds $1/2$, keep this completion and
   subtract one. Otherwise discard it.
4. Return the decision for the observed completion.

Denote the binary rule by $H$, and set
$q=e^2/(1+e^2)\simeq0.8808$. Write $C_F(h)=\mathbb E[hF]/\mathbb E[F]$.
At **every sample size** the [bound](../RatiSLT/RecordBlock.lean) is

$$
 |C_F(H)-C_F(h)|\le \tfrac12 q^k.
$$

The same rounding works simultaneously for every nonnegative choice
of null and latent prior weights $r,\rho$ with direct weight one,
every nonnegative signal power including the non-null probability
$B_0$, and every positive reward power $A_p$. The target $h$ can be
arbitrary. The rounding requires only $h$ and the score order.

## Why the posterior cannot put too much weight on one completion

For any fixed signal in $[-1,1]$, each free choice has probability
at most $q$ for either answer. The likelihood of a completion is at
most $q^k$ times the sum of the likelihoods within the block. This
inequality survives integration against the nonnegative density in
the numerator of each posterior report.

Dividing by the posterior denominator could in general change this
bound. Here both the report and the denominator increase with absolute
score. Choose a completion $a_*$ with highest score magnitude and
write $F=N/D$ for the report. Then

$$
 \max_a F(a)=N(a_*)/D(a_*)\le q^k\sum_a N(a)/D(a_*)
   \le q^k\sum_a F(a).
$$

This [argument](../RatiSLT/RecordAtom.lean) also covers a pure direct
prior and exact score ties. Fair records have equal sampling mass.
The [rounding lemma](../Rati/Learning/OrderedRounding.lean) controls
the discrepancy against any increasing nonnegative report by half
its maximum. One proof sums by parts against successive decreases
of the report, using that every initial discrepancy lies in
$[-1/2,1/2]$. Lean proves the bound by induction, subtracting the
minimum report value. Summing across blocks preserves the bound.

## How much of the record to vary

Apply the construction to the [randomized guard](SLT_UNKNOWN_ODDS.md)
for $t=2+\sum_i d_i^2\to\infty$, power $p>0$, and prior weights
$r:1:\rho$. Take the first

$$
 k=\min\left\{n,\left\lceil\frac{p\log t}{4(-\log q)}\right\rceil\right\}
$$

positions as the free choices. The [number of completions](../RatiSLT/RoundingSize.lean)
is strictly less than $2t^{p\log 2/(4(-\log q))}$. For $p=1/4$ the
exponent is about $0.3413$. This counts completions in the observed
block. Reading the original record also takes work. Larger choices of
$k$ improve the error bound at the cost of more completions.

The gap $\Delta=C_{B_0}-C_{A_p}$ changes by at most $q^k$.
Since $t\le2+n$, eventually $q^k\le t^{-p/4}$. This is
[negligible](../RatiSLT/RoundingScale.lean) compared to the price
$u_p=\sqrt{p/(p+1)}(2\log U_0/t)^{p/4}$ whenever $U_0=r\sqrt t\to\infty$.

As in the randomized result, assume $U_0\le t^K$ eventually for a
fixed $K>0$ and $U_0/(1+\rho(\tfrac12\log t+e^{1/2}))\to\infty$.
The [deterministic rule](../RatiSLT/BinaryGuard.lean) then satisfies

$$
 \liminf \Delta(H)/u_p\ge g_*,
 \qquad \Delta(H)/u_p\to g_*\ \Longleftrightarrow\ \rho/u_p\to k_* .
$$

The [saddle constants](SLT_SADDLE.md#the-constants) are unchanged.
Rounding may keep a higher-scoring record while discarding a
lower-scoring one. The result gives no guarantee for a learner who
only sees the absolute score.

## Reproduce the checks

Run `lake build RatiSLTExamples.Deterministic` for the
[formal comparison](../RatiSLTExamples/Deterministic.lean).
Lean chooses a binary rule satisfying the rounding bound. The
[Python example](../tools/binary_guard.py) implements the greedy
construction with floating-point target probabilities and exact
rational discrepancy updates. It is a separate numerical check.

```python
from tools.binary_guard import Guard
rule = Guard([1.0, 0.75, -0.5, 0.25] * 3, p=0.25)
print(rule.k, rule.retain([0, 1, 1, 0] * 3))
```

Run `python3 tools/binary_guard.py` and repeat with `--free 8` to
check all 4,096 records of this design at four values of $\rho$.
The script uses NumPy and SciPy for two independent quadrature
orders and verifies the conditional and global rounding bounds.
