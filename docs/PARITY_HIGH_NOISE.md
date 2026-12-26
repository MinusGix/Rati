# What masks save near independence

When a fair bit is flipped with probability $p$, the two reports share $I=\log 2-h(p)$ nats. A constant shared message costs $I$. Write $W$ for the saving over that cost when we optimize **everything**, including the two independent finite mask laws, all three slots and any finite random extension.

As $p$ approaches $1/2$ from below, put $L=\log(1/I)$. Then

$$
\boxed{\displaystyle
W=I-\mathrm{optimum}=\frac{2I^2}{L+\log L+1+o(1)}.}
$$

Even **two copies of the same binary mask**, drawn independently, give this expansion. The leading constant two comes from spending both singleton budgets. The extra logarithm and the constant one come from the entropy of a rare announcement.

[ParitySavingsLimit](../Rati/Condensation/ParitySavingsLimit.lean) proves the leading limit and the expansion in Lean. The unrestricted proof uses no interval search. A [separate Lean proof](PARITY_EXACT_FLAGS.md) shows that the [pinned priority score](PARITY_PINNING.md) is **exactly** the unrestricted optimum throughout $3/10\le p<1/2$.

If instead both masks must be uniform on $N$ values, [the least common size that can save anything](PARITY_SIZE.md) satisfies $N_{\min}W/I\to1$. The finite bounds leave at most two consecutive sizes. At $p=0.499$ the minimum is exactly $4{,}238{,}195$. Every fixed finite pair of laws eventually loses all advantage as $p$ tends to $1/2$. The binary construction below varies its bias with $p$.

The expansion compares one explicit construction with unrestricted masks. For the exact minimum over **identical binary laws**, the [high-noise converse](PARITY_BINARY.md#the-high-noise-converse) proves that the optimal ordered bias works for every $0.3\le p<1/2$.

## One inverse and identical marks

Let $\rho$ be the unique number in $(0,1)$ with

$$\Psi(\rho)=I,\qquad \Psi(x)=x(1-\log x).$$

Each reader independently marks its positive bit with conditional probability $q=2\rho(1-2\rho)$. The message announces left if eligible, otherwise right if eligible, otherwise neither. Keep both private reports intact.

Write $W_{\rm eq}$ for the saving from this rule and $V$ for the pinned score. [ParityHighNoise](../Rati/Condensation/ParityHighNoise.lean) proves for $31/64\le p<1/2$ that

$$
\boxed{
2I\rho(1-3\rho)\ \le\ W_{\rm eq}\ \le\ I-V\ \le\ W
\ \le\ 2I\rho(1+64\rho).
}
$$

In particular, the gap between either construction and the unrestricted optimum is at most $134I\rho^2$. The cutoff $31/64$ keeps the correlation at most $1/32$ in the estimates below. It has no known significance as a transition. The gap for the equal-mark rule is [strictly positive](PARITY_EXACT_FLAGS.md#which-mask-laws-can-attain-the-minimum) throughout this interval. Three mask values are necessary and sufficient if the laws must agree and the goal is exact optimality.

| $p$ | $\rho$ | $2I\rho$ | Saving with equal marks | Fraction of optimal saving, at least |
|---:|---:|---:|---:|---:|
| 0.484375 | 4.42974320e−5 | 4.32662546e−8 | 4.32633892e−8 | 99.710693% |
| 0.490000 | 1.66646978e−5 | 6.66632358e−9 | 6.66615730e−9 | 99.890967% |
| 0.499000 | 1.17974722e−7 | 4.71899203e−13 | 4.71899120e−13 | 99.999227% |
| 0.499900 | 9.17014864e−10 | 3.66805948e−17 | 3.66805948e−17 | 99.999993% |
| 0.499990 | 7.51480040e−12 | 3.00592016e−21 | 3.00592016e−21 | 99.999999% |

The [Python example](../examples/parity_high_noise.py) uses a rational lower approximation to $\rho$ from 116 bisections. It evaluates that rational rule on the full probability table and divides a lower bound on the measured saving by the unrestricted upper bound. It checks the displayed digits with rational logarithm enclosures and rounds the percentages down. The last two savings agree with $2I\rho$ to the precision shown.

## Why two marks work

Write $A=H(S\mid X)$, $B=H(S\mid Y)$ and $J=I+A+B-H(S)$ for the costs of a message $S$ with raw private reports. The score is their maximum. For a priority rule with equal marks of probability $q=2x$, the larger singleton cost is

$$B=\tfrac12[h(pq)+h((1-p)q)].$$

A left announcement pins the left bit, revealing exactly $I$ nats about the right report on that outcome. Silence carries nonnegative additional information, so $h(x)-B\ge Ix$. After a left miss, the second mark retains at least $1-q$ times this gain. To see this, split the left miss into two cases. With probability $1-q$ the left mask was unmarked. With probability $q/2$ it was marked but the bit was negative. Concavity of entropy bounds the uncertainty of the reply from below by the sum of these two weighted uncertainties. Thus

$$I-J\ge Ix+(1-q)Ix=2Ix(1-x).$$

Set $x=\rho(1-2\rho)$. The tangent of $\Psi$ at $\rho$ gives $\Psi(x)\le I-I\rho$ since $-\log\rho\ge1$. Hence $A\le B\le\Psi(x)-Ix\le I-2Ix$. All three costs save at least $2I\rho(1-3\rho)$. [ParityEqualMarks](../Rati/Condensation/ParityEqualMarks.lean) also gives the joint bound for unequal marks.

## Why arbitrary masks cannot save much more

By the [finite reduction](../Rati/Condensation/ParityReduction.lean) it suffices to bound deterministic tables. The estimates here work for any finite number of rows and columns. Denote their marginal laws by $u_i,v_j$ and their bit signs by $\sigma_i,\tau_j\in\{-1,1\}$. With $k=1-2p$, the joint mass is

$$P_{ij}=u_i v_j g_{ij},\qquad g_{ij}=1+k\sigma_i\tau_j.$$

The bits are fair, and the mean of $\log g$ under $P$ is $I$ in **every** row and column. We use $k^2/4\le I\le k^2$, proved in [ParityWeakSignal](../Rati/Condensation/ParityWeakSignal.lean). In particular $I\le1/1024$ in the stated range.

### Predict the rare event

Consider a table costing less than $I$. The [concentration lemma](../Rati/Condensation/ParityConcentration.lean) gives a label $z$ of surprise below $2I$. Let $D$ be the indicator of $S\ne z$, with $m=\mathbb E D\le 2I$, and put $M=1-m$. Define

$$
a_i=P(D=1\mid X=i),\qquad b_j=P(D=1\mid Y=j),\qquad
K=\mathbb E[D(1-a_i)(1-b_j)].
$$

Flag rows $R=\{a_i\ge1/2\}$ and columns $C=\{b_j\ge1/2\}$. Write $x=P(R), y=P(C), t=\max(x,y)$ and $e=P(D\ne 1_{R\cup C})$. Then

$$t\le2m,\qquad e\le6K.$$

A missed rare cell has $(1-a_i)(1-b_j)\ge1/4$. In a flagged row the conditional mean of $D(1-b_j)$ is at least $1/2-2m\ge1/3$, since $g\le2$. Multiplying by $1-a_i$ pays for the false positives in that row with at most three times its contribution to $K$. The column argument is identical. The two charges overlap only on the flagged part, giving six overall. [ParityRareEvent](../Rati/Condensation/ParityRareEvent.lean) sets up the conditional laws and [ParityMajority](../Rati/Condensation/ParityMajority.lean) proves this estimate.

### Keep the zero cells

For a deterministic table $J=I(X;Y\mid S)$. The frequent label alone contributes $J_z=M I(X;Y\mid S=z)\le J$. Its unnormalized masses $P'=P(1-D)$ have marginals $u'_i=u_i(1-a_i)$ and $v'_j=v_j(1-b_j)$. Put $A_s=\mathbb E[D\sigma_i]$, $B_s=\mathbb E[D\tau_j]$. Then

$$M(I-J_z)+K\le M\,\mathbb E[D\log g]+k A_s B_s.$$

Indeed, test the relative entropy of $P'$ against $u'_i v'_j/M$ by inserting $g$ in this reference mass. Apply $a\log(a/b)\ge a-b$ on the cells where $P'>0$. The sum of $u'_i v'_j g_{ij}$ on the whole table is $M^2+k A_s B_s$. The excluded cells contribute exactly $K$, so they strengthen the inequality. This is [ParityHoles](../Rati/Condensation/ParityHoles.lean).

Let $r_s=\mathbb E[1_R\sigma_i]$ and $c_s=\mathbb E[1_C\tau_j]$. Inclusion-exclusion and $g\log g\ge g-1$ give

$$\mathbb E[D\log g]\le I(x+y)-k r_s c_s+2ke.$$

The last term uses $|\log g|\le2k$. The signed intersection term is important. It cancels the first-order change from the marginals. For instance $|A_s-r_s|\le e+ky+2xy$ by replacing $D$ by the union and accounting for the overlap. Use the same estimate on the other side, along with $m\le2t+e$ and $t\le4I\le k/8$. The result is $A_s B_s-Mr_s c_s\le e+7kt^2$.

Combining these estimates and using $K\ge e/6$ gives

$$\boxed{I-J_z+e/16\le I(x+y+32t^2).}$$

[ParityFlagMoments](../Rati/Condensation/ParityFlagMoments.lean) and [ParityRareGain](../Rati/Condensation/ParityRareGain.lean) verify the cancellation and constants.

### Spend the singleton budgets

Suppose the larger flag is the column flag, so $y=t$. In row $i$ let $p_i=P(C\mid X=i)$. Its mean is $t$ and $|p_i-t|\le kt$. For $t>0$, the elementary estimates $\Psi(p_i)-p_i^2\le h(p_i)$ and $\log(p_i/t)\le p_i/t-1$ give

$$\mathbb E h(p_i)\ge\Psi(t)-k^2t-4t^2.$$

On an unflagged row both $a_i$ and $p_i$ are at most $1/2$. If $a_i<p_i$, use the chord from zero to $p_i$ to bound $h(p_i)-h(a_i)$ by $2(1-\log t)|p_i-a_i|$. Otherwise the loss is nonpositive. On a flagged row discard $h(p_i)$ altogether, at cost at most $4t(1-\log t)$. Since $A\ge H(D\mid X)$ this yields

$$
\Psi(t)-k^2t-4t^2\le I+2(1-\log t)(e+2t^2).
$$

If $t>\rho$, the tangent at $t$ gives $(t-\rho)(-\log t)\le\Psi(t)-I$. Using $k^2\le4I$ and $-\log t\ge1$ gives $t\le\rho+20t^2+4e$. The same bound holds when the row flag is larger or $t\le\rho$. See [ParityFlagEntropy](../Rati/Condensation/ParityFlagEntropy.lean).

Since $J_z\le I$, the joint bound now gives $t\le4\rho/3$. Substituting this into the quadratic errors and absorbing $8Ie$ into $e/16$ gives the [stability inequality](../Rati/Condensation/ParityRareStability.lean)

$$I-J_z+e/20\le2I\rho(1+64\rho).$$

This proves the unrestricted upper bound on the saving. It also forces structure. For **any deterministic table that matches or beats priority**, the event of departing from a single frequent label differs from a union of rows and columns with probability at most $2680I\rho^2$ by `near_union`. The [exact argument](PARITY_EXACT_FLAGS.md) uses this estimate to locate both flags and shows that the disagreement probability actually vanishes at the pin.

## Where the extra logarithm comes from

Put $D_0=1-\log\rho$. Then $I=\rho D_0$ and $L=D_0-1-\log D_0$. The finite bounds give

$$-64I\le\frac{2I^2}{W}-D_0\le4I.$$

As $p\to1/2$, $I\to0$, $D_0\to\infty$ and $L/D_0\to1$. Therefore $\log D_0-\log L\to0$. We obtain both limits

$$
\frac{WL}{I^2}\to2,\qquad
\frac{2I^2}{W}-L-\log L\to1.
$$

[ParitySavingsLimit](../Rati/Condensation/ParitySavingsLimit.lean) proves them for any saving in the finite bracket. The [Lean example](../examples/Condensation.lean) instantiates the second limit for the unrestricted optimum and constructs the identical binary masks.

```sh
lake build Rati.Condensation.ParitySavingsLimit examples/Condensation.lean
python3 -B examples/parity_high_noise.py
```
