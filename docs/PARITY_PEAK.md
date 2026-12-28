# Which noise level is hardest?

The [pinning formula](PARITY_PINNING.md) has a unique peak. The switch from an agreement gate to ordered flags occurs at exactly the hardest noise level.

$$
p_\star \approx 0.158955682874116,
\qquad
V_\star = \tfrac12 h(p_\star) \approx 0.218967049483\ \text{nats}.
$$

Below the crossing $V(p)=h(p)/2$ increases strictly. Above it $V(p)$ and **both** optimal mark probabilities decrease strictly to zero. Thus each score between zero and $V_\star$ occurs at exactly two noise levels. Each usable mark probability occurs at most once in each priority position.

**Lean verification.** [ParityPeak](../Rati/Condensation/ParityPeak.lean) and [ParityPinCurve](../Rati/Condensation/ParityPinCurve.lean) prove the shape of the scalar formula without a table search. [ParitySolution](../Rati/Condensation/ParitySolution.lean) proves `Masks.peak` for the unrestricted minimum. Only equality at the crossing is needed to transfer the peak, since the construction gives an upper bound everywhere. The [complete converse](PARITY_SOLUTION.md) gives equality at every noise level.

## Four costs pin down the peak

Choose a trial noise $0<p<1/2$ and two mark probabilities $0\le x,y\le1/2$. Put $d=1-p$, $s=x/2$, $t=(1-dx)y/2$. With entropy measured in nats, evaluate

$$
\begin{aligned}
a&=h(p)/2,\\
A&=[h(py)+(1-x)h(dy)]/2,\\
B&=[h(px)+h(dx)]/2,\\
J&=\log 2-h(p)+A+B-H_3(s,t,1-s-t).
\end{aligned}
$$

Here $a$ is the agreement gate and $A,B,J$ are the three [priority costs](PARITY_PINNING.md#why-a-scalar-equation-works). Write $L=\min\{a,A,B,J\}$ and $U=\max\{a,A,B,J\}$. **Every trial brackets the peak**, and both extrema below have the same unique solution $(p_\star,q_\star,r_\star)$.

$$
\boxed{\max_{p,x,y} L = V_\star = \min_{p,x,y} U.}
$$

At the solution all four numbers coincide. The [fixed-noise formula](PARITY_PINNING.md#two-bounds-from-one-trial) uses the same lower endpoint. For that problem the upper endpoint is $\min\{a,\max(A,B,J)\}$ because the encoder can choose the cheaper construction. To locate the peak, vary $p$ too and take the largest of all four costs.

The half-square restriction matters only for this second problem. For example $x=y=1$ gives $U=h(p)$, which tends to zero at low noise. [ParityPeakEnvelope](../Rati/Condensation/ParityPeakEnvelope.lean) proves both extrema and their uniqueness. [Trial.large_marks](../Rati/Condensation/ParityPeakCertificate.lean) checks the failure of the peak upper bound and the noise error bound at $p=0.01$ with both marks one.

### The spread is an error bar

Let $R=U-L$. A trial also bounds the error in the **noise itself**.

$$
\boxed{|p-p_\star|\le \frac{1-2p_\star}{\log 2}\,R\le R.}
$$

Thus $p\pm R$ works without knowing $p_\star$. The exact multiplier is about $0.984046$ in nats. It is the smallest possible uniform constant. Set both marks to zero and let $p$ tend to $1/2$. The distance tends to $1/2-p_\star$ and the spread tends to $(\log 2)/2$. [ParityPeakError](../Rati/Condensation/ParityPeakError.lean) proves the inequality, strictness away from the crossing and sharpness.

For a quick calculation, take $(p,x,y)=(0.158955683,0.126736993,0.147185986)$. All four costs lie in $[0.2189670492,0.2189670498]$. The peak lies there too. The width gives $0.1589556824\le p_\star\le0.1589556836$.

### One evaluation per decimal place

Start with the [original improvement](PARITY_MASKS.md) at $z_0=(0.16,1/8,1/7)^\top$. Write a trial as a column $z=(p,x,y)^\top$. Evaluate the same four costs once, then update all three coordinates together.

$$
\boxed{T(z)=z+\frac{1}{20}
\begin{pmatrix}
  1&1&8\\
 -16&1&5\\
 -2&-18&6
\end{pmatrix}
\begin{pmatrix}
 B-a\\
 A-a\\
 J-a
\end{pmatrix}}.
$$

The order matters. $B$ is the cost controlled by the **first** mark alone. $A$ also depends on the second mark. All entries use the original trial.

Let $z_\star=(p_\star,q_\star,r_\star)^\top$. Use the maximum absolute error across the three coordinates. On the box

$$
[0.157,0.161]\times[0.125,0.129]\times[0.142,0.149],
$$

[Lean proves](../Rati/Condensation/ParitySweepStep.lean) that $T$ stays inside and contracts every pair of points by at least a factor of ten. At the crossing the correction vanishes. Hence

$$
\|T^k(z_0)-z_\star\|_\infty \le \frac{10^{-k}}{200}.
$$

Sixteen exact steps suffice for an absolute error of $5\cdot10^{-19}$. A first step anywhere in the larger box $[0.153,0.164]\times[0.121,0.132]\times[0.142,0.153]$ reduces the error at least fivefold and enters the smaller box.

**A stopping rule.** In the smaller box the original spread $R$ already gives two certificates.

$$
\|z-z_\star\|_\infty \le \frac{10R}{9},
\qquad
\|T(z)-z_\star\|_\infty \le \frac{R}{9}.
$$

Indeed each correction is a difference of weighted sums of the four costs with the same total weight, at most one. Thus $\|T(z)-z\|_\infty\le R$. Sum the geometric series for the remaining steps. In the wider box the corresponding bounds are $5R/4$ and $R/4$. The restriction is important for the marks. At $(0.119,0.287,0.5)$ the second mark misses by **more than twice** the spread, as verified by `Sweep.outside_box`.

**How the matrix was checked.** Its entries approximate the negative inverse of the derivative of the three discrepancies. To verify it, [bound each entropy secant](../Rati/Condensation/ParitySweepBounds.lean) between its endpoint slopes. Expand products with $xy-uv=x(y-v)+v(x-u)$. This gives [exact linear expressions](../Rati/Condensation/ParitySweepCosts.lean) for changes in the costs, with coefficients enclosed by rational intervals. Substitute $J=\log 2-2a+A+B-H_3$ before collecting terms. Each row of the resulting update has sum of absolute coefficients at most $1/10$ on the smaller box. The proof only needs these inequalities.

**Rounded steps.** [ParitySweep](../Rati/Condensation/ParitySweep.lean) proves the real limit, both stopping rules and a perturbation bound. If each step has maximum error at most $\delta\le 0.001$, rounding contributes at most $10\delta/9$ to the error starting inside the smaller box. Given $z$ in the smaller box, a single rounded step $w$ with $\|w-T(z)\|_\infty\le\delta$ gives the sharper test $\|w-z_\star\|_\infty\le(\|w-z\|_\infty+10\delta)/9$.

[ParitySweepDecimal](../Rati/Condensation/ParitySweepDecimal.lean) implements the iteration over rationals. It takes midpoints of entropy enclosures and rounds the coordinates to 20 decimal places after each step. The kernel checks all 16 steps and that the rounded calculation stays fixed thereafter. To certify the distance to the **real** answer, `Sweep.Decimal.precise` separately encloses all four costs at that one point.

| Quantity | Computed value or midpoint | Certified absolute error |
|---|---:|---:|
| Noise $p_\star$ | $0.15895568287411615723$ | $9\cdot10^{-19}$ |
| First mark $q_\star$ | $0.12673699299473831725$ | $9\cdot10^{-19}$ |
| Second mark $r_\star$ | $0.14718598574409702332$ | $9\cdot10^{-19}$ |
| Peak $V_\star$ in nats | $0.21896704948339120365$ | $4\cdot10^{-19}$ |

The four-cost interval is $[0.21896704948339120325,0.21896704948339120405]$. Its width is $8\cdot10^{-19}$, so the simultaneous stopping rule gives the three error bars. [ParityPeakCertificate](../Rati/Condensation/ParityPeakCertificate.lean) also gives an independent check using the two singleton costs at opposite corners.

```sh
lake build Rati.Condensation.ParitySweepDecimal examples.CondensationAudit
python3 -B examples/parity_peak.py
python3 -B examples/parity_peak.py 0.16 1/8 1/7
```

The [Python example](../examples/parity_peak.py) uses decimal arithmetic to propose the triple. It verifies the bounds independently by summing the full report tables with rational logarithm bounds. With three arguments it checks the supplied trial. Inside either box it also prints the bounds for both marks before and after one update.

### Arbitrary precision

The decimal sweep supplies a starting point. [`seed_eq_sweep` and `iterate_close`](../Rati/Condensation/ParityNewtonConvergence.lean) connect it to an executable Newton iteration. After $n$ further steps the computed rational triple $z_n$ satisfies

$$
\|z_n-z_\star\|_\infty \le 2^{-b_n},\qquad b_n=19+40\cdot 2^n.
$$

For example, three steps give 339 bits of absolute accuracy. To request a **width** directly, call `Masks.Priority.Refinement.enclose b`. [`enclose_spec`](../Rati/Condensation/ParityPeakPrecision.lean) proves that all four returned intervals contain their targets and each has width at most $2^{-b}$. The fields `p`, `q`, `r` and `value` give the noise, first mark, second mark and peak in nats. Each interval has rational endpoints `lo` and `hi`.

For **known rational noise**, [`Fit.compareNoise b p`](../Rati/Condensation/ParityThresholdTest.lean) uses just the noise interval. Here are two inputs inside the earlier $10^{-18}$ error bar.

```lean
open Rati.Condensation.NoisyParity.Refined
#eval Fit.compareNoise 58  0.1589556828741161572306  -- undecided
#eval Fit.compareNoise 90  0.1589556828741161572306  -- noGain
#eval Fit.compareNoise 90  0.1589556828741161572307  -- helps
```

The two inputs differ by $10^{-22}$. The [Lean example](../examples/Condensation.lean) checks both answers in the kernel and proves the unrestricted mask comparison in each case. Every fixed-precision calculation terminates. An undecided result implies $|p-p_\star|\le 2^{-b}$. The comparison is eventually definite for every $p\ne p_\star$, and stays undecided at every precision exactly at equality. This says nothing about whether $p_\star$ is rational. For **unknown noise**, the [stream monitor](PARITY_SAMPLING.md#checking-an-unbounded-stream) uses this precision control alongside a sampling error bound.

#### Why the precision doubles

Use the [three discrepancies](../Rati/Condensation/ParityNewton.lean)

$$
F=(2B-h(p),\;2A-h(p),\;2H_3+h(p)-2\log 2).
$$

Their common zero is the crossing. This choice of the last equation removes both conditional costs from that row. The approximate derivative has the [sign pattern](../Rati/Condensation/ParityNewtonMatrix.lean)

$$
M=\begin{pmatrix}
-a&b&0\\
-c&-d&e\\
f&g&h
\end{pmatrix},
\qquad
\det M=a(dh+eg)+b(ch+ef)\ge bef\ge 1.
$$

All eight coefficients lie in $[0,5]$ and $b,e,f\ge1$. The bounds hold throughout the box $[0.15,0.16]\times[0.12,0.13]\times[0.14,0.15]$ at the working precisions. The [linear solve](../Rati/Condensation/ParityLinearSystem.lean) amplifies a residual by at most 150 in maximum norm.

Suppose the incoming coordinate error is at most $\varepsilon=2^{-b_n}$. Compute the logarithms to error at most $\varepsilon^2$. [Rounded Horner evaluation](../Rati/Condensation/PrecisionSeries.lean) keeps the same binary grid at each stage. The squared argument is at most $1/9$, so rounding errors form a geometric sum. [`logBits_error`](../Rati/Condensation/PrecisionLog.lean) accounts for the reduction of the argument to $[1,2]$.

For the [entropy remainder](../Rati/Condensation/PrecisionTangent.lean) the key bound is
$0\le x-y+y\log(y/x)\le (y-x)^2/x$ for positive $x,y$. Every base mass is at least $1/100$. Including products of probabilities and errors in the computed slopes, the [residual](../Rati/Condensation/ParityNewtonResidual.lean) for the true correction $z_\star-z_n$ is at most $2000\varepsilon^2$. Solve $M v=-\widehat F$ in rationals and round $z_n+v$ to $2b_n$ binary places. [The new error](../Rati/Condensation/ParityNewtonStep.lean) is at most
$(150\cdot2000+1)\varepsilon^2\le 2^{19}\varepsilon^2=2^{-b_{n+1}}$.

### Why the bounds hold

**Below the crossing.** Let $D=h(p_\star)-h(p)$. A priority trial in the half-square costs at least $1/4$ nat or at least $V_\star+D/8$. To see the key step, suppose its cost is below $1/4$. Then $h(x)\le 2B$ and $(1-x)h(y)\le 2A$ force $x\le1/5$ and $y\le1/3$.

Raise the noise to $p_\star$ at fixed announcement probabilities. The [transport inequality](../Rati/Condensation/ParityTrialMove.lean) bounds the growth of the singletons by $yD$ and $xD$, while $J$ falls by at least $(1-x-y)D$. Raise each transported mark to at least its crossing value. This only lowers $J$, and each singleton stays below the larger of its transported value and $V_\star$.

On $[q_\star,1/5]\times[r_\star,1/3]$ at the crossing,

$$
2A+2B+5J\ \ge\ 9 V_\star.
$$

The sum is separately concave, so four corners suffice. One is the exact pin. The other three have strict margins. For $T$ the larger of the original cost and $V_\star$, the transported sum is at most $9T-[5-7(x+y)]D$. Since $x+y\le 8/15$, this forces $T\ge V_\star+D/8$. [ParityPeakFloor](../Rati/Condensation/ParityPeakFloor.lean) proves the comparison. The entropy tangent at the crossing turns either lower bound on the cost into the required noise error estimate.

**Above the crossing.** The gate already gives $U>V_\star$. For the error bound, use $R\ge a-V(p)$. [ParityPeakDrop](../Rati/Condensation/ParityPeakDrop.lean) proves

$$
V(p)\le V_\star-\frac{h(p)-h(p_\star)}{3}.
$$

Through $p=1/5$, subtract $h(p)-h(p_\star)$ from both crossing marks, then transport at fixed announcement probabilities. The [marginal gain bound](../Rati/Condensation/ParityJointVariation.lean) controls the cost of reducing the marks. This gives the displayed drop and enough spread near the crossing. From $1/5$ onward, silence gives $R\ge 3h(p)/2-\log 2$. Concavity places this last bound above the line of sharp slope through the crossing, with equality in the limit at independence.

The two **budget** marks also have a unique peak at the transition. [They rise strictly](../Rati/Condensation/ParitySearchRise.lean) on the gate side, where they describe a hypothetical priority rule at the gate singleton budgets. This gives a [single bound on the grid of events needed at all noises](PARITY_SEARCH.md#choose-one-mask-before-learning-the-noise).

## Can one fixed mask ever be optimal?

Fix one finite mask law $\mu$. Let the other reader choose any finite law, even a different one for each noise level. Either reader can have priority. In the question below, **optimal** means attaining the minimum over *all* mask laws. Restrict attention to $p>p_\star$, since the gate works on every pair of masks through the crossing.

Write $q(p),r(p)$ for the first and second marks from the pin. At the crossing they are approximately $q_\star=0.126737$ and $r_\star=0.147186$. The [event test](PARITY_EQUALITY.md#the-event-test) says that $\mu$ needs a subset of mass $q(p)$ or $r(p)$. The partner can supply the other probability with a biased bit.

* For a subset of mass $0<x<q_\star$, there are **two** matches. It supplies the first mark at a lower noise and the second at a higher noise.
* For $q_\star\le x<r_\star$ there is just the second match. At $x=q_\star$ the first match is at the excluded crossing.
* All other masses give no matches.

Consequently a fixed mask has only finitely many matches, at most twice the number of distinct subset masses in $(0,r_\star)$. A match exists precisely when **one atom has mass below $r_\star$**. Necessity follows by choosing an atom in a matching set. For sufficiency take the singleton event and use the inverse of $r$.

For a uniform mask of size $N$ this is simply $N\ge7$. Uniform masks of sizes seven and eight have only one usable positive mass apiece. The first has one match, the second has two. A larger law can have additional matches from larger subsets.

| Event mass | Role | Flip probability, rounded |
|---:|:---|---:|
| $1/7$ | second | 0.1620618924 |
| $1/8$ | first | 0.1606908203 |
| $1/8$ | second | 0.1758869351 |
| $1/100$ | first | 0.3748933083 |
| $1/100$ | second | 0.3752685832 |

[Any strict improvement](PARITY_SIZE.md) asks less than exact attainment. The pair of uniform sizes eight and seven already **improves** on the fair binary value at $p=0.16$, where neither event matches its pinned rate exactly.

[ParityPartner](../Rati/Condensation/ParityPartner.lean) proves the atom criterion, size cutoff and exact two-point set for size eight using `Masks.middleFlags`, proved in [ParitySolution](../Rati/Condensation/ParitySolution.lean). [The finiteness proof](../Rati/Condensation/ParityPeakMasks.lean) applies on the entire branch $p_\star<p<1/2$. [The example script](../examples/parity_pinning.py) checks the displayed noise brackets by enclosing the marks on both sides with rational logarithm bounds.

## Why the three costs can fall together

At a fixed pair of mark rates the singleton costs increase weakly with noise. To prove the optimal value decreases we need a way to adjust the marks while also controlling the joint cost. The useful quantities to scale are the two **announcement probabilities**.

Let $p_\star\le p<p'<1/2$, $d=1-p$, $d'=1-p'$, and set

$$
\delta=h(p')-h(p),\qquad f=1-2\delta,\qquad
Q=fq,\qquad R=f\,\frac{(1-dq)r}{1-d'Q}.
$$

At the new noise the first two probabilities $q/2,(1-dq)r/2$ have both been multiplied by $f$. The remaining mass goes to silence. Thus by concavity the new message entropy satisfies $H'\ge fH$.

For a pinned rule, $H=I+V\le\log 2-h(p)/2<1/2$ and $I' = I-\delta$. If the two singleton costs $A,B$ fall strictly, so does the joint cost, since

$$
J'=I'+A'+B'-H'<J-\delta+(1-f)H\le J.
$$

**Paying for the increase in noise.** Suppose $0<q\le r\le0.15$. As an intermediate step keep both announcement probabilities fixed. At $p'$ use $q$ and $y=(1-dq)r/(1-d'q)\le r$. The [entropy comparison](../Rati/Condensation/ParityTransport.lean) `carried_growth` bounds the increase in $A$ by $r\delta$. Here $2A=h(pr)+(1-q)h(dr)$. The increase in $B$ is at most $q\delta$ by the same result with the first argument set to zero.

Now decrease the marks to $Q=fq$ and $R\le fy$. On $(0,0.15]$ the entropy slope is at least $1.7$ and the entropy is at most $0.44$. Applying these bounds to the two terms of $2A$ gives

$$
2\big(A(p',q,y)-A(p',Q,R)\big)
\ \ge\ (1-f)\big(1.7(1-dq)r-0.44q\big)
\ >\ (1-f)r=2r\delta.
$$

Indeed $1.7\cdot0.85-0.44=1.005>1$. Setting the first argument to zero gives the strict saving for $B$ as well. [ParityDilution](../Rati/Condensation/ParityDilution.lean) proves these comparisons in `singleton`, `entropy_bound` and `improve`.

**Why the small-rate assumption persists.** Start at the crossing, where $q_\star<r_\star<0.15$ is [certified](../Rati/Condensation/ParityBracket.lean). The comparison reaches every higher noise and proves the strict peak. At fixed marks, concavity gives monotonicity of the singleton costs in $p$. A smaller budget at a higher noise therefore permits a strictly smaller first mark. The smaller first mark leaves the second reader less often preempted, forcing the second mark down too. Thus $q,r$ stay within the required range. The same comparison can now start at any $p\ge p_\star$.

## Why every intermediate mark occurs

Extend the marks to $(0,0)$ at independence. On the closed noise interval $[p_\star,1/2]$ their graph inside the unit square is given by

$$A=B=J,\qquad B\le\log 2-h(p).$$

The pinning theorem gives uniqueness in the interior and at the crossing. At independence $B\le0$ forces $q=0$, then $A=0$ forces $r=0$. All the displayed conditions are closed. The graph is compact, so its projection onto the noise interval has continuous inverse. [ParityPinCurve](../Rati/Condensation/ParityPinCurve.lean) proves continuity and applies the intermediate value theorem. Strict decrease gives uniqueness, and $q<r$ orders the two matches.

```sh
lake build Rati.Condensation.ParityPartner examples/Condensation.lean
python3 -B examples/parity_pinning.py
```
