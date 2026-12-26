# How large must a uniform mask be to help?

A biased bit can make a positive mark arbitrarily rare. A uniform mask on $N$ values has a smallest positive event probability of $1/N$. Close to independence this difference decides whether a shared record can save anything at all.

Consider two independent uniform masks of common size $N$. Let $N_{\min}(p)$ be the least size that beats the [fair binary minimum](NOISY_PARITY.md), allowing arbitrary shared records, private encodings and finite extensions. This asks for **any strict improvement**. [Attaining the unrestricted minimum](PARITY_PEAK.md#can-one-fixed-mask-ever-be-optimal) is a different requirement.

Write $I=\log 2-h(p)$, $L=\log(1/I)$, and let $W$ be the [largest saving](PARITY_HIGH_NOISE.md) over the constant message, optimizing both mask laws. As $p$ tends to $1/2$ from below,

$$
\boxed{\displaystyle N_{\min}(p)=\frac{L+\log L+1+o(1)}{2I}},
\qquad
\boxed{\displaystyle \frac{N_{\min}(p)W}{I}\longrightarrow 1.}
$$

For example, at $p=0.499$ a uniform mask needs more than four million values to help. Two independent copies of a suitably biased **binary** law already give at least $99.999227\%$ of the best saving at this noise.

[ParityMaskLimit](../Rati/Condensation/ParityMaskLimit.lean) proves the expansion and both sides of the finite estimate

$$
1-97I\ \le\ \frac{N_{\min}(p)W}{I}\ \le\ 1+12I
\qquad (31/64\le p<1/2).
$$

All the analytic bounds here are Lean theorems. They are independent of the [external middle-interval check](PARITY_EQUALITY.md). The table below uses a separate rational calculation. The separation at $0.499$ is also checked in Lean.

## A test on the smallest atom

Let $\rho$ solve $\rho(1-\log\rho)=I$ in $(0,1)$. Fix **any** two finite independent mask laws. Let $a$ be the smallest positive atom across the two masks. At $p\ge31/64$ the fair binary minimum equals the cost $I$ of keeping the shared record constant.

| Atom size | Conclusion |
|---|---|
| $a\le 2\rho$ | Mark that atom and disclose a positive bit. This strictly improves on $I$. |
| $a\ge 2\rho/(1-96I)$ | Silence is optimal. Every shared record costing at most $I$ is constant. |

In the second case, every optimal private record is a lossless recoding of its own report. This includes models with arbitrary random extensions. In particular, **every fixed pair** of finite mask laws eventually stops helping as the noise rises to $1/2$. The two biases that attain the optimum at each noise must be allowed to change.

[ParityFixedMasks](../Rati/Condensation/ParityFixedMasks.lean) proves both tests and the equality case. For the first test write $q=a$ and $d=1-p$. The message has entropy $h(q/2)$ and the other reader's conditional entropy is

$$
B_p(q)=\tfrac12\big(h(pq)+h(dq)\big)<h(q/2).
$$

The costs are $0,B_p(q),I+B_p(q)-h(q/2)$. At $q=2\rho$, the entropy bound $h(\rho)\le\rho(1-\log\rho)$ suffices. The exact one-sided criterion is $B_p(q)<I$, equivalently $q$ lies below the [first mark at budget $I$](PARITY_PINNING.md#one-inverse-used-twice).

For uniform masks of sizes $N_1,N_2$ use $a=1/\max(N_1,N_2)$. The sufficient size even works for arbitrary positive weights by taking a smallest atom. [ParityUniformSize](../Rati/Condensation/ParityUniformSize.lean) gives the resulting bounds, including rounding for the least common size.

$$
1-96I<2\rho N_{\min}<1+2\rho.
$$

Multiplication by $D=1-\log\rho=I/\rho$ gives $-96ID<2IN_{\min}-D<2I$. The product $ID$ tends to zero and $D=L+\log L+1+o(1)$ by [ParitySavingsLimit](../Rati/Condensation/ParitySavingsLimit.lean). Combining the size bounds with the finite estimates for $W$ gives the reciprocal relation above.

## A veto can save one value

Give both readers a mask event of probability $q$. Each qualifies on that event and a positive bit. Announce just one bit, whether the right reader qualifies **and the left reader does not**. Relative to disclosing only the right flag, this withholds the announcement on a collision. The probability of an announcement is $m=(1-dq)q/2$. Write $b=(q/2)h(dq)$. The three costs are exactly

$$
 A=B_p(q)-b,\qquad B=b,\qquad J=I+B_p(q)-h(m).
$$

The veto transfers an amount $b$ between the singleton budgets while preserving their sum. It also makes the message rarer, so we must still check $B_p(q)<h(m)$. [ParityVeto](../Rati/Condensation/ParityVeto.lean) derives the formulas from the full report law.

At $p=0.499$, take $q=1/4238195$. All three costs are strictly below $I$, yet $B_p(q)>I$. A single atom on a uniform mask of size $4{,}238{,}196$ passes the one-sided test. [ParityVetoExample](../Rati/Condensation/ParityVetoExample.lean) verifies these strict inequalities with rational logarithm bounds in the kernel. The first inverse rules out every one-sided marked subset on all smaller uniform alphabets.

| $p$ | Lower bound on $N_{\min}$ | Size that works | Least one-sided size | $\lceil1/(2\rho)\rceil$ |
|---:|---:|---:|---:|---:|
| 0.484375 | 10,759 | 11,287 | 11,287 | 11,288 |
| 0.490000 | 29,428 | 30,003 | 30,003 | 30,004 |
| 0.492000 | 48,181 | 48,779 | 48,780 | 48,781 |
| 0.499000 | 4,237,383 | 4,238,195 | 4,238,196 | 4,238,197 |
| 0.499900 | 545,246,386 | 545,247,432 | 545,247,432 | 545,247,433 |
| 0.499990 | 66,535,365,351 | 66,535,366,627 | 66,535,366,627 | 66,535,366,628 |

[The script](../examples/parity_size.py) checks both neighbors of the one-sided cutoff and tries a veto at one value below it. The successful size is an upper bound for arbitrary two-sided strategies.

## Why a hidden seed cannot replace a small atom

Suppose a message $S$ costs at most $I$. Write $A=H(S\mid X)$ and $B=H(S\mid Y)$ for the original reports. Since $A+B\le2I<h(p)$, [concentration](../Rati/Condensation/ParityConcentration.lean) gives a label $z$ whose complement has mass $m\le2I$. Call $z$ silence. The closed bound follows by using a label of minimum surprise and testing any proposed strict gap above $2I$.

**Reveal the seed to the left reader.** We now have a deterministic table with the same message law and the same columns. The row report $X'$ refines $X$. Let $\Delta=A-H(S\mid X')\ge0$. The joint cost falls by $\Delta$. We will need this slack because a newly created row can be much smaller than any original report.

Mark a row or column if at least half its conditional mass is nonsilent. Write $s,t$ for the marginal masses of marked rows and columns, $w=\max(s,t)$, and $e$ for the probability that their union predicts nonsilence incorrectly. The [stability estimates](PARITY_HIGH_NOISE.md#why-arbitrary-masks-cannot-save-much-more) give

$$
\Delta+e/16\le I(s+t+32w^2),\qquad
w\le\rho+11w^2+\tfrac52 e.
$$

The first uses only the joint contribution of the silent label. The second uses the singleton budgets and the entropy slope for rare events. [ParityCheapFlags](../Rati/Condensation/ParityCheapFlags.lean) derives $w(1-88I)\le\rho$. If both mask laws have only atoms at least $2\rho/(1-96I)$, even one marked column violates this bound since every column has half the mass of its mask atom. Thus $t=0$. Substituting back gives

$$\Delta+e\le17Is,\qquad (1-61I)m\le\rho.$$

**Return to the original rows.** Each original report has probability at least $\rho/(1-96I)$. Even if it contains all $m$ of the nonsilent mass, silence still has conditional probability at least $35I$ there. After revealing the seed, how rarely can the marked rows be silent?

[RefinementEvent](../Rati/Condensation/RefinementEvent.lean) gives a general answer. If a label has conditional probability at least $u$ on every original report, then on any event $T$ determined by the refined report,

$$
\tfrac12 u\Pr(T)\le H(S\mid X)-H(S\mid X')+\Pr(T,S=z).
$$

To see this, sum the KL inequalities comparing each refined conditional distribution with the coarse distribution. On $T$, for the single coordinate $z$, use $a\log(a/b)-a+b\ge b/2-a$, which follows by applying the usual inequality to $2a,b$ and using $\log2\le1$. This argument also covers coordinates with zero mass.

Take $T$ to be the marked rows. Their silent mass is at most $e$, so $17.5Is\le\Delta+e\le17Is$. This forces $s=0$, then $e=m=0$. [ParityCoarseMasks](../Rati/Condensation/ParityCoarseMasks.lean) proves the transfer, and the [two-reader accounting](../Rati/Condensation/TwoReader.lean) forces equality in both private records.

```sh
lake build Rati.Condensation.ParityMaskLimit Rati.Condensation.ParityVetoExample examples/Condensation.lean
python3 -B examples/parity_size.py
```
