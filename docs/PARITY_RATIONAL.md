# Can finite fair coins attain the optimum?

**For rational noise $p>p_\star$, no finite supply of fair private bits attains the best one-pair cost.** The same holds for any pair of finite rational mask laws. Yet their infimum is the real optimum, and two suitably biased coins with real probabilities attain it exactly.

The distinction already matters at $p=1/5$. An encoder can use any finite alphabet, any private slots and any additional finite random seed with arbitrary real weights. It still needs access to a local event of irrational probability on at least one side to attain the optimum. A seed hidden from the readers cannot supply that event.

| Noise, assumed rational | What finite rational masks permit |
|---|---|
| $0<p\le p_\star$ | Every pair of laws admits the optimum via the gate |
| $p_\star<p<1/2$ | Every fixed pair has a strict gap. Longer streams approach the optimum |

Here $p_\star\simeq0.158955682874116157$ is the [gate to flags transition](PARITY_THRESHOLD.md). The statement about equality is conditional. **The proof does not decide whether $p_\star$ is rational.** It also does not decide which of the two event probabilities has to be irrational.

**How fast can we approach it?** With $k$ independent fair bits per reader, the [integer search](PARITY_SEARCH.md) achieves additive error at most $2^{-k}$ nats, uniformly over rational noise. For real noise the minimum on these masks lies within $0.6\cdot 2^{-k}$ nats. A [single lower-entropy law](PARITY_SEARCH.md#choose-one-mask-before-learning-the-noise) works for all noises at the same resolution.

## What a finite table can and cannot exhibit

The [recognition test](PARITY_RECOVERY.md) takes unnormalized rational weights and two report maps. If the experiment is a noisy parity refinement, its noise is rational. For $p\ge p_\star$ a pair of optimal flags needs conditional probabilities $q,r$ on the same chosen bit value. Every such conditional probability in a rational table is rational. The arithmetic obstruction below therefore rules out flags, including inside every finite hidden extension by the [descent of local events](../Rati/Condensation/ParityRefinedValue.lean).

[`Experiment.rational_iff` and `no_rational_split`](../Rati/Condensation/ParityRational.lean) give two consequences. The fixed table attains the private optimum exactly on the gate side. Also the [same-source tie with widely separated prediction errors](CONDENSATION_PRIVATE.md) cannot occur exactly with rational weights. There is no conflict with the nine-world construction, which uses real probabilities.

For any finite rational parity experiment above the crossing let $v_k$ be the minimum after supplying each reader with $k$ independent draws of a nonconstant finite rational random variable. The two streams can use different laws. Then
$$
v_k\downarrow V_{\rm priv},\qquad
v_k>V_{\rm priv},\qquad
\forall k\ \exists j>k\quad v_j<v_k .
$$
The [stream theorem](../Rati/Condensation/ParityCoins.lean) permits plateaus. Its convergence part holds for [arbitrary finite pairs](CONDENSATION_FORECASTS.md#replacing-real-probabilities-with-finite-randomness). The strict inequality for every finite $k$ uses noisy parity. Increasing the private draw count here leaves the number of report pairs at **one**. [Coding several pairs together](CONDENSATION_TWO.md) changes a different parameter.

## Why one mark must be irrational

The theorem is stronger than a test at a particular numerical root. For **any** $0<p<1/2$ and $0<q,r<1$, the three costs of the priority code cannot all be equal with $p,q,r$ rational. The [pinning theorem](PARITY_PINNING.md) gives exactly this tie for the optimal flags. See [`irrational_of_tie` and `irrational_mark`](../Rati/Condensation/ParityIrrational.lean).

Suppose all three are rational. Choose a prime $\ell$ dividing the reduced denominator of $2p$, which is strictly between zero and one. Let $v$ count the exponent of this prime in a positive rational, negative in the denominator. Every rational linear identity among logarithms of positive rationals remains true upon replacing $\log$ by $v$. Clear denominators in the coefficients and exponentiate to get a product identity. [LogRelation](../Rati/Condensation/LogRelation.lean) verifies this step. Write
$$
h_v(t)=-t\,v(t)-(1-t)v(1-t),\qquad
a=-v(p)>v(2),\quad B=v(pq),\quad C=v(pr).
$$
The [prime rules](../Rati/Condensation/LogPrime.lean) give $v(1-p)=v(p)$. If $v(t)<0$ then $h_v(t)=-v(t)$. If $v(t)\ge0$ then $h_v(t)\le-t\,v(t)$, with equality when $v(t)>0$.

Double the three message probabilities so their weights are $q,u,d$ with
$$
w=1-(1-p)q,\qquad u=wr,\qquad d=2-q-u.
$$
The two [transferred equalities](../Rati/Condensation/ParityPrime.lean) are
$$
\begin{aligned}
L &= h_v(pq)+h_v((1-p)q)
   = h_v(pr)+(1-q)h_v((1-p)r),\\
qv(q)+uv(u)+dv(d)&=2a-L .
\end{aligned}
$$
The two expressions for $L$ force [the same sign case](../Rati/Condensation/ParityPrimeSigns.lean) for $B,C$.

**Both negative.** Now $2B=(2-q)C$, hence $C<B<0$. Also $v(u)=v(q)+C<v(q)$. The second equality gives $v(d)>v(q)$ because the three exponents have weighted average $v(q)$. In the sum $q+u+d=2$ the unique lowest exponent therefore belongs to $u$, so $v(q)=v(2)-C$. But
$$
q(-C)=2(B-C).
$$
The left side has exponent at least $v(q)$. The right side has exponent strictly less than $v(2)+B-C<v(q)$, since $v(j)<j$ for every positive integer $j$. This [rules out the first case](../Rati/Condensation/ParityPrimeNegative.lean).

**Both nonnegative.** Here $v(q),v(u)\ge a$, so $v(d)=v(2)$. Put $z=1-pq$. Expanding the first expression for $L$ gives
$$
uC=d(a-v(2))+zv(z)+(w-u)v(w)>0 .
$$
Consequently $C>0$ and the second expression for $L$ becomes $-uC$. Substitution gives
$$
qB+uv(w)=d(a-v(2)).
$$
If $B>0$ then $v(w)=0$. If $B=0$ the first term vanishes. Either way the positive term on the left has exponent at least $a$. On the right the exponent is $v(2)+v(a-v(2))<a$. This [rules out the second case](../Rati/Condensation/ParityPrimePositive.lean).

All inequalities use exact prime exponents. Increasing the precision of a decimal enclosure alone could never settle this issue.
