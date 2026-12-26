# Which noise level is hardest?

The [pinning formula](PARITY_PINNING.md) has a unique peak. The switch from an agreement gate to ordered flags occurs at exactly the hardest noise level.

$$
p_\star \approx 0.158955682874116,
\qquad
V_\star = \tfrac12 h(p_\star) \approx 0.218967049483\ \text{nats}.
$$

Below the crossing $V(p)=h(p)/2$ increases strictly. Above it $V(p)$ and **both** optimal mark probabilities decrease strictly to zero. Thus each score between zero and $V_\star$ occurs at exactly two noise levels. Each usable mark probability occurs at most once in each priority position.

**What Lean proves directly.** [ParityPeak](../Rati/Condensation/ParityPeak.lean) and [ParityPinCurve](../Rati/Condensation/ParityPinCurve.lean) prove these statements about $V$, with the priority construction available at the crossing. They use no table search. The unrestricted optimum is bounded by $V$ everywhere, so it is strictly below $V_\star$ away from the crossing. Establishing equality at that one point suffices for the unrestricted peak. [ParityPeakMasks](../Rati/Condensation/ParityPeakMasks.lean) makes this precise in `optimum_peak`. Its `peak_of_four` uses just the [threshold check](PARITY_THRESHOLD.md). The full unrestricted curve and all equality cases use [three external checks in the middle interval](PARITY_EQUALITY.md#what-the-checker-must-distinguish).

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

[ParityPartner](../Rati/Condensation/ParityPartner.lean) proves the atom criterion, size cutoff and exact two-point set for size eight under `MiddleFlags`. [The finiteness proof](../Rati/Condensation/ParityPeakMasks.lean) on $3/10\le p<1/2$ is unconditional. The inverse statements about the marks themselves are unconditional everywhere. [The example script](../examples/parity_pinning.py) checks the displayed noise brackets by enclosing the marks on both sides with rational logarithm bounds.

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
