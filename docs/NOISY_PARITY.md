# Optimal approximate condensation for noisy parity

**How much does the best model have to overpay on its worst observation block?** For the two reports with independent fair binary masks in [the perturbation experiment](CONDENSATION.md#noisy-parity-with-the-masks-intact), the minimum over arbitrary finite extensions is

$$
\boxed{T(p)=\min\{h(p)/2,\ \log 2-h(p)\}},\qquad 0<p<1/2.
$$

Here $h$ is binary entropy in nats. A model must reconstruct both reports exactly. The approximation is in the conditioned scores. We minimize the maximum **additive** excess over the left, right and joint blocks. The empty block costs zero. The result depends on this choice of loss.

Write $B,C$ for the two parities, $X,Y$ for the full two-bit reports, $L=\log 2$ and $I=L-h(p)$. Each report has uniform mass $1/4$ on its four values. A specific pair has mass $(1-p)/8$ for matching parity and $p/8$ otherwise.

| Regime | Optimal shared labels up to renaming | Worst excess |
|---|---|---|
| $p<p_*$ | AND or OR of the two parities | $h(p)/2$ |
| $p=p_*$ | Either of those, or a constant | $L/3$ |
| $p>p_*$ | A constant | $I$ |

The unique crossover satisfies $h(p_*)=2L/3$ and $0.17395<p_*<0.17396$. The table describes the partition of positive support induced by the shared slot. Each private slot may be recoded as long as its reader can decode the report and the report together with the shared slot determines the private slot.

**Checked in Lean.** In [ParityConverse](../Rati/Condensation/ParityConverse.lean), `Noise.minimum` proves attainment and the lower bound. Apply `unrestricted_lower` to a projection with the prescribed law and a proof of exact decoding. The encoder may see both masks and use auxiliary randomness. The realized support must be finite. The slots have arbitrary alphabets, with no symmetry or agreement requirement.

The crossover above compares optimizers for **fixed fair binary masks**. Allowing the mask laws to change gives a different [threshold near $0.158956$](PARITY_THRESHOLD.md). Above it, some independent masks permit strict improvement. Its converse combines Lean with an external interval proof. The [pinning formula](PARITY_PINNING.md) gives the optimized value through $p=1/5$ with a second interval check. Lean proves [unrestricted equality for $31/64\le p<1/2$](PARITY_EXACT_FLAGS.md) without either check.

`optimal_shared_iff` characterizes the best shared labels with raw private reports. `optimal_iff` gives the full equality case for arbitrary decodable records. `strict_of_random` proves strict loss if **any nonempty slot** distinguishes two copies of the same report pair. [ParityEstimates](../Rati/Condensation/ParityEstimates.lean) proves the numerical enclosure and uniqueness in `crossover`. The [examples](../examples/Condensation.lean) cover both sides of the switch and the three-way tie at equality.

## What randomness buys

Keep the common answer when $B=C$. If the two parities differ, output 1 with probability $q$ on an independent tie coin. The extreme rules $q=0,1$ are AND and OR. These are symmetric between the readers but favor one of the two labels. The fair tie preserves both symmetries in distribution.

At the selected flip rate $p=0.046$, the worst excesses in nats are

| Shared record | Worst excess |
|---|---:|
| Canonical components, now constant | 0.506582548 |
| Original left parity | 0.186564632 |
| Fair random tie on disagreement | 0.109495453 |
| AND or OR | **0.093282316** |

Thus a genuinely stochastic label can beat **both** previous constructions. It cannot beat the best deterministic one. It can approach that cost arbitrarily closely on the low-noise side. The bit favoring one label compresses the ambiguity into a single conditional branch per reader. If label symmetry is required, this optimizer may be inadmissible. [Symmetry and bundles](PARITY_SYMMETRY.md) solves the symmetric binary problem, including priority rules using the private masks, and studies what happens with several bits.

A utility caveat matters here. On a disagreement, AND deliberately forgets which parity came from the left instrument. The original parity still wins if the only goal is to restore that bit from the shared slot. The [spectral mode](CONDENSATION.md#the-slowest-mode-and-the-original-concept) retains a distinct symbol for disagreement. These three objectives select different records.

## 1. Reduction to one shared variable

Let $S$ be the shared slot on any finite probability-preserving extension. Each incident bundle determines its own observation and $S$, so its entropy is at least $H(X,S)$ or $H(Y,S)$. The singleton score is exactly the incident bundle entropy. The sum of the singleton scores equals the joint score plus $H(S)$. Replacing the private slots by the two raw reports attains both lower bounds simultaneously. This is [`TwoReader.lower` and `TwoReader.raw_worst`](../Rati/Condensation/TwoReader.lean).

Consequently the optimal excesses at fixed $S$ are

$$
a=H(S\mid X),\qquad b=H(S\mid Y),\qquad
c=I+a+b-H(S)=H(S\mid X,Y)+I(X;Y\mid S).
$$

The final expression shows why choosing a fresh random switch between two strategies does not just average their costs. A switch that has to be represented can itself incur entropy.

For the [tie rule](../Rati/Condensation/ParityTie.lean) above,

$$
a=b=\tfrac12[h(pq)+h(p(1-q))],\qquad
H(S)=h((1-p)/2+pq).
$$

Indeed, given a report of parity zero the chance of 1 is $pq$. Given parity one the chance of 0 is $p(1-q)$. With AND, the two singleton excesses are each $h(p)/2$, and $c=L-h((1-p)/2)\le pL\le h(p)/2$ by the entropy chord from zero to one half. A constant has excesses $(0,0,I)$. This proves [attainment of the displayed target](../Rati/Condensation/ParityOptimum.lean).

With a fair coin the worst cost is $h(p/2)$ because $c=2h(p/2)-h(p)$. More generally, when $h(p)/2<I$, continuity at $q=0$ gives strictly positive biases beating both old costs. Strict concavity gives $a>h(p)/2$ for $0<q<1$. The rest of the proof rules out improvements from **any** channel, including ones using the private masks.

### A shorter verified lower bound for agreement-preserving concepts

Suppose a bit $V$ read from $S$ agrees with $B$ whenever $B=C$. Its behavior on disagreements may depend arbitrarily on both masks and any auxiliary randomness. For each fixed left report, the conditional probability $r$ of $V\ne B$ is at most $p$. The error bit is computable from that report and $S$, so the local entropy cost is at least $h(r)\ge r h(p)/p$. Apply the same argument on the right. Exactly one of the two predictions is wrong on each disagreement and neither is wrong otherwise. Thus
$$
a+b\ge \frac{h(p)}{p}\big(\Pr[V\ne B]+\Pr[V\ne C]\big)=h(p).
$$
This is the argument of [`separating_lower`](../Rati/Condensation/ParityLower.lean). Combined with the constant alternative and the private-slot reduction, `lower_on_agreements` proves the target lower bound on this class. For an example outside the class, share just the two masks. This gives four labels, each of which can occur both when $B=C=0$ and when $B=C=1$. The [Lean example](../examples/Condensation.lean) uses the unrestricted equality case to prove strict loss for every $0<p<1/2$.

## 2. A binary event test for all alphabets

Suppose $a,b,c\le T$. For any set of shared labels form the event $A$ that $S$ lands in that set. Replace $A$ by its complement if necessary so $t=4\Pr(A)\le2$. Let $r_i=\Pr(A\mid X=i)$ and $s_j=\Pr(A\mid Y=j)$, sorting the two vectors separately in decreasing order. Their sums both equal $t$. Forgetting distinctions cannot increase conditional entropy, so

$$
\sum_i h(r_i)\le4T,\qquad \sum_j h(s_j)\le4T.
$$

Each entry of the matrix $4\Pr(A,X=i,Y=j)$ is bounded by $(1-p)/2$, even when $A$ depends on hidden randomness. [ParityEvent](../Rati/Condensation/ParityEvent.lean) derives these constraints from the projection law. Use the following rational upper caps $K$ on this entry and thresholds $d$ for the small events.

| Range of $p$ | $K$ | $d$ | Ceiling on $4T$ | Floor on $I-T$ |
|---|---:|---:|---:|---:|
| $(0,0.15)$ | $0.5$ | $0.60$ | $2h(0.15)$ | $L-1.5h(0.15)$ |
| $[0.15,0.17)$ | $0.425$ | $0.60$ | $4L/3$ | $L-1.5h(0.17)$ |
| $[0.17,0.5)$ | $0.415$ | $0.55$ | $4L/3$ | $0$ |

The bounds use monotonicity of $h$ up to $1/2$ and $T\le L/3$. All decimal thresholds here denote exact rationals. The next two steps show that every event with $d\le t\le2$ must be a full agreeing parity block. A final argument handles the possibility that there is no event this large.

### Middle masses are impossible

Suppose $d\le t\le1.4$. The largest row and column overlap in at most $K$, hence $r_1+s_1\le t+K$. One vector therefore has every entry at most $(t+K)/2$. Its entropy sum is bounded below by

$$
h((t+K)/2)+h((t-K)/2).
$$

Indeed the vector with these two entries and two zeros has the largest possible sorted partial sums. Moving mass toward the larger entries decreases the sum of a concave function, as formalized in [`Side.pack`](../Rati/Condensation/ParityVector.lean). The two-entry bound is concave in $t$ and symmetric under $t\mapsto 2-t$. Since $1.4\le 2-d$, checking that the bound at $d$ strictly exceeds the ceiling suffices for this entire interval. This is [`no_middle`](../Rati/Condensation/ParityEntropy.lean).

### Large masses force the AND or OR partition

Take $1.4<t\le2$. Interchange the readers so the larger tail is $u=r_3+r_4\ge v=s_3+s_4$. Put $g=\min(p,0.18)$. Then $4T\le2h(g)$, since $h(0.18)>2L/3$.

1. **The tail is below $1/4$.** If $r_3>1/2$, then $r_2\le(2-r_3)/2<3/4$. The middle two entropies alone sum to at least $2h(1/4)>4L/3$. Otherwise both tail entries are at most $1/2$. If $u\ge1/4$, their combined entropy is at least $h(1/4)$ by reducing their sum to $1/4$ and concentrating it. Also $1/8\le u/2\le r_2\le1-u/2\le7/8$. Adding $h(1/8)$ gives the same contradiction.

2. **In fact $u<g$.** Suppose $g\le u<1/4$. Concentrating the tail and the leading pair separately gives
   $$
   \sum_i h(r_i)\ge h(u)+h(t-u-1).
   $$
   The second argument lies in $(0.4-u,1-u]$. At the lower endpoint $h(u)+h(0.4-u)>4T$ throughout $[g,1/4]$. Check the endpoints by concavity. At $g$ use $g<0.4-g<1/2$. At $1/4$ use $h(1/4)+h(0.15)>4L/3\ge4T$. At the upper endpoint the sum is $2h(u)\ge2h(g)$. Thus equality is the only possibility and requires $u=g$, $t=2$, $4T=2h(g)$ and $r_1=1,r_4=0$ by strict concavity. A full row and an empty row force every column probability into $[p/2,1-p/2]$. The column entropy sum is at least $4h(p/2)>2h(p)\ge4T$, a contradiction.

3. **The tail vanishes.** The leading two rows and columns intersect in at most $2(1-p)$ total scaled mass. Each leading row intersects the two leading columns in at most $1-p$. Consequently
   $$
   r_1+r_2\le2(1-g)+u,\qquad
   r_i\le1-g+u\quad(i=1,2).
   $$
   Also $r_2\ge t-u-1>0.4-u>g$. Thus the deficits $z_i=1-r_i$ lie in $[g-u,1-g]$ and sum to at least $2g-u$. Truncate each deficit above $g$. This can only lower its entropy and leaves the sum at least $2g-u$. The smallest sum of the two entropies on this interval is therefore at least $h(g-u)+h(g)$, by concentrating the remaining deficit. Adding the tail costs another $h(u)$. Strict concavity gives $h(g-u)+h(u)>h(g)$ if $0<u<g$. Hence $u=v=0$.

With zero tails the top two rows have probabilities in $(g,1-g]$. Equality forces both to be $1-g$. This requires $g=p$ and $4T=2h(p)$. All four selected cells must saturate the entry cap $(1-p)/2$ and hence have matching parity. There are exactly two reports of each parity on each side. The event is precisely one whole agreeing parity block. Conversely each such block defines AND or the complement of OR.

[`Side.large`](../Rati/Condensation/ParityLarge.lean) uses a shorter contradiction in step 2. A full row sends at least $p\ge g$ into the last two columns. The same equality argument applied to the columns would force the last column to be empty. Full support makes that impossible. [`Rows.agreement`](../Rati/Condensation/ParityRectangle.lean) then identifies the saturated cells, including all their copies in the extension.

### Recovering the entire shared partition

If there is such a large event $A$, each of its two conditional entropies is $h(p)/2=T$. Both are already as large as the budget for $S$. Since $A$ is a function of $S$, the chain rule forces $H(S\mid X,A)=H(S\mid Y,A)=0$. On each side of the cut, $S$ is therefore a common function of the reports.

The selected block is a complete two-by-two rectangle. The complement is the union of the other three parity rectangles, connected by shared rows and columns. Within each region all positive copies of an observation pair must agree as well. Hence $S$ is constant separately in these two regions. Up to recoding it is the cut itself. [ParityCut](../Rati/Condensation/ParityCut.lean) proves this by joining any two points in a region through a corner of their report pairs.

## 3. Why a rare label cannot win

It remains possible that **every** event of probability at most one half has mass less than $d/4$. Then some single label has mass greater than $1-d/4$. Otherwise either a single label or its complement supplies a forbidden event, or all labels have mass below $d/4$ and one can accumulate them until the sum first reaches $d/4$. That sum is below $d/2<1/2$.

Call the exceptional, high-mass label 0. Use the event $A=\{S\ne0\}$ and the same scaled masses $t,r_i,s_j$ as above. If $t=0$ we have the constant model. Suppose $0<t<d$. We will show
$$
G=H(S)-H(S\mid X)-H(S\mid Y)<I-T.
$$
Then $c=I-G>T$, ruling out the model.

### A likelihood bound that permits arbitrarily many rare labels

Write $F(x)=-(1-x)\log(1-x)$. The contribution of label 0 to $G$ is exactly
$$
F(t/4)-\frac14\sum_i F(r_i)-\frac14\sum_j F(s_j).
$$
For each other label $z$ of mass $m$, let $Q$ be the conditional law of $(X,Y)$ at that label, with marginals $Q_X,Q_Y$. Its contribution is
$$
m\,\mathbb E_Q \log(16m Q_X(X)Q_Y(Y))
\le m\,\mathbb E_Q \log(16m Q(X,Y))
\le m\log(4K).
$$
The first step subtracts the nonnegative mutual information under $Q$. The second uses $mQ(i,j)\le\Pr(X=i,Y=j)\le K/4$. Summing this bound costs only $(t/4)\log(4K)$ no matter how many labels occur.

The [Lean proof](../Rati/Condensation/ParityRare.lean) obtains the same bound for all rare labels at once. Form two records $U,V$ that both retain $S$. When $S=0$ erase both reports, and otherwise keep $X$ in $U$ and $Y$ in $V$. Since both records determine $S$, submodularity gives
$$
H(S)+H(U,V)\le H(U)+H(V).
$$
The erased atom contributes $F(t/4)$ to $H(U,V)$. Each other joint atom determines one report pair and has mass at most $K/4$. Thus $H(U,V)\ge F(t/4)-(t/4)\log(K/4)$. Expanding the entropy change on erasure gives
$$
4H(S\mid X)=\sum_i F(r_i)+4H(U)-4F(t/4)-t\log 4,
$$
and likewise for $Y,V$. Substitution gives $4G\le t\log(4K)+4F(t/4)-\sum_i F(r_i)-\sum_j F(s_j)$.

### Concentrating the common label

Let $w=\min(t,K)$. The eight numbers formed by concatenating $r$ and $s$ have sum $2t$. The largest is at most $t$. The largest two sum to at most $t+w$, since two entries on one side sum to at most $t$ and a row and column overlap in at most $K$. Thus $(t,w,t-w,0,\ldots,0)$ has larger or equal sorted partial sums, using $t\le d\le2K$. Concavity of $F$ implies that this concentrated vector gives a lower bound for the sum of the eight $F$ terms. We obtain
$$
G\le J_K(t)=\frac{t\log(4K)+4F(t/4)-F(t)-F(w)-F(t-w)}{4}.
$$

The function is convex on each of $[0,K]$ and $[K,d]$. Indeed $F''(x)=-1/(1-x)$, so in $4J_K''$ the positive term $1/(1-t)$ alone outweighs $-1/(4-t)$. At zero $J_K(0)=0\le I-T$. At $K$ and $d$ the bound is strictly below the floor on $I-T$ in the table. Linear interpolation gives strict inequality everywhere for $0<t\le d$.

[`common_bound` and `gain_lt`](../Rati/Condensation/ParityEntropy.lean) prove the concentration and strict interpolation steps. This rules out the last nonconstant case and completes the shared-label classification on every finite positive extension.

### When can the private slots change?

Relative to raw reports, let $e_X,e_Y\ge0$ be the extra entropy in the two incident bundles. The three excesses become $a+e_X,b+e_Y,c+e_X+e_Y$. With AND or OR both singleton bounds are tight. With a constant the joint bound is tight. In every case equality requires $e_X=e_Y=0$. Under exact decoding this is equivalent to the left private slot being determined by $(S,X)$ and the right one by $(S,Y)$. These conditions also suffice. The empty slot never enters the score.

## 4. Reproducing the checks

From the repository root run

```sh
lake build Rati.Condensation.ParityConverse
lake build examples/Condensation.lean
python3 examples/noisy_parity_bounds.py
```

For an optional kernel replay of the entire proof and its imports in a fresh environment, run `LEAN_NUM_THREADS=1 lake env leanchecker --fresh Rati.Condensation.ParityConverse` after building. This takes several minutes.

Lean checks the event and gain bounds by clearing rational coefficients in logarithms and comparing products of rational powers. To locate the crossover it uses seven terms of a logarithm series with a proved error bound, then continuity and strict monotonicity of binary entropy.

The independent [Python verifier](../examples/noisy_parity_bounds.py) checks the numerical comparisons using rational endpoints. After reducing logarithm arguments to $1\le x\le2$, it sums the first 16 terms of $2\sum_{j\ge0} z^{2j+1}/(2j+1)$ with $z=(x-1)/(x+1)$. The omitted tail is bounded by $2z^{33}/(33(1-z^2))$. Decimal outputs are for readability. All comparisons are made before rounding.

The assumption of **two equally likely mask values per parity** fixes the four row and four column probabilities, the entry cap and the particular event bounds above. For arbitrary finite independent masks the [low-noise minimum](PARITY_MASKS.md#why-the-old-minimum-survives-at-low-noise) remains $h(p)/2$ whenever $h(p)\le L/2$, including at $p=0.046$. At $p=0.16$ [three shared labels suffice to beat the table](PARITY_THRESHOLD.md#a-small-example-inside-the-gap). With a left mask event of probability $1/8$, [a single shared bit suffices](PARITY_MASKS.md) throughout $0.17\le p\le0.18$. Different score weights remain outside these theorems. See [symmetry and bundles](PARITY_SYMMETRY.md) for the separate problem of imposing symmetry on a shared bit.
