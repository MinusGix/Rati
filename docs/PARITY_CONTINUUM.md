# Continuum concepts under changes of intensity

A concept can be stable across scales even when its decisions on individual points have to change. In one regime the **optimal decision to split is exactly parity**. Two disagreements separate, three stay together, four separate into odd groups, and this continues at every count. Deleting one point can change the roles of all the others.

The cost of a failed prediction changes the picture. At a price of half a nat, whole-word selection is optimal at very low intensity. It loses at intermediate intensity. At sufficiently high intensity any competitive alternative must separate the disagreements on almost every trial. We can bound the transitions without searching a finite list of candidate concepts.

## What the bounds tell us

The intensity $\theta$ is the expected number of disagreements. The order parameter $\sigma$ is the probability that **both** readers receive a nonempty error pattern. W denotes the rule taking the whole word from one reader, with a fair choice of reader. A positive split rate costs an extra $\lambda\sigma/2$ in the exact-word prediction task.

| Price $\lambda$ | Intensity $\theta$ | Unrestricted conclusion |
|---:|---:|---|
| $1/8$ | $(0,0.03]$ | Split precisely the positive even counts, into two odd parts. Thus $\sigma=(1-e^{-\theta})^2/2$. |
| $1/8$ | $[10^6,\infty)$ | W or more than 80% splits. The even-count phase has ended. |
| $1/2$ | $(0,0.32]$ | W strictly beats every positive split rate. |
| $1/2$ | $[0.58,1.52]$ | W loses. A winning branch must split on more than $0.05e^{-\theta}$ of trials. At $\theta=1$ the critical price is at least $0.5427797$. |
| $1/2$ | $[50000,\infty)$ | W or more than 95% splits. |
| $>\log 2$ | Sufficiently large | W strictly wins. |

The large numerical endpoints are conservative sufficient bounds. At price $1/2$ the first boundary beyond which W can be strictly beaten lies between $0.32$ and $0.58$. At that boundary the split branch is separated from W by at least 2.7 percentage points in split frequency. Throughout the middle interval even the probability of seeing two or more points is below 46%. A further change is therefore inevitable. We have not decided between re-entry of W and a phase with very frequent splits, or excluded additional transitions. An intervening change in frequency could be continuous.

The statements about individual rules concern deterministic unordered splits, always followed by a fair orientation. The alternatives in the table refer to individual optimizing branches. They suffice for optimization. Section 5 specifies the compact space in which optimizers exist, and which conclusions hold for approximating ordinary rules. The [Lean module](../Rati/Condensation/Continuum.lean) checks several ingredients. The continuum proofs here are mathematical arguments. The [interval verifier](../examples/parity_continuum.py) checks the numerical claims.

## 1. A formulation in terms of which configurations get reused

Continue the [Poisson limit](PARITY_CRITICAL.md#6-an-optimization-problem-that-survives-refinement). The input $D$ is a Poisson cloud of mean $\theta>0$ with uniform locations in $[0,1]$. The two error endpoints form an unordered partition of $D$, possibly with an empty part. Randomization beyond the fair orientation can be sampled in advance by an independent seed. Concavity of cost in the endpoint law makes a mixture no better than its average component cost.

Let $\Pi$ be the input law, $V=e^\theta$, $A=1/V$, and $\mu=V\Pi$. The mass of configurations of size $j$ under $\mu$ is $\theta^j/j!$. Write $S$ for the set of inputs split into two nonempty parts, $s=\mu(S)=V\sigma$, and $C(e)=1_{e\notin S}$ for nonempty $e$. Let $B(e,f)$ indicate that the rule on $e\cup f$ selects exactly $e,f$ as its two nonempty parts. Distinct Poisson samples are disjoint almost surely. Define
$$
i(e)=\int_{f\ne\varnothing} B(e,f)\,d\mu(f),\qquad
X(e)=C(e)+i(e),\qquad X(\varnothing)=1+V-s.
$$
Here $i(e)$ measures how much a pattern is used by **larger** inputs. The graph with edge indicator $B$ is symmetric. Its ordered edge mass is $2s$. Indeed integrating a function of two complementary nonempty parts against $\mu\otimes\mu$ sums it over ordered decompositions of each input against $\mu$. This follows by choosing $j$ of $j+k$ points, which changes $1/(j+k)!$ into $1/(j!k!)$. Each split contributes two orders.

It follows that $X$ is the density of the sum of the two endpoint laws relative to $\Pi$. In particular $0\le i\le V-1$ and $\int_{e\ne\varnothing} i\,d\mu=2s$. Put $g(x)=x\log x$, $g(0)=0$. Twice the entropy advantage over W, in the renormalized objective of the previous note, is
$$
G=A\left[g(1+V-s)-g(1+V)+\int_{e\ne\varnothing}g(C+i)\,d\mu\right].
$$
The objective improvement is $(G-\lambda\sigma)/2$. The critical price is $\sup_{\sigma>0}G/\sigma$. All sums, probabilities and prices below use this normalization. In particular we never subtract two infinite continuous entropies.

## 2. Exact sparse structure

Let $T=V-1$, $K(x)=g(1+x)-g(x)$. A sufficient region is
$$
T<e^{-1},\qquad
0\le\lambda<1-\log(1+V)-K(T).
$$
The right side tends to $1-\log 2$ as $\theta\downarrow0$ and decreases with intensity. In this region the following two edits give strict improvements whenever their triggering events have positive measure.

**First edit.** Undo every split with at least one part that itself belongs to $S$. If the changed inputs have $\mu$-mass $b$, at most $b$ incoming units are removed from whole labels. There the entropy reward decreases by at most $(1+\theta)b$. On labels in $S$, reducing incoming mass cannot hurt since $g$ decreases on $[0,T]$. Restoring the whole label on an edited input adds $K(i_{\rm new})\ge0$. The empty atom gains at least $b(1+\log(2+\theta))$ because empty and singleton inputs cannot split. This more than pays for the possible loss, and the price term also improves.

**Second edit.** After the first edit, suppose a whole input admits a partition into two nonempty parts that are both whole when encountered separately. Change all such inputs of **one fixed size** to use such a partition, taking the first in a measurable order. Their parts are smaller and stay whole. For each unit changed, the two incoming units gain at least 2, losing the old label costs at most $K(T)$, losing empty mass costs at most $1+\log(1+V)$ and the decision costs $\lambda$. The stated strict inequality makes the net gain positive.

Consequently, up to null sets,
$$
d\in S\quad\Longleftrightarrow\quad
d=a\sqcup b\ \text{for two nonempty } a,b\notin S.
$$
Single points stay whole. Induction on size gives exactly the positive evens. A positive even set is a singleton plus an odd remainder, while two nonempty whole parts must both be odd. In particular every actual split uses two odd parts. The induction is checked by `Continuum.split_iff_even` without assuming any permutation symmetry. Applying the relation to every subset of a finite iid sample is legitimate because each nonempty subset has the corresponding conditional iid location law.

This argument also works along **any sequence approaching the infimum** of deterministic costs. The first edit has a uniform positive gain per unit, so its changed probability vanishes. For each fixed size the second edit then has vanishing probability by the same comparison. On a finite sample there are only finitely many subsets. A union bound gives the recurrence on all of them with probability tending to one. Truncating the Poisson count proves convergence of the split event to parity in probability. In particular the result applies to compact optimizers in Section 5. The recurrence determines the split decision, leaving a further optimization over the odd parts.

### A minimal block statistic

Record whether a block is empty, odd or positive even. Empty acts as identity. Two odd blocks or two positive even blocks give positive even, and odd plus positive even gives odd. No two states can be merged for arbitrary continuations. Odd and empty are distinguished by adding one point, and positive even already has a different decision. The associative merge and correspondence with addition are checked in Lean.

For Poisson blocks the two numbers $\Pr(N=0)=e^{-\theta}$ and $\mathbb E(-1)^N=e^{-2\theta}$ determine the three state masses. Both multiply under independent pooling. Combining $b$ blocks of intensity $\theta/b$ recovers the original state, including the split probability
$$
\sigma=\frac{1+e^{-2\theta}}2-e^{-\theta}
=\frac{(1-e^{-\theta})^2}{2}.
$$
This is an exact fixed point for the **optimal split decision** under subdivision and recombination. The statistic does not reconstruct which particular odd parts were chosen.

## 3. The onset of splitting at a higher price

### A split phase cannot start arbitrarily small

For every intensity and every deterministic rule with $s>0$,
$$
\boxed{\frac{G}{\sigma}\le 1-\log 2+\sqrt{s/2}+s/2,\qquad s=e^\theta\sigma.}
$$
This bound is useful when the split event is rare at fixed intensity. Define $h(x)=g(1+x)/x$ with $h(0)=1$. For $i\ge0$, $g(C+i)\le i h(i)$ even if the incoming label was itself split. Integrating $1+\log u$ between $1$ and $1+x$ and using the tangent at the midpoint gives $h(x)\le1+\log(1+x/2)$. Apply this bound with $T$ on the larger endpoint, and $1+x/2$ as an upper bound for $h(x)$ on the smaller. Thus
$$
h(i(e))+h(i(f))\le2+\log(1+T/2)+\tfrac12\sqrt{i(e)i(f)}.
$$
These are the Lean results `midpoint` and `pair_charge`. Under the ordered edge law $B\,d\mu\,d\mu/(2s)$ the mean product is at most $(\int i\,d\mu)^2/(2s)=2s$. Averaging, then using the empty-atom tangent at $2+T-s$, gives
$$
G/\sigma\le1-\log 2+\sqrt{s/2}+\log\frac{2+T}{2+T-s}.
$$
The last logarithm is at most $s/2$ since $T\ge s$.

At price $1/2$, a tie or improvement with positive splits therefore requires $s>0.05$. In general, for any price above $1-\log 2$ this gives a positive jump bound on every bounded intensity interval. Randomly running a good split policy very rarely need not obey that bound as a *competitor*. It does apply to the deterministic branches and their compact limits. An optimal randomized rule can mix only optimal components having the same endpoint law, by strict convexity of $g$.

### A witness with a strict interval of improvement

Take the whole pattern on odd counts. On a positive even count isolate the leftmost point, keeping the rest together. This is one possible realization of the sparse decision. It uses locations to distinguish equally sized parts. Its unnormalized split mass is $s=\cosh\theta-1$.

For a singleton at position $x$, the incoming degree is
$$
i_1(x)=\theta+\sum_{j\ge3,\ j\ {\rm odd}}\frac{(\theta(1-x))^j}{j!}.
$$
All pairs use the singleton. Larger even inputs use it just when it comes first. Its mean degree is $\theta/2+s/\theta$. For any odd $j\ge3$ the $j$-point endpoint is the remainder after a single earlier point, so $i_j=\theta\min(x_1,\dots,x_j)$. Its mean is $\theta/(j+1)$ and its variance is $\theta^2j/((j+1)^2(j+2))$ by integration of the minimum's tail $(1-x)^j$. Even labels receive no mass.

Use Jensen on singletons and $g''(1+i)\ge1/(1+\theta)$ on larger odd labels. Dropping nonnegative terms above size 11 gives the lower bound
$$
\begin{aligned}
s\,G/\sigma\ \ge\ &g(1+V-s)-g(1+V)+\theta g(1+\theta/2+s/\theta)\\
&+\sum_{j=3,5,\ldots,11}\frac{\theta^j}{j!}
\left[g(1+\theta/(j+1))+
\frac{\theta^2j}{2(1+\theta)(j+1)^2(j+2)}\right].
\end{aligned}
$$
At price $1/2$ the verifier proves a strict improvement on $[0.58,1.52]$ by subdividing into 1,860 intervals. This is a lower bound on the unrestricted switch, without a claim of optimality for this ordering.

On the other side the [sparse upper bound](PARITY_CRITICAL.md#4-sparse-disagreements-and-persistent-decisions)
$$
U(\theta)=2\theta/(1-e^{-\theta})-1-\log(2+\theta)
$$
is increasing. The derivative of its first term is at least one, equivalently $\sinh\theta\ge\theta$. We have $U(0.32)<1/2$. This brackets the first transition. The best improvement is continuous by Section 5. Taking a sequence approaching the first strict improvement from within the split regime produces a compact non-W optimizer tying W at the boundary, with $\sigma\ge0.05e^{-0.58}>0.027$. For ordinary policies the conclusion at this boundary is about limiting competitors. An isolated earlier tie is not ruled out by the bracket.

### Fixed spatial colorings cannot explain this transition

For a deterministic division of space into two regions let $a,b$ be their empty probabilities. Then $ab=A$. The advantage $G$ from the [cut formula](PARITY_CRITICAL.md#1-why-the-second-level-matters) is
$$
F(a,b)=g(a+b)-g(a)-g(b)-g(1+ab)+g(ab),\qquad
\sigma=(1-a)(1-b).
$$
In $a$ the second derivative is $b[(1+ab)^{-1}-(a+b)^{-1}]/a\le0$. The tangent at $a=1$ bounds $F$ by
$$
(1-a)\big[-(1-b)\log(1+b)-b\log b\big].
$$
The bracket has second derivative $(b-1)/(b(1+b)^2)\le0$. Its tangent at one is $(1-b)(1-\log2)$. Thus all fixed colorings have price at most $1-\log2$, including lotteries over them by convexity of the reward. The intermediate phase at half a nat requires decisions that depend on the realized cloud.

## 4. Large intensity forces a second change

For positive fixed price and $\theta\to\infty$, consider deterministic rules tying or beating W with $\sigma>0$. Every limiting split probability $q$ satisfies
$$
\boxed{q>0,\qquad \lambda\le\log 2-\frac{H_{\rm bin}(q)}q,}
$$
where $H_{\rm bin}(q)=-g(q)-g(1-q)$. The right side strictly increases to $\log 2$ because its derivative on $(0,1)$ is $-\log(1-q)/q^2$. Consequently the only high-intensity possibilities at a positive price are W and a phase with frequent splits. The proof gives explicit, deliberately loose cutoffs in the table above.

### A bound on products of endpoint densities

In this section use probability units. Write $m(U)=\int_U X\,d\Pi$ for nonempty labels in $U$, so the total nonempty mass is $1-A+\sigma\le2$. On split trials call the endpoints $e,f$ and let $Y=X(e)X(f)/V$. Write $\mathbb E_S$ for the **unnormalized** expectation on split trials. Expanding the density formula gives
$$
G=E+K+P,\quad
E=g(1+A-\sigma)-g(1+A),\quad
K=\int_{e\ne\varnothing} C\log X\,d\Pi,\quad
P=\mathbb E_S\log Y.
$$
Omit zero-mass terms. The ordered edge identity gives
$$
\mathbb E_S[Y\,1_{\{e,f\in U\}}]\le m(U)^2/2,\qquad
\mathbb E_S[Y\,1_{\{\text{one in each of }U,W'\}}]\le m(U)m(W')
$$
for disjoint $U,W'$. Indeed the integral becomes half the product integral of $X(e)X(f)$ against $\Pi\otimes\Pi$ with the edge indicator. An event of mass $u$ with product bound $v$ therefore contributes at most $u\log(v/u)$ to $P$.

### Excluding vanishing split rates

Put $r=\theta/4$, $z=e^{-r}$ and assume $\theta\ge8$. Call $X>e^r$ high, the rest low. Let $l,a,h$ be probabilities of splits with respectively zero, one and two high endpoints, summing to $\sigma$. The high mass is at most $(a+2h)/(1-z)$ since the retained density there is at most $zX$. Low mass is at most $1+\sigma$.

* Two low labels have $\log Y\le-\theta/2$.
* For one high label, the contribution is at most $a\log((1+\sigma)(a+2h)/(a(1-z)))\le\sigma(\sigma+2z)+2h$.
* For two high labels use $h\log(8\sigma^2/h)$. Combined with $2h$ this is at most $8e\,\sigma^2$, by maximizing over $h$.

On low labels $K\le\int i\,d\Pi$ there, at most $2l+a$. On high labels $\log X/X\le rz$ gives at most $4rz\sigma$. Finally $E\le g(1-\sigma)\le-\sigma+\sigma^2$ by convexity and $\log(1-\sigma)\le-\sigma$. Hence
$$
G/\sigma\le24\sigma+(2+4r)z.
$$
This already rules out approaching zero at any positive price.


### Separating two kinds of frequent split

For a rule with $G\ge0$, $K\le 2/e$ and $\mathbb E_S(\log Y)_+\le2/e$ since $\log x\le x/e$ and $\mathbb E_S Y\le2$. As $E\le0$, this gives $\mathbb E_S|\log Y|\le6/e<3$.

Choose a threshold $r$ uniformly from $[\theta/8,3\theta/8]$. Classify nonempty endpoints by $\log X$ as low below $r$, high above $\theta-r$ and middle in between. A complementary pair of log densities with sum exactly $\theta$ is low-high or middle-middle, up to boundary ties. For a general pair, the length of thresholds that violate this condition is at most $|\log Y|$. Indeed, sort the logs $u\le v$. A violation requires the threshold to lie between $u$ and $\theta-v$ (the middle band always contains $\theta/2$). Thus we can fix a threshold with exceptional split probability $d\le12/\theta$.

Let $a$ be the probability of a low-high split and $b$ that of a middle-middle split, so $a+b+d=\sigma$. Put $z=e^{-\theta/8}$. The retained probability outside the low class is at most $2z$, since $X\ge1/z$ there and the total endpoint mass is two. Counting endpoints gives
$$
m_H\le a+2d+2z,\quad m_M\le2b+2d+2z,\quad m_L\le1-b+d.
$$
The retained contribution to $K$ outside the low class is at most $2\theta z$ since $X\le V$ on nonempty labels. On the low class add fictitious retained mass of density one until the retained probability is $1-\sigma$. This does not change $K$. The total low incoming probability is at most $a+2d$. Jensen and $E\le g(1-\sigma)$ now give
$$
E+K\le(1-\sigma)\log(1-b+d)+2\theta z.
$$
The product bounds give the following upper bounds on the three contributions to $P$, using $\log(1+x)\le x$,
$$
a\log(1-b+d)+2d+2z,\qquad
b\log(2b)+2d+2z,\qquad d\log(2/d).
$$
Define $F(q)=q\log(2q)+g(1-q)$. Since $d\le1-b$, the combined logarithm $(1-b-d)\log(1-b+d)$ is at most $g(1-b)+d+d\log(1/d)$. Therefore
$$
G\le F(b)+5d+d\log(2/d^2)+(4+2\theta)z
\le\max(0,F(\sigma))+5d+d\log(2/d^2)+(4+2\theta)z.
$$
Use continuous endpoint conventions. The last step uses convexity between zero and $\sigma$, checked in `Continuum.dense_bound`. Sending $\theta$ to infinity proves the boxed claim since a positive price has already excluded $\sigma\to0$.

For the finite cutoffs the script first excludes $0<\sigma\le0.02$ at price $1/2$ and $0<\sigma\le0.005$ at price $1/8$. For the rest insert $12/\theta$ into the increasing error bound. The function $\max(0,F(\sigma))-\lambda\sigma$ is convex, so checking both ends of the excluded interval suffices. For $\theta\ge50000$ both $z$ and $\theta z$ are below $10^{-12}$, and $(4+2\theta)z\le3\cdot10^{-12}$. These estimates use only the scalar endpoints in the verifier.

The proof gives a diagnostic for the remaining high-intensity question. Any branch that beats a fixed positive price must generate many splits where **both** endpoint densities are exponentially large. One very distinctive part and one ordinary remainder cannot carry the improvement by themselves.

## 5. What it means for an optimizer to be a fixed point

### Keeping only the actual assignments

Under independent pooling of $b$ marked clouds and thinning by $1/b$, the [unique finite-mean fixed law](PARITY_CRITICAL.md#5-what-is-a-fixed-point-here) with the prescribed spatial means assigns each point independently to a reader. The balanced cut strictly beats it at every $\theta>0$ and every finite price.

Pooling conditional on a shared random coloring admits W, which is optimal in the whole phase. At half a nat every nontrivial coloring loses to W by Section 3. More generally any projectively consistent assignment that leaves the relative assignment of each surviving pair unchanged under deletion cannot realize the sparse phase. All three pairs of an iid triple would have to separate, impossible with two readers. Even forgetting the assignment when a cloud becomes empty does not fix the obstruction.

### Keeping the decisions available after deletion

There is a different operation that permits optimal fixed points. Its state is larger. Given $n$ iid locations, record the rule's unordered split on **each subset** of the $n$ named points, including subsets never realized as the actual input. Forget the locations and keep the joint distribution of this finite table. The rows can share structure because the same points recur. A single table includes, for example, the answer for a triple and the three answers one would give if one point disappeared.

The resulting laws $P_n$ are invariant under permutations of the names. The subtable on any $k$ names has law $P_k$. On this family of laws the operation of sampling $bn$ points and restricting to a uniformly chosen $n$ names fixes the state exactly. Equivalently start with a single Poisson sample of intensity $b\theta$ carrying its entire table, thin to intensity $\theta$, and restrict the table to the survivors. Conditional on their count the resulting law is exactly $P_n$. This operation needs a common table including decisions on subsets that cross blocks. Independent tables for each block do not supply those decisions. No optimization is performed during restriction.

Here is an existence result for this operation. Let $\mathcal K$ be the closure of the table families of measurable deterministic location rules, using convergence of each finite table distribution. This is a compact space by the diagonal subsequence argument in finite probability simplices. Consistency and permutation invariance are closed conditions. Every point in this space is fixed under the restriction operation. To use this observation we must show that these laws remember the actual optimization cost, including its nonlinear entropy term.

**Recovering the entropy.** Sample a Poisson root configuration $e$ and $k$ independent Poisson completion clouds $F_i$, all with mean $\theta$. For each completion ask whether $e$ occurs as an endpoint of the chosen split on $e\cup F_i$. For nonempty $e$ this is a zero-one test, including the possibility $F_i=\varnothing$. Conditional on the root its success probability is $X(e)/V$ by Section 1. Hence
$$
\int_{e\ne\varnothing}(X(e)/V)^k\,d\Pi(e)
=\Pr(e\ne\varnothing,\ \text{all }k\text{ tests succeed}).
$$
For $k=0$ use the nonempty probability. The right side is a function of the table alone after averaging over the $k+1$ counts. Its truncations are continuous in the finite table laws and intensity, with tails uniformly small on bounded intensity intervals. The empty atom and split rate are already single-row statistics. Approximate $u\log u$ uniformly by polynomials on $[0,1]$ and use $g(Vu)=Vg(u)+V\theta u$. This proves that the objective extends continuously to $\mathcal K$, jointly in the table, intensity and price on each bounded parameter rectangle. Independence conditional on the root was used only for ordinary rules, before taking the closure.

**Consequences.** For every fixed intensity and price the infimum over ordinary rules equals a minimum on $\mathcal K$. Both the value and the best improvement over W are continuous in the parameters. Near-minimizers have convergent subsequences in the table sense. Conversely every compact optimum is approached by ordinary policies. The inequalities of Sections 2–4 pass to these limits. In the sparse phase the limiting tables have even split decisions on all subsets almost surely. In the half-nat middle interval they cannot be generated by a fixed coloring.

This is attainment for a **limit of decision tables**. We have not proved attainment by a single measurable split function of iid real locations. Restriction fixes every consistent table family and therefore does not by itself select good rules or imply attraction. It is an informational statement about what has to be retained. It also does not say that an optimizer at intensity $\theta$ optimizes the cost at $b\theta$.

### Can the same rule remain optimal across intensities?

For a fixed positive price below $1-\log2$, the sparse recurrence holds for a whole interval starting at zero. A single table optimal there must have the parity decision on each finite set, because every cardinality has positive probability. At any intensity its split rate is consequently $(1-e^{-\theta})^2/2$, tending to $1/2$. This violates the large-intensity bound for every positive price. Thus **no such rule is optimal at all intensities**, even in the compact space. The transition is forced by the decision objective despite exact scale consistency of the underlying table.

## Reproduction and open questions

```sh
lake build Rati examples
python3 -B examples/parity_continuum.py
```

The [verifier](../examples/parity_continuum.py) uses standard-library decimal intervals with outward rounding, including exponentials and logarithms. No fitted curve enters the bounds. The [Lean file](../Rati/Condensation/Continuum.lean) covers the parity recurrence, merge law, Poisson state identities, midpoint estimate, pair charge and final convex bound. It does not yet verify the Poisson integral identities, the edits, the threshold argument or compactness.

The most consequential open question at half a nat is whether a family of configurations can sustain the required high densities at **both** endpoints on more than 95% of trials while choosing just one decomposition per input. Ruling that out would prove return to W. A construction would instead exhibit a genuinely different high-intensity phase. The other open problem is whether the compact optimum can always be realized by a single ordinary rule.

[The dense phase](PARITY_DENSE.md) establishes re-entry under a spatial coherence constraint, even with growing resolution. For unrestricted inputs it gives a product-score formulation, a test based on resampling nearby points and a coverage constraint on the highest-scoring splits.
