# Can the same parts cover many different inputs?

**Yes for the short list.** A single rule, scored by its own endpoint frequencies, gets its chosen split onto the list on a fraction tending to one of all inputs. A budget of **one** candidate per cloud on average suffices in the limit. In fact the optimal limiting hit rate at every fixed budget $B\ge0$ is $\min(B,1)$.

**A dense winner needs a second property.** Draw two parts independently from the rule's output frequencies and offer their union as a new input. At half a nat and intensity $\theta\ge50000$, a deterministic non-whole rule tying or beating whole-word selection must recover those two parts as its chosen split **and** list them at budget $1.5$ with probability **above 81.5%**. The construction tends to 50%. Six independent parts from a winner must sometimes work in all 15 combinations, even if rare exceptional decisions are discarded.

This proves return to whole-word selection for rules lacking these six-way groups. **Unrestricted re-entry remains open.** The distinction is between the chance of finding parts for a given cloud and the chance of reusing independently sampled parts together.

## 1. What counts as coverage?

Use the [dense model and product score](PARITY_DENSE.md#1-an-information-budget-and-a-product-score). The cloud $D$ has Poisson law $\Pi$ of intensity $\theta$ on the unit interval. Write $V=e^\theta$. A deterministic rule chooses one unordered decomposition $D=e\sqcup f$ and orients it fairly. Denote the ordered law by $P$, either marginal by $q$, and the independent product by $Q=q\otimes q$. Empty parts are allowed. W puts all points on one side. A split has both parts nonempty.

Give every unordered candidate unit weight on its cloud, divided between orientations, and average over clouds to obtain $\nu$. Thus $dP/d\nu$ is the chosen-pair indicator. With $X=2\,dq/d\Pi$ the score is

$$
Z=\frac{dQ}{d\nu}=\frac{X(e)X(f)}{2V}
$$

except at the joint empty atom, where the denominator is $4V$. The total score integral is one. Rank candidates **globally**, taking the best $\nu$-mass $B$, with uniform random tie breaking at the boundary. One mark suffices per unordered pair. For several independent trials of the test use fresh marks. The list can contain many choices on one input and none on another.

There are two sampling experiments on the very same list.

* **Cloud first.** Draw $D\sim\Pi$. Is its chosen split listed? This is the $P$-mass of listed splits. Even the probability of having *any* listed split is at most $\min(B,1)$ by counting.
* **Parts first.** Draw $e,f$ independently from $q$. Is this pair listed, nonempty on both sides, and chosen for $e\cup f$? This is the $Q$-mass of the same event. Independent draws are disjoint almost surely since $q\ll\Pi$.

The [earlier coverage test](PARITY_DENSE.md#5-how-much-coordination-between-candidate-splits-is-necessary) requires more than 83% cloud-first hits at budget $1.5$. The second experiment tests whether the rule can afford the score distribution generating those hits.

## 2. A sharp construction for cloud-first hits

Divide space into regions A and B of means $l<r$ with $l+r=\theta$. Send the restrictions to the two readers in random order. Write $a=e^{-l}$ and $b=e^{-r}$, so $0<b<a<1$ for a nondegenerate cut. The restrictions are independent Poisson clouds before orientation. The endpoint density $X$ is $1/b$ on nonempty pure A labels, $1/a$ on nonempty pure B labels, their sum on the empty label, and zero on mixed labels.

| Unordered pair | Score | Chosen? |
|---|---:|---|
| Joint empty | $(a+b)^2/(4ab)$ | Yes |
| Empty and pure A or B | $(1+a/b)/2$ or $(1+b/a)/2$ | Yes |
| Two nonempty pure A | $a/(2b)$ | No |
| One nonempty from each region | $1/2$ | Yes |
| Two nonempty pure B | $b/(2a)$ | No |
| At least one mixed label | $0$ | No |

The first three rows rank strictly above the cross pairs. The cross row has volume $s=(1-a)(1-b)$ and contains exactly one choice on each cloud meeting both regions. The whole decisions above it have volume $1-s$. The only wasted volume above it comes from pure A pairs,

$$
\Delta=\frac{b}{2a}(1-a)^2.
$$

Indeed on a pure A cloud of size $n>0$ there are $2^{n-1}-1$ unordered nontrivial choices. Average over a Poisson count of mean $l$ and require B to be empty. This explains how very rare clouds can consume appreciable list space.

Consequently **every chosen decomposition** is included by budget $1+\Delta<1.5$ whenever that budget is available. At any available budget $B$ the chosen nontrivial hit probability is exactly

$$
C_\theta(B)=\min\{s,\max(0,B-w)\},\qquad w=1-s+\Delta.
$$

For example, let $l=\theta/2-\sqrt\theta$ and $r=\theta/2+\sqrt\theta$ for $\theta>4$. Both regions become dense, their proportions tend to one half and $b/a\to0$. Then $w\to0$ and $\min(B,1)-w\le C_\theta(B)\le\min(B,1)$. This single sequence attains the frontier for every fixed budget, also for coverage by any candidate. At finite intensity our formula describes this construction, with no claim of finite optimality. An exactly balanced cut would tie the two same-region rows with the cross row.

| $(l,r)$ in units of $\log 2$ | Chosen split listed at budget 1 | Independent pair chosen, including whole decisions |
|---|---:|---:|
| $(3,9)$ | 0.867310 | 0.559569 |
| $(14,26)$ | 0.999817 | 0.500031 |
| $(90,110)$ | 0.9999995 | 0.5000000 |

### Which mixing tests can it pass?

Fix any finite collection of finite measurable test partitions at each intensity. Inside **each atom of their common refinement**, put a fraction $l/\theta$ of its length into A. This is possible by nonatomicity. Conditional on the cell memberships, the named points have independent region bits with that bias. For each prescribed equal-cell partition with $\theta\ll m\ll\theta^2$, the double cells consequently split with probability $2lr/\theta^2\to1/2$ independently given their counts. The number of double cells diverges in probability. The proportions thus converge simultaneously for any fixed number of these partitions. The part sizes and log densities are also $\theta/2+o(\theta)$ with high probability.

The construction can pass those prescribed tests while retaining a hidden fixed cut. A partition adapted to the cut exposes it. For example take $m$ equal cells entirely within one region except for at most one straddling cell. At most one double cell can then split. The previous [coherence obstruction](PARITY_DENSE.md#3-re-entry-at-fixed-and-growing-spatial-resolution) applies directly to the original two regions.

### What it costs

In the parts-first experiment the only failures of compatibility before applying a list are two nonempty labels from the same region. Their total probability is $[(1-a)^2+(1-b)^2]/4$. Thus the probability of compatibility tends to $1/2$. At budget $1.5$ the probability of a listed **split** under $Q$ is exactly $s/2$.

For any rule let $T(D)$ be the score of its choice and $\eta=\int T\,d\Pi=Q(\text{chosen})$. The independent pair conditioned on compatibility has union law $T\Pi/\eta$. The mutual information has the exact decomposition

$$
I=D_{\rm KL}(P\|Q)=-\log\eta+D_{\rm KL}(\Pi\|T\Pi/\eta).
$$

This follows by integrating $-\log T$ against $\Pi$. Even before checking the distribution of the resulting unions, the cut pays at least $\log 2-o(1)$ nats. For a competitive dense split at half a nat the allowance is below $0.219$. This is why near-perfect coverage alone cannot settle the phase diagram.

## 3. A short-list theorem for independent parts

Fix $\lambda=1/2$ and $\theta\ge50000$. Suppose a deterministic rule splits with probability $\sigma>0$ and ties or beats W. Use its own score throughout.

**Theorem.** Designate any symmetric exceptional set of decisions with $P$-probability at most $1/20000$. With probability greater than $0.815$ under $Q$, the pair is a chosen nonexceptional split on the global list of budget $3/2$. The exceptional set can depend on the rule but is fixed before the independent draws and tie marks.

We give the proof in three steps. All logs are natural. An expectation with a subscript event below includes its indicator, without normalization.

### Step 1. Isolate a frequent class of splits

Let $G=I_W-I$ denote the gain before charging for failed words. We have $G\ge\sigma/2$ and [the dense split bound](PARITY_CONTINUUM.md#separating-two-kinds-of-frequent-split) gives $\sigma>0.95$. We will use its proof, keeping one score term explicit. In this section $b$ denotes a probability of a class of splits.

On splits put $Y=X(e)X(f)/V=2Z$. The [product estimate](PARITY_CONTINUUM.md#a-bound-on-products-of-endpoint-densities) gives $\mathbb E_{\rm split}|\log Y|<3$ for $G\ge0$. Choose $t$ in $[\theta/8,3\theta/8]$ and classify nonempty labels by $\log X$ as low below $t$, high above $\theta-t$, and middle in between. A split is regular if it is low-high or middle-middle and passes the exceptional-set test. The length of thresholds failing the class condition is at most $|\log Y|$ per split, by comparing the smaller log density with $\theta$ minus the larger. Averaging yields a threshold with irregular split probability

$$
d\le12/\theta+1/20000\le0.00029.
$$

Write $a,b$ for regular low-high and regular middle-middle probabilities, so $a+b+d=\sigma$. Let $S$ be the latter event. We use two bounds with $g(x)=x\log x$, $g(0)=0$,

$$
\begin{aligned}
G &\le g(1-b)+\mathbb E_S\log Y+\epsilon,\\
G &\le g(1-b)+b\log(2b)+\epsilon,\\
\epsilon&=5d+d\log(2/d^2)+(4+2\theta)e^{-\theta/8}<0.0064 .
\end{aligned}
$$

Here and below products with zero mass use continuous limits. For clarity, the bookkeeping is as follows. Write $z=e^{-\theta/8}$ and $m(U)=2q(U)$. Whole decisions retain their nonempty input label. At most $2z$ of retained probability lies outside the low class, since $X\ge1/z$ there. Counting retained and incoming incidences gives

$$
m_L\le1-b+d,\quad m_H\le a+2d+2z,\quad m_M\le2b+2d+2z.
$$

In the [gain expansion](PARITY_CONTINUUM.md#a-bound-on-products-of-endpoint-densities), the empty and retained contributions together are at most $(1-\sigma)\log(1-b+d)+2\theta z$. Indeed the empty term is bounded by $g(1-\sigma)$. Outside the low class use $\log X\le\theta$ on retained nonempty labels. Pad the retained low labels to probability $1-\sigma$ with density-one terms. Their integrated density is at most $1-\sigma+a+2d$ because incoming low incidences have mass at most $a+2d$. Apply Jensen.

For regular low-high splits the $Y$ integral is at most $m_Lm_H$ by the product identity. Their log contribution is at most $a\log(1-b+d)+2d+2z$ by Jensen and $\log(1+x)\le x$. Irregular splits contribute at most $d\log(2/d)$. Combine the logarithms using

$$
(1-b-d)\log(1-b+d)\le g(1-b)+d+d\log(1/d),
$$

which follows by expanding around $1-b\ge d$. This gives the first bound with room to spare. For the second use $\mathbb E_S Y\le m_M^2/2$, giving $\mathbb E_S\log Y\le b\log(2b)+2d+2z$. The error bound increases with $d$ on the stated interval.

It follows that **$b>0.95$**. Otherwise by convexity the second bound is at most the larger endpoint value for $b\in[0,0.95]$, plus $0.0064$. Both are below $0.475$ after adding the error.

### Step 2. A score budget for any frequent event

Restrict attention to $S$ but keep the original global list. Let $u$ be the conditional probability of missing the list on $S$. Let $z,y$ now be the mean values of $bZ$ on hits and misses within $S$, respectively. Write $x=(1-u)z$, the **unconditional** $Q$-mass of listed pairs in $S$. To interpret $S$ under $Q$, require the pair to be chosen on its union as well as meeting the class conditions.

Outside the listed hits in $S$, the rest of the list has $\nu$-volume $1.5-b(1-u)$. Its scores are at least the mean missed score $y/b$. Counting this volume and the $bu$ missed decisions gives

$$
x+(1.5/b-1+2u)y\le1,\qquad x+(1/2+2u)y\le1.
$$

This counts listed choices outside $S$ just once. Suppose $x\le A=0.815$. Then

$$
(1-u)\log z+u\log y\le-0.200.
$$

Here is a scalar proof. For $u\ge0.22$ use $\log z\le z-1$ and the same tangent for $2.5y$. Since $2.5u\le1/2+2u$, the expression is at most $-u\log(2.5)\le-0.200$. Otherwise set $t=1+4u$ and take tangents at $A$ for $z$ and $0.370/t$ for $y$. The result is bounded by

$$
\log A + u(1+\log(0.370/A)-\log t)
 + (x-A)\left(\frac1A-\frac{u}{1-A}\right).
$$

The last term is nonpositive. Use $\log A<-0.204$ and $1+\log(0.370/A)<0.211$. For $u\le1/12$, $\log t\ge4u/t\ge3u$ and $u(0.211-3u)<0.004$ by completing the square. Above $1/12$ we have $4u/t\ge1/4$. This proves the bound. Zero-mass terms are omitted, with $u=0$ following directly from $z\le A$.

### Step 3. Pay the information bill

Jensen on the two classes of $S$ now gives

$$
\mathbb E_S\log Y\le b\log(2/b)-0.200b.
$$

Since $b>0.95$, $-b\log b\le1-b$ and $g(1-b)\le-(1-b)$. Step 1 implies

$$
\sigma/2\le G\le b(\log 2-0.200)+0.0064 < b/2\le\sigma/2.
$$

The strict inequality uses $\log 2<0.6932$. This contradiction proves $x>0.815$, hence the theorem. The proof controls product probability on the original list without conditioning the two independent draws on their endpoint classes.

## 4. Six parts that can be used in every pairing

Put an edge between two nonempty parts if their pair passes the theorem's test. Average tie marks so the symmetric edge weight $H$ lies in $[0,1]$. Draw $r$ independent parts from $q$. Let $C_r$ be the expectation of the product of the edge weights over all pairs. This is the probability that all tests pass with independent tie marks. We have $C_1=1$, $C_2>0.815$.

**Clique estimate.** If $C_2\ge1-\delta$ then $C_{r+1}\ge(1-r\delta)C_r$ as long as the factors through this step are nonnegative. Here is a proof that applies directly to arbitrary probability weights.

Take $n+1$ vertices and one extra vertex. Among the $n+1$ possible ways of omitting one edge to the extra vertex, the number giving all remaining edges present is at most one unless all are present, in which case it is $n+1$. This remains true in expectation for independent edge marks. Multiply by the clique indicator on the first $n+1$ vertices and average. Write $M_n$ for the common neighborhood probability of $n$ vertices, and $W_n$ for the product of their internal edge weights. Each omitted-edge term integrates to $\mathbb E W_n M_n^2$ by conditioning on the other $n$ vertices. Thus

$$
C_{n+1}+n C_{n+2}\ge(n+1)\mathbb E W_n M_n^2
\ge(n+1)(2a C_{n+1}-a^2 C_n)
$$

for every $a$, using $(M_n-a)^2\ge0$. Take $a=1-n\delta$ and apply the induction hypothesis. This proves the estimate without division by a clique probability.

At $\delta=0.185$ we obtain

$$
C_6\ge0.815\cdot0.630\cdot0.445\cdot0.260\cdot0.075
>0.0044.
$$

So **six independent draws work in all 15 combinations on more than 0.44% of trials**. Each of the 15 unions is a different input. Every pair is actually selected and survives the same global score cutoff. No requirement is imposed on the split of the union of all six.

### Typical sizes and densities can be required together

Take $p=dP/dQ=1/Z$ on selected pairs. Discard decisions with $p<1/25000$ or with input size outside $[0.95\theta,1.05\theta]$. Their $P$-mass is at most $1/25000+2\exp(-0.05^2\theta/2.1)<1/20000$, using the Poisson tails from [the nearby-pair test](PARITY_DENSE.md#a-finite-test-for-nearby-pairs). Under $Q$, a pair with $p>100000$ has probability at most $1/100000$. Removing these from all 15 pairs still leaves probability above $0.0042$.

In every surviving group the size sums are within $0.05\theta$ of $\theta$ and the log-density sums are within $\log 50000$ of $\theta$, since $X(e)X(f)=2V/p$. Solve any three pair equations to see that **every** vertex satisfies

$$
0.425\theta\le |e|\le0.575\theta,\qquad
|\log X(e)-\theta/2|\le17.
$$

In particular a rule with no six mutually compatible such parts strictly loses to W if it ever splits. This includes rules whose typical parts can be assigned five colors so that every eligible chosen pair has different colors. The restriction can be imposed solely on these typical short-list pairs. This conclusion does not require spatial cells or a locality assumption.

In the limit one can also require the [interleaving tests](PARITY_DENSE.md#joint-structure-in-the-limit) on **all 15 unions** for any fixed number of prescribed partitions at the indicated scales. On retained pairs $dQ\le25000\,dP$ because $p\ge1/25000$. Each of the finitely many exceptional triangle integrals therefore tends to zero by the same opposite-edge argument. Dropping the other clique factors only increases each exceptional integral. The count tolerance can tend slowly to zero as well.

## 5. How the downstream price changes the required group size

There is also a simpler asymptotic statement at **any fixed positive price** $\lambda$, using all choices without the list cutoff. Along a sequence of competitive nontrivial rules at diverging intensity, repeat Step 1 with any exceptional set of $P$-probability $o(1)$. Let $q_M$ be the endpoint law conditioned on the middle class. Let $\alpha$ be the probability that two independent $q_M$ draws give a chosen nonexceptional split of their union.

The [rare-split estimate](PARITY_CONTINUUM.md#excluding-vanishing-split-rates) keeps $\sigma$ bounded away from zero. The second bound of Step 1 then keeps $b$ bounded away from zero as well. The exact product identity gives

$$
\mathbb E_S Y=\alpha m_M^2/2\le2\alpha(b+d+z)^2.
$$

Using Jensen as before but retaining $\alpha$ yields

$$
\lambda\sigma\le b\log(2b)+g(1-b)+b\log\alpha+o(1)
\le b\log(2\alpha)+o(1).
$$

In particular $\liminf\alpha\ge e^\lambda/2$. At half a nat this is about $0.82436$ for the conditional experiment with no list cutoff. The finite theorem has the advantage of testing the original $q$ and the short list directly.

For each integer $k\ge2$, if $\lambda>\log(2-2/k)$ then the clique estimate forces groups of $k+1$ mutually reusable parts with probability bounded away from zero under the conditional experiment. For example $\log(1.6)<1/2<\log(5/3)$ forces six at half a nat. These are necessary conditions for survival of a split phase. They do not locate transitions between optimal encoders.

## 6. The remaining construction problem

[Six-way reuse](PARITY_REUSE.md) answers the clique question. A fixed rule exceeds the six-way requirement while failing the independent pair requirement. This rules out the proposed universal clique upper bound below. The follow-up gives a stronger test using the entire coverage curve.

The hidden cut shows why beating the independent-hits benchmark can be easy. Its two classes match perfectly across the cut, but each part rules out roughly half the independently drawn partners. An unrestricted construction must combine high cloud coverage with high reuse across partners. Even those two numbers leave the union-law divergence in Section 2 unpaid.

A sufficient route to unrestricted return would be to show that every rule's short-list graph on the typical vertices above has six-clique probability at most $0.0042$ at all sufficiently large intensities. Conversely, the [one-score variational formula](PARITY_DENSE.md#exact-reduction-to-one-score-function) remains a direct test for a genuine counterexample. Finding cliques alone would leave the expected log score to check.

## Reproduction and scope

```sh
lake build Rati examples
python3 -B examples/parity_coverage.py
```

[Coverage.lean](../Rati/Condensation/Coverage.lean) proves the cut score ordering, budget and hit inequalities, the scalar middle and short-list bounds, the final contradiction and the finite weighted clique recursion through six vertices. [The verifier](../examples/parity_coverage.py) enumerates unordered candidates for every pair of region counts through 12 points, checks the examples using rational arithmetic and verifies the numerical margins by outward decimal intervals. The Poisson integrals, reduction to the scalar hypotheses, general probability-space clique argument and asymptotics are mathematical proofs outside Lean.
