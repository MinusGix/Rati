# Six-way reuse is possible in the dense phase

**One fixed deterministic rule passes the six-way test.** Draw six independent parts from its own marginal. In the high-intensity limit, with probability at least **1.189%**, all 15 pairs are chosen on their respective unions and appear on the same short list. All six parts have about half the input size. Every pair interleaves at the previously tested spatial scales. The [necessary six-way bound](PARITY_COVERAGE.md#4-six-parts-that-can-be-used-in-every-pairing) was 0.44%.

**The construction still loses.** Only about 36.47% of independent pairs are chosen as splits, even before the list cutoff. A competitor at half a nat needs more than 81.5% on the list. In fact *every* rule restricted to splitting into members of this family eventually loses to whole-word selection at any fixed positive price. It can change its scores and decisions with intensity and use the exact positions.

**Unrestricted re-entry remains open.** What fails is the proposed universal upper bound on the density of interleaved six-way groups. We obtain a different necessary condition for an unrestricted competitor at half a nat. Somewhere along the score ranking, its chosen middle splits must beat the Poisson coverage curve by **more than 25 percentage points**. Section 6 also gives a genuine return transition in one fixed family by admitting small parts.

## 1. The two sampling experiments

Use the [Poisson model](PARITY_DENSE.md#1-an-information-budget-and-a-product-score). A cloud $D$ on the unit interval has law $\Pi$ and mean size $\theta$. A rule selects one unordered decomposition into two parts, then orients it fairly. A split uses two nonempty parts. W sends the whole cloud to one side. Write $V=e^\theta$, $P$ for the ordered output law, $q$ for either marginal, $Q=q\otimes q$, and $X=2\,dq/d\Pi$.

Count each unordered candidate once per cloud and average over $\Pi$ to get the measure $\nu$, with orientation as above. On a nonempty input the product score is $Z=dQ/d\nu=X(e)X(f)/(2V)$. The short list follows the global ranking by $Z$ up to $\nu$-volume $1.5$, with uniform tie marks. In particular every candidate with $Z>2$ fits, since $\int Z\,d\nu=1$.

* In the **parts-first** experiment the six draws are iid from $q$. Each of the 15 tests asks whether the rule recovers a pair from its union. The experiment can succeed because all six draws landed in the same especially reusable family.
* In the **cloud-first** experiment each input is drawn directly from $\Pi$. We ask how often the rule finds a high-scoring decomposition. Large numbers of good alternatives on a few inputs can waste much of a list.

The construction separates the two experiments. Sections 2–3 give the rule and its limiting graph. Section 4 gives an unrestricted test. Sections 5–6 show why this particular family cannot pass it, even after arbitrary changes to the selector.

## 2. A fixed family with two types of parts

### Making the marks deterministic

A uniform location supplies countably many independent uniform coordinates by splitting its binary digits into disjoint infinite subsequences. Fix a convention on the null set of ambiguous expansions. Give each point a uniform address and independent pairs of uniform coordinates indexed by $(k,S)$, where $S$ ranges over the $k$-element subsets of $\{1,\ldots,M_k\}$. Take $M_k$ very large and fixed once for each $k$. Section 5 gives one sufficient choice. There is no shared random seed.

For a part of size $k\ge4$, divide the addresses into $M_k$ equal bins. If its identifiers repeat, leave it unmarked. Otherwise take the two coordinates indexed by its identifier set from its lowest-identifier point. These are its **mark** and **clock**. Use the same coordinates on every occurrence of this part. The crucial fact is that, conditional on addresses, all subsets of a finite cloud with valid, distinct keys use independent coordinates, even when they share points.

Give a valid part type A with probability $c2^{-k}$ and type B with probability $d2^{-k}$ using adjacent intervals of the mark, where

$$
c=1/2,\qquad d=12,\qquad D_0=c+d=12.5.
$$

These probabilities fit from size four onward. All other parts are unmarked. The family consists of all marked parts. The term probability here refers to the uniform location law. The rule on actual locations is deterministic.

### Choosing a decomposition

For $n$ points consider decompositions with both sizes at least four and in $[n/4,3n/4]$. Inspect the tiers in order **AA, AB, BB**. Use the first nonempty tier, breaking ties uniformly with the full cloud's clock in a fixed measurable ordering. Use W if there is no such pair. One may also use W when the full cloud's identifiers collide. That convention has vanishing effect. The extra coordinates and the exhaustive search make this an existence construction, with no claim of computational efficiency.

Conditional on addresses without collisions at the relevant sizes, each candidate uses two marks no other candidate on this cloud uses. If the parts have sizes $k,n-k$, the factor $2^{-k}2^{-(n-k)}=2^{-n}$ cancels all size dependence. Thus each candidate has the following probabilities, with $N=2^{n-1}$.

| Tier | Probability per candidate | Limiting mean number |
|---|---:|---:|
| AA | $m/N$ | $m=c^2/2=1/8$ |
| AB | $u/N$ | $u=cd=6$ |
| BB | $v/N$ | $v=d^2/2=72$ |

The number $K$ of eligible size partitions satisfies $K/N\to1$ by the binomial variance bound. The chance of any identifier collision among the $n$ points at any size $k\ge n/4$ through $n$ is at most $\sum_k\binom n2/M_k=o(1)$. A tier of volume $a$ following earlier volume $b$ wins with probability

$$
(1-b/N)^K-(1-(b+a)/N)^K\longrightarrow e^{-b}(1-e^{-a}).
$$

Consequently the three decision probabilities converge to

$$
p=1-e^{-m},\qquad t=e^{-m}(1-e^{-u}),\qquad
w=e^{-m-u}(1-e^{-v}).
$$

The limiting W probability is $e^{-78.125}<2\cdot10^{-34}$. The endpoint masses from splits are $r=p+t/2$ on A and $s=w+t/2$ on B. Full clouds retained by W have vanishing probability of being marked, since $\Pi(\text{marked})\le D_0 e^{-\theta/2}$.

## 3. Planting several parts and recovering the rule's own scores

Conditioning on a candidate being present is different from conditioning on its winning. We need both probabilities. In particular the uniform tie clocks on different unions do not by themselves establish independence of the competing lists.

For $i\in\{A,B\}$ let $c_A=c,c_B=d$ and define a subprobability measure

$$
d\rho_i=\frac{\sqrt V}{c_i}\,1_{\{\text{type }i\}}\,d\Pi .
$$

It has mass tending to one. Indeed multiplying the Poisson probabilities by $\sqrt V\,2^{-k}$ gives exactly the size law of a Poisson cloud of mean $\theta/2$. Generate that many iid points, discard size below four and identifier collisions, and condition the part's mark to land in its designated interval. This gives $\rho_i$ including the discarded mass. Call these planted parts.

### Joint law of any fixed number of pair tests

Plant finitely many independent parts of prescribed types. For each edge of a fixed simple graph test whether they are selected on their union. The limiting probabilities per edge are

$$
h_{AA}=p/m,\qquad h_{AB}=t/u,\qquad h_{BB}=w/v,
$$

and the pass indicators converge jointly to **independent** Bernoulli variables with these probabilities, conditional on the prescribed types.

To see this, restrict to typical sizes $\theta/2+o(\theta)$ and distinct addresses at all relevant resolutions. The discarded mass is $o(1)$ by Poisson concentration and the collision bound, also for the pooled points. The planted candidate is eligible. In a union of sizes $k,l$ call a competing partition crossing if **both** of its labels meet both planted parts. There are at most $2^k+2^l$ noncrossing alternatives. Apart from the planted pair itself, none uses a planted label. Their expected number with two marks is bounded by $D_0^2(2^{-k}+2^{-l})$. Delete them with a vanishing error.

Every remaining competitor uses labels spanning exactly its two roots. Those keys cannot occur on a different tested edge. Within each edge no two candidates share a label. The full-union clocks have their own distinct keys. This proves the required independence after deletion, conditional on the addresses and planted types. On one edge with the planted candidate and $K'-1$ surviving size partitions, exchangeability gives the conditional acceptance probability

$$
\frac{(1-b/N)^{K'}-(1-(b+a)/N)^{K'}}{K'a/N}.
$$

Indeed without planting, multiply the probability that a distinguished candidate has the specified tier and wins by $K'$. This gives the probability the tier wins. The AB orientation does not affect the calculation. Since $K'/N\to1$, the displayed expression gives the three limits. The proof applies also to two edges sharing a root.

### Why planting is legitimate for the output distribution

Let $B(e,f)$ indicate that the rule selects the nonempty pair on its union. Write $C(e)$ for the whole decision on $e$. The [reuse identity](PARITY_CONTINUUM.md#1-a-formulation-in-terms-of-which-configurations-get-reused) gives, for a marked nonempty label,

$$
L(e):=\frac{X(e)}{\sqrt V}
=\frac{C(e)}{\sqrt V}+\sum_j c_j\int B(e,f)\,d\rho_j(f).
$$

Only marked labels can be split partners. Under $\rho_i$ the first moment of $L$ tends to $\ell_i=\sum_j c_j h_{ij}$. Expand the square and apply the two-edge result above to see that the second moment tends to $\ell_i^2$. Hence $L\to\ell_i$ in mean square and

$$
q|_i=(c_i/2)L\rho_i,\qquad
\|q|_A-r\rho_A\|_{\rm TV}+\|q|_B-s\rho_B\|_{\rm TV}\to0,
\qquad
\ell_A=2r/c,\quad\ell_B=2s/d.
$$

Thus the planted graph calculation transfers to independent draws from the **actual marginal**, with the same scores the rule generates. Convergence in total variation also holds for any fixed number of draws by telescoping the product measures.

### Six-way result

| Quantity | Limit, rounded |
|---|---:|
| Probability a draw belongs to A | 0.557658 |
| Probability an AA pair is recovered given both types | 0.940025 |
| Score on typical AA pairs, $2r^2/c^2$ | 2.487858 |
| Probability all six draws are A and all 15 pairs work | 0.011893 |
| Probability of recovering any independent pair as a split | 0.364721 |

The fourth row is $r^6 h_{AA}^{15}$. All those successful pairs are on the list except on vanishing mass because their scores converge to a value strictly above two. The fifth row is $r^2 h_{AA}+2rs h_{AB}+s^2 h_{BB}$, without requiring the list. It explains the failure of the pairwise test.

There is room even for the exceptional sets of the earlier theorem. Restrict all 15 scores to $(2,2.5)$ at a cost $o(1)$. Delete any symmetric event of $P$-mass at most $1/20000$. On chosen edges $dQ=Z\,dP$, so the loss over all tests is at most $15\cdot2.5/20000$. The limiting lower bound remains **above 1%**.

All six sizes are $\theta/2+o(\theta)$ and all six log densities are $\theta/2+\log\ell_A+o(1)$ on this event outside vanishing mass. For any fixed number of prescribed equal-cell partitions with $\theta\ll m_{\rm cells}\ll\theta^2$, the [triangle interleaving proof](PARITY_DENSE.md#joint-structure-in-the-limit) applies to all 15 edges. In detail, the opposite-edge measure is bounded by $2.5P$, so its union is dominated by $2.5\Pi$. Each exceptional triangle integral tends to zero. Drop the other clique factors and take a finite union bound. Thus about half the double cells of **each** union are separated. This argument allows the partitions to depend on the rule and intensity. It does not let them depend on the realized cloud.

## 4. A stronger test for unrestricted competitors

The six-way experiment samples from the reusable parts. To test whether they also cover inputs efficiently, charge for **every score threshold at once**.

### From coverage to a rank penalty

Fix a measurable collection of candidate splits, and consider an event $S$ of actual decisions among them with probability $b>0$. Put $Y=2Z$ and write $v(t)$ for the $\nu$-volume of candidates in the collection with $Y>t$. Let $F(t)=P(S,Y>t)$. Necessarily $F(t)\le v(t)$. The independent Poisson benchmark for a list of volume $v$ is $1-e^{-v}$.

Suppose for every $t>0$,

$$
F(t)\le 1+\epsilon-e^{-v(t)} .
$$

Choose $0<r<1$ with $1+\epsilon-r\le e^{-r}$, and set

$$
w(x)=
\begin{cases}
1&0\le x\le r,\\
(1+\epsilon-x)^{-1}&r<x\le1.
\end{cases}
$$

For $s=F(t)$ we have $\int_0^s w(x)\,dx\le v(t)$. Up to $r$ use $s\le v(t)$. Above $r$ the integral is $r+\log(1+\epsilon-r)-\log(1+\epsilon-s)$, at most $v(t)$ by the two assumptions.

Let $Y^*(x)$ be the decreasing rearrangement of the chosen scores on $S$, with **unnormalized** rank $x\in(0,b)$. Ties occupy intervals of the appropriate mass. Integrate over $t$ and exchange nonnegative integrals to get

$$
\int_0^b w(x)Y^*(x)\,dx\le\int_0^\infty v(t)\,dt
=\int_{\rm collection}Y\,d\nu=:M.
$$

Apply Jensen to the weighted score and subtract the mean log weight. This gives

$$
\boxed{\mathbb E_P[1_S\log Y]\le b\log(M/b)-J(b),\qquad
J(b)=\int_0^b\log w(x)\,dx.}
$$

The proof also works if the left side is minus infinity. Under the stated hypothesis the penalty is the price of having many candidates concentrated on the same inputs.

### A gap of more than a quarter

**Theorem.** At $\theta\ge50000$ and price $1/2$, any deterministic rule with positive split probability tying or beating W has a middle class and a threshold $t$ for which

$$
F(t)>1-e^{-v(t)}+1/4,\qquad 0.80<v(t)<\log 4.
$$

Here the collection is all pairs of middle labels and $S$ consists of chosen middle-middle splits. This threshold is global within the class. Its volume need not be the previous $1.5$.

Use [Step 1 of the short-list theorem](PARITY_COVERAGE.md#step-1-isolate-a-frequent-class-of-splits) with no additional exceptions. Recall that the middle class is a band of log densities $[a,\theta-a]$ on nonempty labels, for a threshold $a\in[\theta/8,3\theta/8]$. Write $b=P(S)>0.95$, $\sigma\ge b$ for the total split probability, $d\le12/\theta$ for the irregular split probability, and $z=e^{-\theta/8}$. The candidate budget satisfies

$$
M=2q(\text{middle})^2\le 2(b+d+z)^2 .
$$

If the asserted gap fails, take $\epsilon=1/4$ and $r=0.81$. The preceding rank bound improves the gain estimate in that step by retaining $-J(b)$. Indeed $b\log(M/b)\le b\log(2b)+2d+2z$, exactly the earlier budget. With $g(x)=x\log x$, $g(0)=0$, the result is

$$
\sigma/2\le G\le b\log(2b)+g(1-b)-J(b)+0.0064 .
$$

Now $J(1)=[x\log x-x]_{0.44}^{0.25}>0.204$. The missing tail has length $1-b$ and integrand at most $\log 4$. Since $1-b\le1/4$, we get $g(1-b)-J(b)\le-J(1)$. This contradicts $\log 2-1/2+0.0064<0.204$. The claimed interval for $v$ follows from $F\le\min(v,1)$, monotonicity of $v+e^{-v}$ and $0.80+e^{-0.80}<1.25$.

The theorem specifies an excess over the mathematical curve $1-e^{-v}$. It is not a claim of a 25-point gap for an independently resampled list at the same *fixed* budget as before.

## 5. Why a different ranking of the marked parts cannot fix coverage

Here the distinction between two kinds of independence matters. The original type marks are independent on distinct subsets given addresses without collisions. An arbitrary new ranker can inspect **all** the coordinates of every part, including addresses and other marks. Independence of the original marks alone would not justify applying the independent coverage bound to its new list.

We choose the resolutions $M_k$ so that even this ranker faces a coverage ceiling. The construction is deliberately extravagant. The sizes of the finite tables serve an existence proof.

**Uniform coverage bound.** Give every marked part any nonnegative measurable score $u(e)$. Consider all decompositions with two marked parts and $u(e)u(f)>T$. At any threshold, if the expected number of these candidates is $v$, then

$$
\Pr_\Pi(\text{at least one such decomposition})\le 1-e^{-v}+o(1).
$$

The error is uniform over scores and thresholds, which can change with $\theta$. We prove the result first at fixed count $n\to\infty$. Let $A_k$ be the indicator of any mark on $k$ iid ordered locations and $p_k=D_0 2^{-k}$ for $k\ge4$, zero below four. Thus $\mathbb E A_k\le p_k$. We may restrict to the size window of Section 2. Indeed for any partition into sizes $k,n-k$ the two marks involve independent disjoint inputs. The expected number of marked pairs outside the window is bounded by $D_0^2/2$ times the binomial tail for the window, which tends to zero.

### 5.1. Marks are hard to predict from proper subsets

For a bounded function $h$ on $k$ locations, let $\|h\|_*$ be the supremum of

$$
\left|\mathbb E\, h(x_1,\ldots,x_k)\prod_{i=1}^k u_i(x_{-i})\right|
$$

over indicator functions $u_i$ each missing its indicated coordinate. This tests joint restrictions on all proper faces of a tuple. By integrating level sets it also bounds the expression for factors in $[0,1]$.

For our marks,

$$
\|A_k-p_k\|_* \le \left(\binom{2k}{2}/M_k\right)^{1/2^k}.
$$

Apply Cauchy–Schwarz once per coordinate. At step $i$ first average in coordinate $i$, drop the bounded factors independent of it by squaring over the remaining variables, and introduce an independent copy of coordinate $i$ to expand the square. The $2^k$-th power of the tested expectation is bounded by the mean product of $A_k-p_k$ at the $2^k$ corners made from two independent choices of each point. If all $2k$ identifiers differ, these corners use distinct keys and the conditional mean product vanishes. In the remaining case use the collision probability.

### 5.2. Replace refinements by bounded probabilities

Suppose the marks on size $k$ are subdivided into $L$ measurable bins with indicators $f_j$ summing to $A_k$. For any desired $\eta>0$ there are functions $g_j\ge0$ with

$$
\sum_j g_j\le p_k\quad\text{pointwise},\qquad
\|f_j-g_j\|_*\le\eta\quad\text{for each }j
$$

provided the last discrepancy bound is sufficiently small depending only on $k,L,\eta$.

Start with the trivial partition of the space of tuples. Use the conditional means of all $f_j$ on its atoms. Whenever one residual has discrepancy above $\eta/2$, refine by the $k$ face tests witnessing it. The sum of the squared $L^2$ norms of the conditional means increases by at least $\eta^2/4$. Indeed the witnessing product is measurable in the refinement and has norm at most one, so the change in the corresponding mean has norm at least $\eta/2$. The squared changes add by orthogonality. The energy is at most $\sum_j\mathbb E f_j^2\le1$. Thus after at most $R=\lceil4/\eta^2\rceil$ refinements there are at most $2^{kR}$ atoms.

Each atom is a product of face indicators, by grouping tests and their complements by the missing coordinate. The integrated excess of the sum of conditional means above $p_k$ is therefore at most $2^{kR}\|A_k-p_k\|_*$. Scale the vector down proportionally where needed. If this last bound is at most $\eta/2$, the additional $L^1$ error in any bin is at most $\eta/2$, proving the assertion.

### 5.3. Compare an arbitrary list with independent tests

Fix $n$. Use $L=n$ ordered bins of equal probability under the marked law at each relevant size. Break score atoms for binning by an auxiliary independent uniform attached to the first named point of the tuple. This does not change the score. The face bound still holds after adjoining these point coordinates, by fixing them during the test. Empty classes can be omitted.

For each pair of sizes, keep only rectangles of the bin grid on which the product passes the threshold almost everywhere. At most $2L$ rectangles are ambiguous. Indeed the acceptance boundary is decreasing in the two ordered ranks. In each row there is at most one boundary cell plus the number of column boundaries crossed within that row, with total variation at most $L$. Equivalently, two ambiguous cells cannot have both indices strictly increasing. As the two endpoints are independent on a fixed named partition, this loses expected list volume at most $D_0^2/L$ summed over all partitions. The probability of a lost hit is bounded by the same quantity.

For a candidate $a=(E,F)$, write its rounded indicator as

$$
H_a=\sum_{(i,j)\ {\rm kept}} f_i(E)f_j(F).
$$

Let $G_a$ be the same expression using the bounded replacements $g$. Both lie in $[0,1]$, and $G_a\le D_0^2 2^{-n}=:\delta_n$. We claim that

$$
\left|\mathbb E\prod_a(1-H_a)-\mathbb E\prod_a(1-G_a)\right|=o(1),\qquad
\left|\mathbb E\sum_a(H_a-G_a)\right|=o(1).
$$

Replace one candidate at a time in the product. For a replacement at $a$, temporarily drop other factors whose partitions fail to cross $a$, meaning one of the four intersections is empty. The error in that telescoping term is bounded by the expectation of $(H_a+G_a)$ times the sum of the dropped hit factors. There are at most $4\cdot3^n$ ordered pairs of such distinct partitions, by allowing only three intersections. For each pair, the expected product of hit factors is at most $\delta_n^2$ plus the address-collision probability. For two original factors use independence of the four distinct subset marks given collision-free addresses. For a replacement factor use its pointwise cap and $\mathbb E H_a\le\delta_n$. The resulting total error is $o(1)$ with the resolutions below. This step handles containment, where a test involving one larger label could otherwise read all the coordinates of a smaller one.

With these factors dropped, expand the remaining product. In each rectangle use

$$
f_i(E)f_j(F)-g_i(E)g_j(F)
=(f_i-g_i)(E)f_j(F)+g_i(E)(f_j-g_j)(F).
$$

For the first term fix every point outside $E$. Each other bin factor depends on a proper subset of $E$ by crossing. Grouping by a missing coordinate puts their product in the face test of Section 5.1. Its integral against the residual has absolute value at most $\eta$. The second term works with $F$. The same comparison without other factors gives the sum claim. Both errors from the expansions are each at most

$$
2^{n+1}L^2(1+L^2)^{2^n}\eta .
$$

**Choosing the fixed resolutions.** For count $n\ge8$ take $\eta_n=2^{-3n}(1+n^2)^{-2^{n+1}}$ and $R_n=\lceil4/\eta_n^2\rceil$. For each $k\ge4$ choose a finite $M_k$ so large that for every $k\le n\le4k$, $n\ge8$,

$$
\binom{2k}{2}/M_k\le 2^{-10n},\qquad
2^{kR_n}\left(\binom{2k}{2}/M_k\right)^{1/2^k}\le\eta_n/2 .
$$

There are only finitely many constraints on each $M_k$. These choices suffice for the expansion and collision estimates, uniformly over the score function. They also justify the collision limits used earlier. Only the proof of the ceiling for *arbitrary* rankers calls for such extreme resolutions.

### 5.4. Finish the coverage bound

The surrogate product can be interpreted as the probability of no hits in conditionally independent trials with success probabilities $G_a$. No independence assumption is made on the functions $G_a$ themselves. For $\delta_n<1$,

$$
\mathbb E\prod_a(1-G_a)
\ge \mathbb E\exp\left(-\frac{\sum_a G_a}{1-\delta_n}\right)
\ge\exp\left(-\frac{\mathbb E\sum_a G_a}{1-\delta_n}\right).
$$

Use $\log(1-x)\ge-x/(1-x)$ and Jensen. Conditional on count $n$ the original expected number of candidates $v_n$ is at most $D_0^2/2$. The comparisons give coverage at most $1-e^{-v_n}+o(1)$ uniformly as $n\to\infty$. Average over the Poisson count, which diverges in probability, and use concavity of $1-e^{-v}$ to finish. The same proof works for other fixed finite total widths and corresponding minimum label sizes.

## 6. Re-entry for all selectors of this family

At half a nat Section 4 already excludes every competitive dense rule whose splits always use two marked parts. Apply the rank argument with the collection restricted to **marked middle** pairs. This can only decrease the score budget, and Section 5 applies with score zero outside the middle class.

Here is the general argument. Fix any price $\lambda>0$. Suppose there are deterministic nontrivial competitors along a sequence $\theta\to\infty$ whose splits use only marked parts, with no restriction on whole decisions. By the [rare-split bound](PARITY_CONTINUUM.md#excluding-vanishing-split-rates), after passing to a subsequence the split rate $\sigma$ tends to $s>0$. Take all splits as the event and all doubly marked candidates as the collection in Section 4.

The probability of a marked whole input is at most $D_0 e^{-\theta/2}$. Consequently the endpoint mass on marked labels is at most $\sigma+o(1)$ and $M\le2(\sigma+o(1))^2$. In the [gain formula](PARITY_CONTINUUM.md#a-bound-on-products-of-endpoint-densities) the retained-label contribution is $o(1)$, since only marked retained labels can also be used in splits and $\log X\le\theta$ on them. The empty term is at most $g(1-\sigma)$.

Section 5 gives a uniform error $\epsilon\to0$ for every score threshold. Choose $r\to0$ satisfying $1+\epsilon-r\le e^{-r}$, for instance $r=2\sqrt\epsilon$ for sufficiently small positive errors by Taylor's bound. Then $J(\sigma)\to\int_0^s-\log(1-x)\,dx=s+g(1-s)$, including $s=1$ by integrability. The rank inequality gives

$$
\lambda s\le\limsup G
\le g(1-s)+s\log(2s)-s-g(1-s)
=s\,[\log(2s)-1]<0.
$$

This contradiction proves strict eventual optimality of W against every positive split rate in the restricted class. Mixtures obey the same conclusion by convexity of the reward.

### A genuine return with one fixed family

Allow **every nonempty part of size at most 16** as well as all the marked parts. There is still no restriction on whole decisions. The dense proof is unchanged. The additional labels have vanishing Poisson probability even after multiplication by $\theta$. Their effect on the coverage estimate is confined to the discarded size tail once $n>64$. For that tail one can use the larger fixed bound $2^{16}2^{-k}$ on the probability of eligibility. The six-way construction remains available unchanged.

At price $1/2$ the [unrestricted low-intensity bound](PARITY_CONTINUUM.md#3-the-onset-of-splitting-at-a-higher-price) gives W through $0.32$. At $\theta=1$ run the [16-cell middle witness](PARITY_DENSE.md#a-middle-phase-using-those-same-cells) on clouds of at most 16 points and W otherwise. The original witness has $G/\sigma>0.52076$ and $\sigma\ge15/(32e)>0.17$ by considering two points in distinct cells. Thus $G-\sigma/2>0.003$ before truncation.

The changed probability is at most $\delta=\Pr(N>16)\le(18/17)/17!<4\cdot10^{-15}$. The two endpoint densities $X,X'$ are bounded by $1+e<4$, and coupling the decisions gives $\int|X-X'|\,d\Pi\le4\delta$. On $(0,4]$ we have $|1+\log x|\sqrt{x}\le5$ by elementary differentiation. Hence $|g(x)-g(y)|\le10\sqrt{|x-y|}$. The [gain identity](PARITY_CONTINUUM.md#1-a-formulation-in-terms-of-which-configurations-get-reused) and Jensen bound the change in $G$ by $20\sqrt\delta<0.000002$. The split charge can only decrease. The truncated witness therefore still wins strictly at one and by continuity in a neighborhood of one. Continuity here also follows directly from the finite truncation, since only clouds with at most 16 points change their decisions from W.

Thus the same admissible parts give W at low intensity, a split advantage in the middle and W again eventually. No estimate of the last transition intensity or uniqueness of the intervening phase is claimed.

## 7. What remains

[Inverse coverage](PARITY_INVERSE.md) derives a necessary prediction test using recombinations of roughly half of each candidate part. It does not require a bound on the frequencies of eligible labels by size.

The construction gives a dense subfamily whose members are highly interchangeable. Its partners outside that subfamily have much lower reuse. An unrestricted counterexample must arrange the alternatives for the **same cloud** so that the high-score events cover unusually different inputs. Merely making labels rarer or trying a different rule for selecting among the marks above cannot do this.

One next target is to exploit the quarter-gap theorem contrapositively. The proof of Section 5 works when rare labels admit sufficiently uniform upper bounds against tests on proper subsets. A candidate counterexample would have to escape those hypotheses, for example through structure already detectable from smaller subconfigurations or very unequal mark frequencies across sizes. Establishing how that structure interacts with the need for many interchangeable partners could decide the unrestricted question.

### Reproduction and proof scope

```sh
lake build Rati examples
python3 -B examples/parity_reuse.py
```

[Reuse.lean](../Rati/Condensation/Reuse.lean) checks the tier identity, weighted variance expansion, six-way numerical implication, independent product bound, rank-volume comparison, finite layer and log-score inequalities, and scalar quarter-gap contradiction. [The verifier](../examples/parity_reuse.py) checks small finite combinatorics with exact rationals and encloses the limiting probabilities and inequalities with outward-rounded decimals. The deterministic continuum construction, asymptotic graph law, integral reduction and uniform approximation argument are mathematical proofs outside Lean. The finite check of a planted six-tuple is an illustration. The frequency claim comes from the limiting calculation.
