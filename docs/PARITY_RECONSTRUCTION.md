# Can each participant reconstruct the organizing variable?

**Persistent suppression alone does not force local reconstruction.** There is a deterministic continuum rule whose own scores give a unique selected hit at a responsive root on **over 56% of all trials**. Its response persists down the logarithmic refinement hierarchy. On those trials no two local encoders agree on a successful spatial cut more than **45%** of the time, even with public randomness. The [proposed reconstruction target](PARITY_LATENT.md#7-what-would-close-the-gap) was 63% on a population of over 51.6%.

There is a stronger sense in which the organization can be joint. On the parity branch of this example, conditional on a unique feasible split and with the two roles specified, **every pair of bounded local tests becomes asymptotically uncorrelated**, uniformly over the tests. A balanced bit cannot be read reliably by both participants. An observer of the union can solve for every assignment bit.

**Unrestricted re-entry remains open.** The example loses. Although it has the required population of responsive decisions, it fails the stronger score-volume and information bounds on a winner. We also prove re-entry for a separate fixed family allowing arbitrary selection among two internal parity tests, without the example's fixed spatial regions. The obstruction there comes from inconsistency of the joint equations.

| Test at half a nat | Necessary for a dense competitor | Reconstruction example |
|---|---:|---:|
| Split probability | $>0.95$ | $\to0.75$ |
| Endpoint information in nats | $<0.219$ | Already above $0.219$ from roles |
| Twice selected coverage minus volume | $>0.71$ at some threshold | About $0.50$ at the exhibited threshold |
| Responsive unique decisions | $>51.6\%$ at that same threshold | $>56\%$ at the exhibited threshold |

The local encoders see only their own parts and an optional independent public seed. They may be designed knowing the entire rule. Success requires agreement on a cut assigning the points to the two parts in either orientation, with at most $\max(2,0.01|E\cup F|)$ mistakes. This tests an explanation of the actual split. A record that just names the branch or role need not explain the assignment of bulk points.

## 1. A local check with a global solution

In the [Poisson model](PARITY_DENSE.md#1-an-information-budget-and-a-product-score) each point comes with independent coordinates obtained by distributing the digits of its uniform location. All checks below are deterministic given the points. For a group of $n$ points give each point a fair tag $b_i$, an address in a finite set of size $m$ and a table of independent fair bits indexed by addresses. Take $m=\lceil(1+\theta)^6\rceil$. On distinct addresses put

$$
M_{ij}=\text{bit at }i\text{ indexed by }j
        \ \oplus\ \text{bit at }j\text{ indexed by }i,\qquad M_{ii}=0.
$$

Here the indices mean the addresses. Conditional on them the unordered edges are independent fair bits. Among $O(\theta)$ points collisions have probability $O(\theta^2/m)$. Use the same tables each time a part is inspected. No external random graph is supplied.

A part of type $t\in\{0,1\}$ passes when every point in it satisfies
$$
b_i=t+\sum_{j\text{ in that part}} M_{ij}
\quad\text{over }\mathbb F_2 .
$$
Let $x_i$ be its assignment bit in a split into a type-zero part and a type-one part. Write $d=M\mathbf1$, $L=\operatorname{diag}(d)+M$, $A=I+L$. The equality indicator of two bits is $1+x_i+x_j$ in this field. The two local checks together are exactly
$$
\boxed{Ax=b+d.}
$$
In particular a hit at one assignment fixes the entire tag vector given the graph. It has probability $2^{-n}$, independently of the graph. If $D=\dim\ker A$, the number of solutions is either zero or $2^D$. A fresh cloud passes with probability $2^{-D}$ given the graph. A planted solution is unique precisely when $D=0$. For now allow empty sides. Later, anchor points guarantee that both full parts are nonempty.

### Why this suppresses rivals

As $n$ grows the two relevant probabilities tend to
$$
u=\Pr_{\rm lim}(D=0)=0.41942244\ldots,\qquad
c=\lim\mathbb E 2^{-D}=2/3.
$$
Consequently, conditional on one assignment hitting, the probability of no other hit tends to $u$. On a fresh cloud the probability of no hit tends to $1-c$. The response is **above 8.6 percentage points**. The expected number of hits is exactly one. This mechanism uses simultaneous linear constraints on the points.

### Derivation of the constants

The law of $A$ is uniform on symmetric binary matrices with $A\mathbf1=\mathbf1$ because the off-diagonal entries are free. In a basis starting with $\mathbf1$, the first row of the bilinear form is the sum-of-coordinates functional. For odd $n$ complete with a basis of the even subspace. The matrix is a unit block and an independent uniform symmetric block of size $n-1$. For even $n$ take an odd vector second and complete with even vectors. The matrix has the form
$$
\begin{pmatrix}0&1&0\\1&a&v^T\\0&v&C\end{pmatrix}.
$$
Its nullity equals that of the uniform symmetric block $C$ of size $n-2$, by solving the first two rows. Uniformity follows from the bijective change of basis and the fixed first row.

Border a uniform symmetric matrix of nullity $k$ by a fresh uniform column, its transpose and an independent diagonal bit. The column misses the old image with probability $1-2^{-k}$, reducing nullity by one. Otherwise eliminate it and use the fair bit to keep or increase nullity with equal chances. Thus the stationary weights, by adjacent balance, are proportional to
$$
w_0=1,\qquad w_k=\prod_{j=1}^k (2^j-1)^{-1}.
$$
For an elementary convergence argument, run a chain from zero and a stationary chain. The conditional expectation of the next $2^k$ is $2^{k-1}+1$, so both chains have moment at most two. Couple them using a common uniform draw at each step, putting a decrease first, or a stay first at zero. In any block of $B$ steps, if both start at most $B$, then $B$ draws below $1/2$ coalesce them. If the probability still apart tended to $a>0$, choose $B$ with $4\cdot2^{-B}<a/2$. Every such block would then remove at least $(a/2)2^{-B}$ from that probability, a contradiction.

For $W(z)=\sum w_k z^k$ the recurrence gives $W(2z)=(1+z)W(z)$. Hence $u=1/W(1)$ and $c=W(1/2)/W(1)=2/3$. The verifier bounds the tail after 24 terms by a geometric series.

## 2. What a local observer can learn

For fixed role sizes $k,l$ draw two independent parts, each conditioned to pass its own check. Ignore anchor points for this section. One can plant a part by sampling its addresses and table bits as usual and then setting its tags from its internal matrix. Conditional on all addresses being distinct the planted pair has **exactly** the law of a uniformly chosen assignment conditioned to hit at the given sizes. A further conditioning on nonsingularity gives a uniquely solvable input. Random naming has no effect on this statement.

### No shared spatial explanation

In a planted part, inspect every point except one, including their entire tables. Their tags remain independent fair bits given their other coordinates and all addresses. The omitted point supplies a distinct independent bit to each visible tag. Thus the visible points have their ordinary iid law up to address conditioning. Even a cut that reads all the digits of a location is subject to this fact.

For a fixed cut and two independent planted parts with $k,l\ge0.2\theta$, one side has desired color of probability at most $1/2$ on the bulk region. The chance of at most $0.02\theta$ errors on that side is exponentially small by the binomial tail on all but one point. Address conditioning changes this bound by a factor tending to one. Allow both orientations. In the construction below, except for exponentially small count tails the total input size is at most $2\theta$, so this covers the [one percent error allowance](PARITY_LATENT.md#4-how-much-does-a-spatial-explanation-cost).

If two independent local observers name the same successful cut, a particular state with marginal probabilities $p_s,q_s$ contributes at most $\min(p_sq_s,\epsilon)$, where $\epsilon$ is the uniform fixed-cut bound. Summing gives at most $\sqrt\epsilon$ by [local agreement](PARITY_LATENT.md#can-the-two-parts-independently-name-the-same-explanation). Fix the public coins first. Independent extra point data on either side do not help. Conditioning on uniqueness costs only a bounded factor since $u>0$. The same fixed-cut estimate excludes even centralized selection from any $\exp(o(\theta))$ preassigned menu of cuts on this branch.

### A stronger statement for arbitrary local concepts

The preceding proof concerns cuts. Could both sides still recover some balanced common bit unrelated to a cut? We show that for all local tests $|f|,|g|\le1$,
$$
\sup_{f,g}\left|\mathbb E[f(E)g(F)\mid D=0]-\mathbb E f(E)\,\mathbb E g(F)\right|\longrightarrow0
\tag{1}
$$
in the independent planted experiment with $k,l\to\infty$ and negligible address collisions. Define the conditioning event to require distinct addresses too. The unconditioned means are under the two planted marginals. Either test may depend on the intensity and the full point data. The result applies to the tagged roles, before a random swap of the parts. In particular it leaves open an orientation bit for role-aware readers.

Here is the proof. We first show that for any $|\phi|\le1$ the conditional mean of $\phi(D)$ given both internal graphs differs from its ordinary mean by $o(1)$ in mean square. Only the **cross edges** are averaged. This step will also handle the choice among ties in Section 3.

**Fourier calculation.** Put $V=\mathbb F_2^n$, $e=\mathbf1$, $W=e^\perp$. The space of symmetric differences $B$ with $Be=0$ has basis
$$
B_{ij}=(e_i+e_j)(e_i+e_j)^T,\qquad i<j ,
$$
as seen from the off-diagonal entries. On the affine space $A=I+B$, expand the centered function $\phi(D)-\mathbb E\phi(D)$ in signs $(-1)^{\ell(B)}$ for binary linear functionals $\ell$. These signs form an orthonormal basis by cancellation. Total squared coefficient mass is at most one. The conditional expectation retaining just the two internal graphs keeps precisely the frequencies vanishing on every cross $B_{ij}$. Its squared norm is their total mass.

Each nonzero $\ell$ gives a nonzero quadratic function $Q(v)=\ell(vv^T)$ on $W$ because the edge vectors already detect it. Its zero fraction is at most $3/4$. If the polar form is nonzero take two directions with pairing one. The sum of the four values on each translated plane is one, giving at least one nonzero value. Otherwise the function is nonzero linear.

Use the group of invertible maps $T$ with $Te=e$ and $T^Te=e$. Congruence $A\mapsto TAT^T$ preserves the affine space, uniform law and nullity. On Fourier coefficients the affine translation can change signs, so **squared** coefficient mass is invariant under the induced action. On quadratic functions the action substitutes $Tv$ for $v$ (or its inverse, which has the same uniform law). On $W$ this group realizes all invertible maps when $n$ is odd and all invertible maps fixing $e$ when $n$ is even. Extend by fixing $e$ in the odd case or a chosen odd vector in the even case.

Choose $h=\min(k,l,\lfloor n/4\rfloor)$ disjoint cross edges. Their vectors are independent, even modulo the fixed line in the even case, since they leave coordinates uncovered. A uniform group element sends them successively to uniform vectors outside the span of earlier images and the fixed line if present. For each image the chance of a zero of $Q$ is at most
$$
\frac{3/4}{1-2^{h+1}/2^{n-1}}\le0.8
$$
for large $n$. Thus a nonconstant frequency survives the cross-edge averaging after a random change of basis with probability at most $0.8^h$. Average the invariant spectral mass to get the promised mean-square bound.

**From graphs to full point data.** It would be insufficient to treat the cross edges as fresh after both full parts are known. Each point also carries the table entries used across the cut. Instead draw two independent copies of each planted part. Write $H(E,F)$ for the centered nullity test on their union, zero on collisions. By Cauchy–Schwarz twice,
$$
|\mathbb E f(E)g(F)H(E,F)|^4
\le\mathbb E\prod_{i,j=1}^2 H(E_i,F_j).
$$
Conditional on distinct pooled addresses and the four internal graphs, the four cross blocks are independent. They use disjoint table entries, including on a shared vertex. The right side therefore tends to zero by the conditional mean-square bound on one factor and boundedness of the other three, with $o(1)$ for collisions. Take $\phi(D)=1_{\{D=0\}}$ and divide by the probability of uniqueness to prove (1).

The bound also holds for random role sizes drawn independently and concentrated at order $\theta$. Center first at the mean for their sum, which tends uniformly to the same limit, and condition on the four sizes in the preceding argument. In particular it applies to the independent Poisson planting below.

**Interpretation.** Taking one test constant gives the conditioned marginal estimates too. A pair of asymptotically fair local bits agrees with probability at most $1/2+o(1)$. Any two discrete records agreeing with probability $1-o(1)$ must concentrate on a single common value. To see this, assign independent random signs to all possible record values, apply (1) to the two resulting sign tests, and average. The agreement probability differs by $o(1)$ from the inner product of the two independent record distributions. That inner product is bounded by the largest atom of either one. For standard Borel records the argument applies first to finite measurable partitions, then to a refining sequence separating points. Public randomness can itself supply common bits, so these conclusions concern the extra information after fixing the public randomness.

## 3. A rule scored by its actual endpoint frequencies

We now put the checks inside the continuum model. This addresses two issues with a bare assignment example. The candidate list must come from the actual marginal scores, and the responsive population must be large. The following is a sequence of rules, one for each sufficiently large intensity.

Partition the unit interval into five regions of the indicated lengths. The names in the last two columns give the compulsory role in each branch.

| Region | Length | Parity | Spatial |
|---|---:|---|---|
| $U$ | $0.08-40/\theta$ | Left | Left |
| $V$ | $0.08+40/\theta$ | Right | Right |
| $J$ | $0.04$ | Left | Right |
| $K$ | $0.04$ | Right | Left |
| Bulk | $0.76$ | Solve the checks | Split by a fixed cut |

In the spatial branch give a fixed bulk subregion of length $0.38-80/\theta$ to the left and the rest to the right. Rescale each region to supply independent coordinates. Use the parity graph only on the bulk. Require each anchor region $U,V,J,K$ to be nonempty and the bulk addresses distinct. Failures use W.

A fresh coordinate on the first point of $U$ in an independent continuous ordering chooses the spatial branch with probability $1/4$, parity otherwise. On the parity branch use type zero on the left bulk and type one on the right. Choose uniformly from all solutions by adding modulo one two fresh uniform coordinates on the first points of $U$ and $V$. Use address order for the list. This tie coordinate is uniform even after seeing either individual part in the planted experiment. If there is no solution use W. The final orientation is fair as usual. All randomness up to orientation is read deterministically from the cloud.

### Eligible parts and their volumes

An eligible part contains both its designated anchors and no other anchor type, obeys its bulk test and has distinct bulk addresses. The left part must also give the designated branch on the gate in $U$. Denote the four classes by $P_L,P_R,S_L,S_R$. They are pairwise disjoint by their anchors. A legitimate candidate pairs the two roles of one branch. With all anchors present, the gate allows exactly one branch. Write $N=e^\theta$ and let $\Pi$ denote the original Poisson law. The class masses are asymptotic to
$$
\Pi(i)\sim h_i N^{-1/2}e^{-a_i}.
$$

| Class | $h_i$ | $a_i$ | Limit of $X/(\sqrt N e^{a_i})$ under $\Pi(\cdot\mid i)$ |
|---|---:|---:|---:|
| $P_L$ | $3/4$ | $40$ | $2/3$ |
| $P_R$ | $1$ | $-40$ | $1/2$ |
| $S_L$ | $1/4$ | $120$ | $1$ |
| $S_R$ | $1$ | $-120$ | $1/4$ |

For a parity part with $k$ bulk points, passing its check has probability $2^{-k}$ given distinct addresses. Tilting the Poisson probabilities by this factor gives a new bulk mean $0.38\theta$ and total multiplier $e^{-0.38\theta}$. The anchor restrictions give the other factors. Equivalently, the planted class law takes the indicated allowed Poisson counts, conditions on anchor presence, gate if applicable and no collisions, and sets the bulk tags. For a spatial part one simply omits its forbidden regions. The total part count in either case has law within $o(1)$ in total variation of Poisson with mean $\theta/2-a_i$.

### Verification of the scores

Recall $X=2\,dq/d\Pi$. For a nonempty label $e$ its [reuse formula](PARITY_CONTINUUM.md#1-a-formulation-in-terms-of-which-configurations-get-reused) is the retained indicator plus $N$ times the probability of being chosen with an independent partner of law $\Pi$. Outside the four classes $X\le1$ on nonempty labels. The empty label is outside the size band.

Inside a class the only possible partner class is the other role of its branch. Under the two independent planted class laws a spatial pair always passes up to negligible collisions. For a parity pair its tag conditions already make it a solution. Given either part and the full graph, the unused partner clock gives selection probability $2^{-D}$ on distinct addresses. The bulk graph and the address assignment do not use the clocks. The four-copy bound in Section 2 with $\phi(D)=2^{-D}$ and $g=1$ shows that the conditional selection probability given one part tends to $2/3$ in $L^1$. Indeed one can take $f$ to be the sign of the conditional error. The same holds conditioning on the other part. Multiplying by the partner volume gives the last column of the table in probability. The retained indicator vanishes in the normalization. The limiting legitimate product scores $Z=X(e)X(f)/(2N)$ are therefore $1/6$ and $1/8$.

Use the ordinary central bands $||e|-\theta/2|\le20000\sqrt\theta$ and $|\log X(e)-\theta/2|\le60000$ for each part. Use **one threshold $Z>0.01$**. Each legitimate planted pair misses centrality or threshold on probability at most $10^{-7}$ eventually. The log bounds and score follow from convergence. For size, each Poisson variance is $\theta/2+O(1)$ with constant shift in the mean, so the two Chebyshev errors together are below $10^{-8}$ eventually.

What about candidates that do not respect the role pairing? Under the candidate measure $\nu$ an unordered pair of distinct classes $i,j$ has volume $N\Pi(i)\Pi(j)$, with an extra factor $1/2$ for identical classes. For $a_i+a_j>0$ the unwanted volume is at most $16e^{-80}$ in total, directly from the upper bounds without conditioning losses. For $a_i+a_j<0$ the upper bound $X(e)\le1+\sqrt N e^{a_i}$ from the partner volume rules out passing the score threshold eventually. The only zero sums are the legitimate pairs. A legitimate pair with a collision across its two parts has $o(1)$ volume. These estimates matter because a rare cloud can carry many alternative candidates.

Thus the expected **symmetric difference** between the actual score list and the legitimate solution list is below $10^{-6}$ eventually. This compares candidate counts, including all ties, before drawing a selected hit.

## 4. The responsive population and its reconstruction rate

For the legitimate list, at a typical count the limiting expected volume is one. The gate chooses a spatial solution with probability $1/4$, otherwise we have the parity system. Hence the limiting coverage and unique-selection mass are
$$
F_*=\tfrac14+\tfrac34 c=0.75,\qquad
a_*=\tfrac14+\tfrac34 u=0.56456683\ldots .
$$
Every uniquely solvable input is selected, and the choice among multiple solutions does not alter coverage.

Here are details ensuring that the response holds at individual roots. Use the [fixed-threshold procedure](PARITY_LATENT.md#3-a-fixed-threshold-with-many-responsive-decisions). Give the points random names and let $i$ range over unordered bipartitions at count $n$. Write $r_i$ for the distribution obtained by assigning each name independently to either side with probability $1/2$ and forgetting orientation. Include trivial partitions with zero hit probability if needed. For the legitimate list its expected hit counts by index and its selected unique probabilities converge in summed absolute difference to $r_i$ and $a_* r_i$ respectively, uniformly for $\theta/2\le n\le 2\theta$.

To verify this, first keep an ordered assignment. Integrating over point data with it fixed gives a factor per name of $1/2-a_L/\theta$ for left and $1/2+a_L/\theta$ for right, times the branch gate probability once. For the parity branch this uses the $2^{-k}$ tag probability for the entire bulk. Conditional on planting, all assigned locations follow the independent region choices with those weights normalized. Removing missing anchors and collisions costs $o(1)$ in total, and the bulk grows in probability. In the parity case the conditional chance of uniqueness is therefore $u+o(1)$ in mean, since planting leaves the graph unbiased. For spatial it is one. The squared likelihood ratio of the biased name assignment relative to fair names has expectation $(1+4a_L^2/\theta^2)^n=1+o(1)$. Cauchy–Schwarz gives the claimed convergence after forgetting orientation. Outside the count window the legitimate expected volume conditional on any count is at most one by the same weights before discards. Coverage tends to $F_*$ uniformly inside the window by Section 1.

For the actual threshold list let $p_i$ be hit probability and $a_i$ selected unique probability. Write $f$ for selected coverage and $v=\sum p_i$. At each count let $e_n$ be the sum of the two absolute profile errors against $r_i,a_*r_i$ plus $|f-F_*|$. The preceding comparison gives $\mathbb E e_n<10^{-5}$ eventually. A changed list costs its symmetric difference in the hit profile and at most one changed selected index in each of the other two comparisons because the actual decision stays fixed.

Drop counts with $e_n>0.04$ at cost below $0.00025$. At other counts $f\ge0.71$ and $v\le1.04$. Keep exactly the positive-probability roots satisfying $a_i/p_i\ge1-f+0.02$. On the discarded indices $a_i\le0.32p_i$. If their reference mass is $r$, then $0.56r-e_n\le0.32(r+e_n)$, so $r\le5.5e_n$. Selected unique mass on retained roots is at least $a_*-(1+5.5)e_n$, above $0.02$ even at the worst retained count. Averaging leaves **more than $0.56$** of all inputs. The original procedure could retain additional counts. Its extra trials obey the same upper bound on successful reconstruction below.

At every step of the balanced refinement use retained roots and filter the full pool. The omitted hit mass is $o(1)$ uniformly in admissible histories by the [cell estimate](PARITY_RECURSION.md#3-the-recursive-construction). Conditional on the current root hitting, the chance of no surviving rival is at least $a_i/p_i$. On fresh inputs it is at most $1-f+o(1)$. Thus the response exceeds **0.019 at every level** through depth $\lfloor\log_2(n/(\log n)^7)\rfloor$. The unique hit also decodes its hidden level exactly.

For local reconstruction, the entire spatial branch costs at most $1/4$ in unconditional success probability. Every parity split that is selected is among the legitimate candidates. Their expected successful local agreements are bounded by the legitimate pair volume times the success probability under two independent planted parts, which is $o(1)$ by Section 2. This argument even allows different encoders for the known roles and the two orientations. W decisions cannot be central pairs. Therefore
$$
\Pr(\text{agreement on a successful cut}\mid\text{responsive unique decision})
\le \frac{1/4+o(1)}{0.56}<0.45 .
$$
For the additional claim about arbitrary common records, the distribution on unique parity solutions is exactly the independently planted pair conditioned on distinct combined addresses and $D=0$, by counting each unique solution once. Equation (1) applies there. The measured score list can drop a small fixed tail because of the finite size bands. The $o(1)$ correlation assertion concerns the legitimate unique parity solutions before that truncation.

## 5. Re-entry for the two parity types

**Why the reconstruction example loses.** The split probability tends to $0.75$, violating the [dense split floor](PARITY_CONTINUUM.md#separating-two-kinds-of-frequent-split) at half a nat. This also applies to any selector of parts from the four classes, since on clouds meeting all anchors only the legitimate pairs can cover them. The two checks need distinct anchor sets, the gate is obligatory on the left, and no two other classes together contain all four anchors. In fact the dense gain bound below excludes every positive fixed price for these four classes. The selected-coverage statistic $2F-v$ at the demonstrated threshold is near $0.50$, below the necessary $0.71$. Also on splits the left and right role indicators are opposite with fair orientation. More directly, give each endpoint a three-valued record, its eligible role or neither. A whole input is itself eligible only with vanishing probability by the volume table, so the limiting record pairs are opposite roles with combined probability $0.75$ and two “neither” records otherwise. Their mutual information alone exceeds $0.219$ nats.

### Allow either type everywhere

Remove the anchors, gate and predetermined roles. Use the entire cloud for Section 1. Allow any split whose two nonempty parts independently pass **either** type, even the same type, and allow arbitrary W decisions. The selector knows all the point data and can vary with intensity. This second class has no requirement of different spatial supports. The following argument is uniform over its selectors.

On an even count $n$ with odd total tag, a same-type partition is impossible. Summing both checks counts every internal edge twice and gives $nt=0$ for the total tag. A mixed partition requires solving $Ax=b+d$. Since $A$ is symmetric and $A\mathbf1=\mathbf1$, its image contains equally many odd and even vectors. Indeed $\mathbf1^TA=\mathbf1^T$ shows the image contains an odd vector. Also $d$ is even. Conditional on an odd tag vector and the graph the solvability probability is still $2^{-D}$. This includes solutions giving an empty part, so it is an upper bound for a genuine split.

The Poisson probability of an even positive count tends to $1/2$ by the generating function at $-1$. Odd tag has conditional probability $1/2$. Collisions cost $o(1)$ and $n$ diverges in probability. Therefore
$$
\limsup_{\theta\to\infty}\sigma\le1-\tfrac14(1-c)=11/12<0.95 .
$$
This proves eventual strict victory of W at half a nat against every positive split probability in this class. The obstruction survives arbitrary reranking. The same argument works with other symmetric graph laws independent of the tags whenever the mean reciprocal kernel size on large even counts stays strictly below $0.8$ in the limit.

In fact define $B(s)=s\log(2s)+(1-s)\log(1-s)$. The earlier [dense estimates](PARITY_CONTINUUM.md#excluding-vanishing-split-rates) bound competitive split probabilities away from zero at any positive price and give $G\le\max(0,B(\sigma))+o(1)$. Since $B(0)=0$ and $B$ is convex, $B(s)/s$ is increasing. Thus any fixed price above
$$
B(11/12)/(11/12)=0.380235\ldots
$$
suffices. For the four anchored classes use $B(3/4)<0$ instead.

### A single fixed family at every intensity

There is a version in which the admissible parts do not depend on intensity. Give every point an infinite binary address, a fair tag and an independent integer resolution $R$ with $\Pr(R\ge j)=1/j$ for $j\ge1$. A uniform coordinate generates it by taking the integer part of its reciprocal. Each point has independent table bits indexed by finite binary strings. To evaluate an edge, each endpoint reads its own table at the first $R$ digits of the other address, using its own resolution. Add the two bits modulo two. This symmetric function is fixed once and for all, including for coincident prefixes. Its restriction to a part never needs the other points.

For the proof only, at count $n$ declare a point fine if $R\ge j_n=\lceil 4\log_2 n\rceil$. With high probability the $j_n$-prefixes are all distinct, the number $h$ of fine points diverges, and there is at least one other point. This follows from the pair collision bound and the binomial mean $n/j_n$ and variance at most that mean. Conditional on addresses, resolutions and **all** coarse table entries, the edges incident to fine points are independent fair bits. Each gets at least one independent unused bit. The coarse subgraph can be arbitrary.

We claim that even then $\mathbb E 2^{-D}\le 2/3+o(1)$. To see this, replace one fine standard basis vector by the all-ones vector $e$, using the basis in the order $e$, all coarse coordinate vectors, remaining fine coordinate vectors. The first row of the form is fixed by $Ae=e$. In the remaining principal submatrix, all off-diagonal entries touching the remaining fine vertices are independent uniform bits. Every diagonal there is also a fresh uniform bit, masked by the independent edge to the omitted fine vertex. The off-diagonal entries between coarse vertices are fixed.

Start from the principal block on $e$ and the coarse vectors, conditioning on this whole block. Add the remaining $h-1$ symmetric borders. The new column above the diagonal is fixed at one in the $e$ coordinate and otherwise uniform. Its restriction as a linear functional on the current kernel is uniform, because projection forgetting the $e$ coordinate is injective on that kernel. Indeed $e$ pairs to one with any coarse coordinate. The new diagonal is independent. Thus the nullity follows exactly the transition from Section 1, starting from an arbitrary initial value.

Use a common uniform draw for two nullities, placing decrease, stay and increase in that order. The upper endpoint of stay at $k$ equals the upper endpoint of decrease at $k+1$, both $1-2^{-k-1}$. The update is monotone in $k$. After $h-1$ steps the actual nullity therefore dominates the one started at zero, proving the claim since $2^{-D}$ decreases. This also proves the split ceiling for any tag-independent graph generated with a diverging set of such independent incident edges and at least one remaining vertex.

Admit all small parts of size at most 16 as well. This costs $o(1)$ extra opportunity. At count $n>32$ one side would have to pass a check on at least $n-16$ points. Conditional on the graph the tags are still iid fair bits, so the union bound gives
$$
2\sum_{j=0}^{16}\binom nj 2^{-(n-j)}=o(1).
$$

At half a nat the [truncated 16-cell witness](PARITY_REUSE.md#a-genuine-return-with-one-fixed-family) beats W at intensity one using only these small parts. The [unrestricted low-intensity result](PARITY_CONTINUUM.md#3-the-onset-of-splitting-at-a-higher-price) gives W through $0.32$. Thus for **one fixed family of eligible parts**, W wins at low intensity, loses in the middle and wins again eventually. The rule may choose any eligible pair using all point data and optimize anew at every intensity. This extension uses the nullity bound only. We make no claim that its planted local correlations satisfy Section 2.

## 6. What the counterexample leaves open

The local tests enforce consistency on internal edges. Two individually planted parts always supply one solution, but the existence of another solution depends on the kernel of the **combined** graph. The calculation in Section 2 makes this distinction precise even when each participant can inspect every location coordinate. The joint observer can recover the assignment on a unique solution while the two local observers share no further balanced bit on that branch.

The counterexample rules out deriving the proposed 63% reconstruction bound from the mass of responsive roots and the persistence of their response. It does not realize every necessary condition at once. In particular a winner needs a threshold with $2F-v>0.71$ and a very small endpoint information budget. The proof of the responsive population used those stronger inputs in only one direction.

A sharper next question is about **the number of alternative assignments in the absence of a local record**. For the mixed parity system the expected number is one, yet uniqueness has probability only $0.4194\ldots$. For fresh independent candidate hits of mean one, uniqueness would be $1/e$. Some suppression is therefore possible without local coordination. Can the gap between the first moment and unique coverage be made small enough to pass $2F-v>0.71$ while also keeping $I(E;F)<0.219$? A bound of that form could prove return without requiring either participant to reconstruct the joint variable.

[Multiplicity and rare clouds](PARITY_MULTIPLICITY.md) derives a four-fragment identity and a price bound. A dense competitor needs lists of at least five hits even under local filtering. A separate construction tests how rare inputs can dominate the count.

### Reproduction and proof scope

~~~sh
lake build Rati examples
python3 -B examples/parity_reconstruction.py
python3 -B examples/parity_latent.py
python3 -B examples/parity_recursion.py
~~~

[Reconstruction.lean](../Rati/Condensation/Reconstruction.lean) proves the binary reduction, kernel translation and uniqueness, cancellation of internal edges, same-type exclusion, the monotone coupling of nullities, the quadratic plane test and scalar estimates for spectral averaging, responsive mass and re-entry. [The verifier](../examples/parity_reconstruction.py) independently enumerates all symmetric interaction graphs through six points, checks their solution counts against the bordering recurrence and the fixed coarse graph bound, verifies a six-point Fourier projection and bounds the constants. The random matrix limit, invariant Fourier averaging, four-copy argument, continuum construction, score comparison and asymptotic applications are mathematical proofs outside Lean.
