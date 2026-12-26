# How many alternative decompositions must a dense winner have?

**At least five at once on some inputs, with a quantitative bound on how they overlap.** This applies to every putative dense competitor at half a nat. It needs no hypothesis about locally accessible concepts.

There is a tension between the two sampling experiments. The [earlier rank calculation](PARITY_LATENT.md#3-a-fixed-threshold-with-many-responsive-decisions) requires a score threshold with a unique selected decomposition on over 71% of inputs. The new calculation forces a large number of competing pairs of decompositions when we integrate over thresholds. These collisions must survive removing any 1% of the records obtainable by splitting a single part into random halves.

**Re-entry follows for rules with controlled multiplicity. Unrestricted re-entry remains open.** A second result explains the gap. A fixed family with asymptotically no locally readable balanced bit on its unique solutions has enormous collision counts on exponentially rare inputs. Removing rare local records does not fix this. The family still loses, by a separate coverage argument.

## 1. Measure choices by the scores they compete for

Use the [dense model](PARITY_DENSE.md#1-an-information-budget-and-a-product-score) at intensity $\theta\ge4\cdot10^{12}$. Suppose a deterministic rule with positive split probability $\sigma$ ties or beats whole-word selection W at price $1/2$. The input is a Poisson cloud of uniform points with law $\Pi$ on the unit interval. The selected unordered decomposition gets a fair orientation, with law $P$, marginal $q$, and product law $Q=q\otimes q$. Write $V=e^\theta$, $X=2\,dq/d\Pi$ and
$$
s(e)=X(e)/\sqrt{2V},\qquad Z(e,f)=s(e)s(f).
$$
Use the [central class](PARITY_INVERSE.md#1-a-balanced-class-from-the-information-budget) $C$ from the information budget. Its parts have count $\theta/2\pm40000\sqrt\theta$ and log density $\theta/2\pm120000$ or tighter. Put $b=P(C,C)>0.95$, $c=q(C)\le b+10^{-4}$. We consider all unordered decompositions into two central parts. Their counting measure averaged over inputs is $\nu$, using fair orientation where needed. On this class $Z\,d\nu=dQ$.

For a cloud $D$ let $N_t$ count the candidates scoring above $t>0$, and let $B_t$ indicate that the actual decision is one of them. Write $v(t)=\mathbb E N_t$ and $F(t)=\mathbb E B_t$. All threshold integrals below run from zero to infinity with respect to $dt$.

| Quantity | Formula | Meaning |
|---|---|---|
| $R$ | $\int\mathbb E(N_t-B_t)\,dt$ | Total score on unselected central candidates |
| $C_2$ | $\int\mathbb E[N_t(N_t-1)]\,dt$ | Ordered pairs of distinct hits, weighted by the smaller score |
| $C_3$ | $\int\mathbb E[N_t(N_t-1)(N_t-2)]\,dt$ | Ordered triples of distinct hits, weighted by the smallest score |

For $C_2^{\rm bal}$ count only pairs whose two partitions cut **each of their four parts** into fragments within $3\sqrt{k}$ of half its size $k$. A local record is one part and an unordered division of it into two fragments. Its reference law $\mu$ draws the part from $q$, restricted to $C$ without renormalizing, then colors each point independently with a fair bit and forgets the order of the colors.

Every such competitor must satisfy both inequalities
$$
\boxed{C_2^{\rm bal}>4.45 R+0.006,\qquad C_3>2.5 C_2.}
$$
The second ratio has an operational meaning. Sample a cloud and two different hits together, weighting the cloud by the number of ordered pairs of hits and integrating over thresholds. There must be **more than 2.5 additional hits on average**. This expectation is biased toward crowded lists.

More precisely, remove any measurable set of local records of $\mu$-mass $p$. Let $L_5$ count the surviving balanced ordered pairs integrated as above, on lists with $N_t\ge5$. Require all four records to survive, and measure list size before deletion. Then
$$
\boxed{L_5>0.083-4p.}
$$
The number $0.083$ is an integrated pair count. Interpreting it as the probability of a crowded cloud would give a false conclusion.

## 2. A four-fragment identity

This is the part of the argument that works for **arbitrary nonnegative product scores**. We use the bounded central band to avoid integrability issues. Let $\kappa(a,b)\in[0,1]$ be a symmetric acceptance weight on a divided part. Set it to zero on an empty fragment or a noncentral union. Let $\bar\kappa(e)$ be its mean on a fair random division of $e$.

In $C_2(\kappa)$ weight each ordered pair of hits by all four acceptance factors multiplied together. In $v_\kappa(t)$ give each candidate $(e,f)$ weight $\bar\kappa(e)\bar\kappa(f)$. Then
$$
\boxed{C_2(\kappa)\ \ge\ \int v_\kappa(t)^2\,dt.} \tag{1}
$$
In particular the right hand side compares genuine crossing collisions to **two independent inputs**. Only the left side requires the same cloud. The proof gives two explicit nonnegative remainders.

### Cut the input into quarters

Write $a,b',c',d$ for iid Poisson fragments of intensity $\theta/4$, and $ab'$ for disjoint union. For any two such fragments put
$$
w_{ij}=2^{|i|+|j|}\kappa(i,j)/\sqrt2,\qquad x_{ij}=s(ij)
$$
with score zero on a zero weight. Let $(w,x)$ be the resulting single-edge law. Use independent copies $(w',x')$ when indicated. The Poisson coloring formula gives
$$
v_\kappa(t)=\mathbb E[ww'1_{\{xx'>t\}}],
$$
$$
C_2(\kappa)=\mathbb E\left[
w_{ab'}w_{b'd}w_{ac'}w_{c'd}\,
\min(x_{ab'}x_{c'd},x_{ac'}x_{b'd})
\right].
$$
Indeed a pair of ordered bipartitions gives the four intersection cells. A uniform four-coloring has probability $4^{-|D|}$ per assignment. Each unordered pair of partitions has four orientations, so the conversion factor is $4^{|D|}/4$, exactly the product of the weights. Empty-cell exclusion removes coincidences. For one partition, color in two stages, first the two sides and then their internal divisions. The second stage is already averaged in $\bar\kappa$, giving $2^{|D|}/2$. Finally the length of the common threshold interval is the smaller of two scores.

### Two squares

For positive $y,y'$ use the overlap kernel
$$
\min(xy',yx')=\int y\,1_{\{x>ty\}}\ y'\,1_{\{x'>ty'\}}\,dt .
$$
When a denominator would vanish use zero for the corresponding function. The identity is still exact. With $\|\cdot\|$ the ordinary $L^2(dt)$ norm define
$$
\begin{aligned}
H_{ad}(t)&=\mathbb E_{b'}[w_{ab'}w_{b'd}\,x_{b'd}\,1_{\{x_{ab'}>t x_{b'd}\}}],\\
H_0(t)&=\mathbb E[ww'x'1_{\{x>tx'\}}],\\
U_{b'}(t)&=\mathbb E_{a,(w,x)}[w_{ab'}w\,1_{\{x_{ab'}x>t\}}].
\end{aligned}
$$
The extra single edge in the last line is independent. Expanding the squares gives
$$
\begin{aligned}
\mathbb E\|H_{ad}\|^2&=C_2(\kappa),&
\|H_0\|^2&=\|v_\kappa\|^2,\\
\mathbb E\langle H_{ad},H_0\rangle&=\mathbb E\|U_{b'}\|^2,&
\mathbb E U_{b'}&=v_\kappa .
\end{aligned}
$$
For the mixed inner product the minimum is between $x_{ab'}x'$ and $x_{b'd}x$. Conditional on $b'$ these are independent identically distributed products with the corresponding weights. This is where symmetry of the fragment kernel matters. Hence
$$
C_2(\kappa)=\|v_\kappa\|^2+
2\mathbb E\|U_{b'}-v_\kappa\|^2+
\mathbb E\|H_{ad}-H_0\|^2 . \tag{2}
$$

The first extra term measures how much knowing one fragment changes the candidate profile after independent completion. The second measures variation in comparisons between two continuations through a shared fragment. Even if both variations vanish, the first term survives. The argument uses integration over score thresholds. It gives no pointwise comparison at a prescribed threshold.

## 3. Translate multiplicity into the price of a decision

Put $\delta=\int_C(1-\bar\kappa)\,dq$. By $Z\,d\nu=dQ$, the integrated lost volume is $c^2-(c-\delta)^2\le2\delta$. Since $F\le\min(1,v)$ and $v_\kappa\le v$, we have $F^2\le v_\kappa^2+2(v-v_\kappa)$. Therefore
$$
\int F^2\le C_2(\kappa)+4\delta. \tag{3}
$$
To keep only balanced divisions, the fair binomial tail gives $\delta\le2e^{-18}$ by the [exponential moment bound](PARITY_RECURSION.md#3-the-recursive-construction). These divisions are nontrivial throughout the central size range. An additional removal of mass $p$ costs at most another $p$ in $\delta$.

On the selected central event of mass $b$, let $z^*(r)$ be the decreasing score rearrangement, with ties filling intervals of rank. Its two layer identities are
$$
\int_0^b z^*(r)\,dr=c^2-R,\qquad
\int_0^b 2r z^*(r)\,dr=\int F^2.
$$
The second follows by integrating $2r$ from zero to $F(t)$ before integrating in $t$. For any $m\ge2$ set
$$
J_m(b)=\int_0^b\log(1+2r/m)\,dr,\qquad
J_m(1)=(1+m/2)\log(1+2/m)-1 .
$$
Apply $\log u\le u-1$ to $z^*(r)(1+2r/m)$. The selected log-score integral $S$ satisfies
$$
S+J_m(b)\le c^2-b-R+\frac1m\int F^2. \tag{4}
$$

To check the constants, use the [central accounting](PARITY_INVERSE.md#charging-for-the-other-pairs) before bounding $S$. Write $a$ for the mass of opposite noncentral signs and $d=1-a-b\le10^{-4}$ for the irregular mass. With $g(x)=x\log x$, $g(0)=0$, and $G=I_W-I(E;F)$, that bound reads
$$
G\le\log2+S+g(a)-a\log2+2d+d\log(1/d).
$$
Use $c^2-b\le d$ and $g(a)\le g(1-b)+d\log(1/d)$. All errors together are at most $0.0024$. Since $1-b\le0.05$, $g(1-b)\le-(1-b)$ absorbs the missing rank integral $J_m(1)-J_m(b)\le1-b$. Combining (3) and (4) gives a direct value bound
$$
G\le b\log2-J_m(1)+0.0024+
\frac{C_2(\kappa)+4\delta}{m}-R . \tag{5}
$$
For a competitor $G\ge\sigma/2\ge b/2$. Thus
$$
C_2(\kappa)-m R\ge m\left[J_m(1)-(\log2-1/2)-0.0024\right]-4\delta. \tag{6}
$$

| $m$ | $J_m(1)$ rounded | Lower bound for $C_2^{\rm bal}-mR$ |
|---:|---:|---:|
| 4 | 0.216395 | $>0.083$ |
| 4.45 | 0.197043 | $>0.006$ |

For $N_t\le4$, all ordered pairs together number $N_t(N_t-1)\le4(N_t-B_t)$. The first row with deletions therefore proves $L_5>0.083-4p$. The second row and $C_2\ge C_2^{\rm bal}$ imply the triple bound using the pointwise integer inequality
$$
N_t(N_t-1)(N_t-2)\ge 7N_t(N_t-1)-20(N_t-B_t).
$$
For a nonempty list and $B_t=1$ the slack is $(N_t-1)(N_t-4)(N_t-5)\ge0$. A missed decision only increases it.

**Return criteria.** At half a nat a rule fails whenever its central lists have $C_3\le2.5 C_2$, or when a local deletion of mass at most $0.01$ leaves integrated balanced pair count at most $0.043$ on lists of at least five. Either test suffices separately. For a class of rules apply the test to every possible competitor with the central bands supplied by the inverse theorem, or uniformly over the allowed bands. A geometric or algorithmic restriction that bounds every central list by four suffices immediately. The location of the last transition is still unknown.

## 4. The four records can be kept individually typical

There is a useful way to avoid counting a single exceptional endpoint over and over. Let $\Gamma$ be the measure of the balanced ordered pairs counted by $L_5$ before deletions, including the threshold, with their four local records. Randomize the orientations so that its four record marginals are identical. It is finite at each fixed intensity. The central count and score bounds suffice.

**There is a submeasure of $\Gamma$ of mass greater than $0.0166$ whose four record marginals are each dominated by $\mu$.** In particular after normalizing it, no single record event can be inflated by a factor of 61 or more.

To prove it, take a maximal submeasure $\eta\le\Gamma$ with its *average* record marginal dominated by $\mu$. For existence, start at zero and repeatedly add an admissible increment of at least half the supremum possible remaining increment. Pass to the increasing limit. A positive admissible increment at the limit would have been possible at each earlier step, contradicting finite mass. Average over exchanging the partitions and their orientations to make the marginals equal. This preserves maximality by mass if one works with symmetric increments throughout. Equivalently, a symmetric candidate for an increment can be obtained by averaging any admissible one, so the construction can be run in the symmetric class.

Let $A$ be the set where the density of the average marginal with respect to $\mu$ equals one. Its mass is at most $\|\eta\|$. Every record marginal of $\Gamma$ is absolutely continuous with respect to $\mu$. Indeed the endpoint is central with positive marginal density relative to $\Pi$, and every division of a finite endpoint has positive fair-coloring probability. More explicitly, a $\mu$-null set forbids no divisions of almost every central endpoint, and the expected number of candidates seeing a remaining exceptional endpoint is zero by the product formula for $\nu$.

The residual $\Gamma-\eta$ must see $A$ on at least one record almost everywhere. Otherwise restrict to tuples on which each record has slack at least $1/j$ and residual marginal density at most $j$ for some common finite $j$. A positive restriction would admit a further increment after multiplying by $1/j^2$. Thus deleting $A$ leaves mass at most $\|\eta\|$. Section 3 gives
$$
\|\eta\|>0.083-4\mu(A)\ge0.083-4\|\eta\|.
$$

This is a coupling of **four individually controlled records**. Their joint law can still concentrate on rare relations. The next example shows why this distinction is essential.

## 5. A fixed family with rare clouds of enormous multiplicity

We construct an example in the same Poisson space. The typical list has a simple limiting distribution. Its second moment behaves very differently. On unique solutions, bounded local tests on the two parts have vanishing correlation. The rare collision mechanism needs no shared cause for those decisions.

### One independent tag for each size

For each $k\ge1$, give every location an independent uniform $k$-bit vector $T_k$, using disjoint subsequences of its binary digits. An endpoint $e$ of size $k$ is eligible if
$$
\bigoplus_{x\in e}T_k(x)=0 .
$$
The family is fixed for all intensities. Call a nontrivial unordered decomposition with two eligible sides a raw hit. The rule selects the split if there is **exactly one** raw hit and uses W otherwise. Write $M$ for the number of raw hits.

At fixed count $n$, each candidate hits with probability $2^{-n}$, so $\mathbb E M=1/2-2^{-n}$ for $n\ge1$. For each $k<n/2$ group the candidates of sizes $k,n-k$ together. Different groups use independent tag coordinates. Within a group, distinct candidates hit pairwise independently. For each side their subset indicators are distinct nonzero binary vectors and hence linearly independent. The two sides use different tag lengths.

The group means $\lambda_k=\binom nk 2^{-n}$ have maximum $O(1/\sqrt n)$ and sum tending to $1/2$. By pairwise independence, the probability of a multiple hit within any group is at most $\sum_k\lambda_k^2/2=o(1)$. Replacing each group by its presence bit changes the expected count by at most $\sum_k\lambda_k^2$. The product generating function for the independent bits tends to $\exp((z-1)/2)$ for $0\le z\le1$, by expanding the logarithm. The equal-size group at even counts has mean $O(1/\sqrt n)$, so it does not affect the limiting distribution. Thus
$$
M\ \Rightarrow\ \operatorname{Poisson}(1/2),\quad
\sigma\longrightarrow e^{-1/2}/2,\quad
\Pr(M>0)\longrightarrow 1-e^{-1/2}.
$$
These limits persist under the Poisson count since it diverges in probability.

### Local tests and the actual scores

Let $\rho$ be the normalized restriction of $\Pi$ to nonempty eligible parts. Its normalizing probability is $V^{-1/2}-V^{-1}$. Under $\rho$ draw a Poisson count of mean $\theta/2$ conditioned positive, then condition only the tag of that size to sum to zero. Consider independent draws $E_i$ from $\rho$ and a fixed simple graph of unions $E_i\cup E_j$. On each edge the original pair is planted. Denote the event that it has no other hit by $H_{ij}=1$. We claim
$$
\mathbb E\prod_{ij\text{ edge}} H_{ij}\longrightarrow h^{\#\text{edges}},\qquad h=e^{-1/2}. \tag{7}
$$

Here are details since the tests can read all digits. With probability tending to one, the planted sizes are distinct and all are $\theta/2+o(\theta)$, by the maximal Poisson atom bound and concentration. Condition on such sizes. On each union delete two kinds of alternatives.

* sizes involving any planted size, and the equal-size group,
* partitions with a part lying wholly inside one root.

Every nonoriginal candidate still has hit probability $2^{-n}$ on its $n$-point union. At a constrained tag length a nonoriginal subset gives a nonzero linear test modulo the single planted relation of that length. Equality with the planted subset on this union would give the original pair. The equal-size case uses two disjoint subsets and neither root on that union has the equal size. Other planted roots are disjoint from this union. Thus the first deletion costs $O(1/\sqrt n)$ per union and the second costs at most $(2^{|E_i|}+2^{|E_j|})2^{-n}$.

Each remaining group again has asymptotically negligible mean. Two groups sharing a length have pairwise independent individual candidate hits, since subsets spanning two roots cannot be identical on different unions. Groups using disjoint lengths are independent as collections. The dependency graph of groups has bounded degree, since a given length occurs at most once on each union. For a short proof of joint absence, replace the group absence indicators successively by their means. At each replacement remove the neighboring factors temporarily. The remaining product is independent of the replaced factor. Restoring neighbors costs at most the sum over neighbors of joint presence plus the product of presence probabilities, bounded by twice the sum of the products of group means. The total tends to zero by bounded degree and vanishing largest mean. The independent product now gives (7).

Use (7) on all subgraphs of a four-cycle. The expectation of the product of four centered factors $H_{ij}-h$ tends to zero by expansion. The [two Cauchy–Schwarz argument](PARITY_RECONSTRUCTION.md#2-what-a-local-observer-can-learn) then gives
$$
\sup_{|f|,|g|\le1}\left|\mathbb E_{\rho^2}f(E)g(F)(H_{12}-h)\right|\to0 .
$$
On split trials $P$ is exactly the planted product conditioned on $H_{12}=1$, by the Poisson decomposition formula. Consequently no additional balanced shared bit can be recovered locally with high agreement on those trials. This statement allows intensity-dependent tests and conditions on the public randomness. It concerns typical selected splits, without claiming any independence on the exceptional collision clouds.

Taking $g=1$ and the sign of the conditional error for $f$ shows $\mathbb E[H_{12}\mid E]\to h$ in $L^1(\rho)$. The [endpoint formula](PARITY_CONTINUUM.md#1-a-formulation-in-terms-of-which-configurations-get-reused) gives
$$
X(e)/\sqrt V=C(e)/\sqrt V+(1-V^{-1/2})\,\mathbb E_\rho H(e,F)
$$
on eligible labels, with $C$ the whole-decision indicator. Therefore $X/\sqrt V\to h$ in $\rho$-probability and is bounded by one there. Outside eligibility nonempty labels have $X\le1$. Use the central bands with size radius $20000\sqrt\theta$ and log radius $60000$ for this example. Ineligible labels cannot be central at large intensity. A $\rho$-typical part has $X/\sqrt V>1/2$, and its probability of missing the size band is below $10^{-8}$ eventually by the variance bound. In particular four such eligible, central endpoints pass all thresholds $0<t<1/8$ on their two candidate pairs.

### Where the moment goes

On a cloud of size $2k$, a necessary condition for an equal-size hit is that the total $k$-bit tag vanishes. This event has probability $2^{-k}$. Conditional on it, the $B_k=\binom{2k}k/2$ unordered assignments give pairwise independent hit tests with probability $2^{-k}$ each. Indeed two different assignments give independent equations modulo the all-ones row, since they are neither equal nor complements. Thus the equal-size count has conditional mean $B_k2^{-k}$ and conditional variance at most that mean. Unconditionally its ordered second factorial moment is
$$
B_k(B_k-1)2^{-3k}\asymp 2^k/k .
$$
The contribution to the first moment is only $B_k2^{-2k}=O(1/\sqrt k)$.

**Even after any 1% local deletion, $L_5\to\infty$ for the actual scores.** To check this assertion sample an ordered pair of distinct equal-size assignments uniformly conditional on both hitting. All pairs have the same hit probability. For each of the four sides the endpoint has its planted law at size $k$. Given the tags on that side summing to zero, the remaining two equations impose two independent constraints on its complement because the other assignment crosses it. This leaves the endpoint law unchanged. Conditional on the assignments, each endpoint's fragment division is a fixed division of exchangeable points.

The intersection size of the two random $k$-sides has probabilities $\binom kj^2/\binom{2k}k$, with $j=0,k$ excluded and renormalized. Relative to a fair division of $k$ points the ratio is at most
$$
\frac{2^k\binom k{\lfloor k/2\rfloor}}{\binom{2k}k-2}<2
$$
for large $k$, by the central binomial asymptotic. This also holds for unordered divisions by symmetry. Thus each record law is dominated by twice the planted law at that size followed by a fair division.

Under $\rho$, the marginal $q$ on eligible parts has density $(1-V^{-1/2})X/(2\sqrt V)$, tending in $L^1$ to $h/2>0.30$. A deletion of central $\mu$-mass at most $0.01$ therefore costs at most $0.01/(h/2)+o(1)$ under planted fair divisions. Average first over $k$ from the planted count law. Adding the size, density and balance failures above and using a union bound over four records, the surviving probability exceeds $0.70$ eventually. Hence there is a $k$ within $4\sqrt\theta$ of $\theta/2$ with surviving probability at least $1/2$, by Chebyshev. The Poisson input probability of $2k$ is at least a positive constant times $\theta^{-1/2}$ uniformly in that window by Stirling's formula. At that count alone the exponential second moment above, multiplied by the survival fraction and by the threshold length $1/8$, diverges even after multiplying by this count probability. Lists of size below five account for at most 12 ordered pairs at any threshold. This proves the assertion uniformly in the local deletion.

### What if we remove the exceptional whole clouds?

Delete the even positive counts with zero total tag at half the count. The probability is at most $\mathbb E 2^{-|D|/2}=\exp(-(1-1/\sqrt2)\theta)$. On what remains, all hits have unequal sizes. Their raw count $M'$ has conditional second factorial moment at most $1/4$ by pairwise independence. Scores in the central list are at most $1/2$, so the remaining $C_2$ is at most $1/8$.

The remaining $R$ is larger than $0.035$ eventually. Under $\rho^2$ both parts meet the central bands with probability above $1-10^{-7}$ eventually, counting the two size tails and the vanishing log-density error. The unselected probability tends to $1-h$. Integrating their product score against the candidate measure thus gives limiting inferior at least $h^2(1-h-10^{-7})/4>0.035$. Deleting the exceptional clouds costs $o(1)$ here. Equal sizes have vanishing first moment, and $M'$ has bounded second moment so Cauchy–Schwarz applies. Consequently **$C_2-4R$ becomes negative** on the remaining clouds. This illustrates the sensitivity of the moment test. The example is not competitive, so the original positive lower bound was never required of it.

### Re-entry for every selector in this family

The probability of any opportunity tends to $1-e^{-1/2}<1/2$. This is independent of the selector. The [dense gain and rare-split bounds](PARITY_CONTINUUM.md#excluding-vanishing-split-rates) now prove eventual strict victory of W at every fixed positive price. Along a competitive subsequence the split rate must stay positive, but $s\log(2s)+(1-s)\log(1-s)<0$ for $0<s\le1/2$, forcing gain at most $o(1)$.

One can also admit every part of size at most 16. At counts $n>32$ the extra opportunity is at most $\sum_{j=0}^{16}\binom nj 2^{-(n-j)}=o(1)$, since the complement of a small part must still be eligible. This fixed extension admits the [middle witness at intensity one](PARITY_REUSE.md#a-genuine-return-with-one-fixed-family), so it exhibits genuine re-entry at half a nat. The correlation and moment calculations used the original unique-split rule.

## 6. A precise remaining test

For an integer $n$ define $B(n)=(n-1)_+\min(n,4)$, and put $C_{\rm cap}=\int\mathbb E B(N_t)\,dt$. This counts all ordered competing pairs up to four hits. Thereafter each extra hit adds only four. In particular $C_{\rm cap}\le4R$. The rank part of (6), **before** using any four-cycle estimate, gives
$$
\int F(t)^2\,dt-C_{\rm cap}>0.083
\quad\text{for any dense competitor.} \tag{8}
$$
In contrast, the full pair count dominates $\int F^2$ up to the negligible balancing error. The outstanding problem is whether a score law with the required coverage, interleaving and small endpoint dependence can sustain the deficit (8). Proving the reverse weak inequality even with an additive allowance of $0.083$ in that class would force return. A cap is especially relevant when raw moments diverge. It controls the contribution of a set of lists by the score wasted there, so arbitrarily many almost weightless competitors cannot by themselves settle the test.

**The example passes the proposed lower bound despite its extreme tail.** Put $z=h^2/2$. The actual scores on planted pairs converge to $z$ in probability and are bounded by $1/2$. Thus $\limsup\int F^2\le(h/2)^2 z$, since $F\le\sigma$ and $\int F$ is at most the expected selected score on splits. Meanwhile $\Pr(M=2)\to h/8$. The expected number of raw hits failing centrality or scoring below $0.95z$ is eventually below $10^{-4}$ by the planted product formula and the size bound. Hence
$$
\liminf C_{\rm cap}\ \ge\ 2(0.95z)(h/8-10^{-4})>(h/2)^2 z .
$$
The two-hit trials alone suffice here. This calculation survives deleting any vanishing-probability set of whole clouds. It explains why the ordinary lists are worth studying even when a very small set of clouds dominates the second moment.

**Relation to local concepts.** The four-fragment calculation requires no local decoder. Its variance terms measure prediction from fragments and from shared continuations. The packing result prevents hiding all the excess on a rare set recognizable from one divided part. The example concentrates collisions on a relation between the parts. Testing equality of their sizes requires both sizes. We have not established that absence of a locally accessible concept forces the capped lower bound.

### Reproduction and proof scope

~~~sh
lake build Rati examples
python3 -B examples/parity_multiplicity.py
python3 -B examples/parity_reconstruction.py
python3 -B examples/parity_latent.py
~~~

[Multiplicity.lean](../Rati/Condensation/Multiplicity.lean) proves positivity of both minimum kernels, the finite four-cycle inequality from the two-edge moment identity, the rank and deletion inequalities, the factorial estimates, and scalar consequences for packing and the cap. In the finite formulation the labels index scores, the array $r$ counts two adjacent edges at fixed exterior fragments, $u$ gives single-edge masses and $d$ gives centered degrees at the middle fragment. The moment hypothesis follows by averaging the two exterior fragments independently. The [verifier](../examples/parity_multiplicity.py) tests the two-square identity with exact fractions, enumerates small tag systems and encloses the numerical bounds. The continuous lifting, rearrangement, maximal submeasure construction, asymptotic example and re-entry applications are mathematical proofs outside Lean.
