# Critical prices and fixed points for shared concepts

**When does a second level of grouping matter?** At fixed positive noise, a large optimal bundle has a simple leading structure. Either the whole word moves together or a nearly balanced partition describes almost every trial. Yet a second decision inside one half, used exponentially rarely, can decide which of those structures wins. The smaller scale survives in the cost comparison even as it disappears from typical observations.

There is a different limit if the expected number of disagreements stays finite. The source then has a nondegenerate Poisson fixed point under pooling and thinning. The corresponding independent routing fixed point is strictly suboptimal. A fixed point of the source law and a fixed point of optimized behavior are distinct questions.

## Results and scope

Continue the [large-bundle model](PARITY_SCALE.md). The disagreement mask $D$ has $m$ independent Bernoulli-$p$ entries with $0<p<1/2$. The joint encoder respects reader exchange, simultaneous translations of both inputs and the output, and preserves agreements. No blocks are prescribed. Its two errors $E,F$ are exchangeable disjoint subsets of $D$ with union $D$. Given a nonempty $D$, a vertex chooses an unordered split and flips a fair coin for its orientation. All randomized rules are mixtures of vertices. The loss in this note is **exact-word failure**, with the best predictor,
$$
J_\lambda=H(E)+\lambda R,\qquad R=1-\max_e\Pr(E=e),\qquad \lambda\ge0.
$$
Both terms are concave in the error law. It suffices to minimize over vertices. The price is in nats per failed word. Write $L=\log 2$, $r=1-p$, $t=p/r$ and $\pi(d)=r^m t^{|d|}$.

Let W choose one reader for the entire word. It alone minimizes failure among vertices. Its success probability is $(1+r^m)/2$. A nonzero correction succeeds with probability at most $p/2$ since at least one specified coordinate must be wrong. Let $\lambda_m^*$ be the smallest nonnegative price at which W wins. Equivalently it is the positive part of the largest ratio
$$
\frac{H_W-H_V}{R_V-R_W}
$$
over other vertices $V$. This definition includes ties and makes W optimal at every higher price.

| Regime | Critical behavior |
|---|---|
| Fixed $p$, $m\to\infty$ | $\lambda_m^*=\Theta_p(r^{m/2})$. Below the switch, all winning vertices are within $O_p(r^{m/2})$ disagreement probability of a fixed cut with side sizes $m/2+O_p(1)$. At the switch this applies to every winner other than W. |
| Even lengths, fixed $p$ | The normalized price tends to $2+2D(1,1)>2$ with the series in Section 3. Fixed cuts alone give $2L$, splitting into quarters gives $2$. Section 3 also gives the odd-length constant. |
| $\theta=-m\log(1-p)\to0$, $m\to\infty$ | $\lambda_m^*=1-L+\theta/2+O(\theta^2+\theta/m)$. Below the critical window almost all double disagreements split, which no fixed partition achieves. |
| $\theta$ fixed, $m\to\infty$ | The renormalized optimum and switch price converge to those of a continuum Poisson problem. Evaluating the general limit remains open. |

Here subscripts on asymptotic notation indicate dependence on the fixed parameter $p$, not convergence in probability. These are mathematical arguments. [Critical.lean](../Rati/Condensation/Critical.lean) checks fixed points and attraction of transforms, logarithmic bounds for the sparse theorem and a scalar estimate used in the stability proof. The full stability, asymptotic and sparse applications remain outside Lean.

## 1. Why the second level matters

A fixed cut into parts of sizes $j,m-j$ sends one part to each reader, reversing both assignments on a fair coin. Put $a=r^j$, $b=r^{m-j}$ and $w=a+b$. Only the empty error leaves the coin ambiguous. Directly,
$$
H_{\rm cut}=\tfrac12 mh(p)+L-\tfrac12 w h(a/w),\qquad
R_{\rm cut}=1-w/2 .
$$
The whole-word rule is the cut with one empty side. The balanced even cut has an entropy advantage over W of $L r^{m/2}+o(r^{m/2})$ at extra risk $1/2+o(1)$.

Among fixed cuts, the normalized entropy saving is largest at balance. Write $a=s e^u,b=s e^{-u}$ with $s=r^{m/2}$. The saving relative to $\tfrac12 mh(p)+L$ divided by $s$ is
$$
f(u)=\cosh(u)\log(2\cosh u)-u\sinh u .
$$
It is even and strictly decreases for $u>0$. Indeed the sign of $f'$ is the sign of $\log(2\cosh u)-u\coth u$. This last expression increases to zero since its derivative is $(u-\tanh u)/\sinh^2 u$. Also $f(u)\to0$. A nonempty cut has excess risk $(1-a)(1-b)/2\ge p^2/2$. Thus cuts with diverging imbalance contribute vanishing normalized switch prices, and those with bounded imbalance have limiting risk gap $1/2$. This proves the $2L$ fixed-cut benchmark along even lengths.

### A rule that beats every fixed cut

For $4\mid m$ first split the word into halves. When both halves have disagreements, use the balanced cut. When only one does, **split that half again into quarters** and take one quarter from each reader. Put $v=r^{m/4}$ so $s=v^2$. Use endpoint masses $M(e)=2\Pr(E=e)$, which sum to two.

* The empty mass becomes $z=2s^2+4v^3(1-v)$.
* For a nonempty error inside one half the fixed-cut mass was $s t^{|e|}$. If the error touches both quarters of that half, multiply this mass by $1-s$. If it touches only one quarter, multiply by $1-s+v$.

Let $g(x)=x\log x$. Terms proportional to $|e|$ cancel because every rule has the same mean number of errors. Hence
$$
H_{\rm cut}-H_{\rm two}=
\tfrac12[z\log(z/s)-2sL]+(1-v)^2 g(1-s)+2v(1-v)g(1-s+v)
=(1-L)s+o(s).
$$
The maximum atom is $O(s)$, so the risk still tends to one. In fact a singleton can become more probable than the empty word under this rule. The whole-word crossing is $(2+o(1))s$.

**Consequently every fixed cut loses** for all sufficiently large multiples of four at $\lambda=c s$ with $0\le c<2$. For $2L<c<2$, W even beats every nontrivial fixed cut while the two-level rule beats W. This proves a window where adaptivity is necessary. It does not prove the two-level witness is optimal.

[parity_critical.py](../examples/parity_critical.py) compares all fixed cuts against that witness and Section 3's priority rule using rational masses, outward log bounds and the optimal word predictor. Examples of the crossing with W divided by $s$ are

| Flip rate | Bits | Best fixed cut | Quarters | Priority |
|---:|---:|---:|---:|---:|
| 10% | 128 | 1.37245 | 1.64013 | 2.28883 |
| 25% | 128 | 1.38629 | 1.99666 | 2.36604 |
| 40% | 128 | 1.38629 | 1.999995 | 2.32624 |

The rare branch is entered with probability $2s(1-s)$. Its informational effect is on the same scale as the competition between the leading rules.

## 2. Bounding the price for unrestricted rules

Here is a stability proof for the upper bound. It is important to keep the entropy of labels that are **retained** when a split is changed. Looking only at the newly created labels would miss a term of the same order as the answer.

### First locate a cut

Consider any sequence of non-W winning vertices as $m\to\infty$, including possible ties with W. In particular $H(E)\le H_W$. In this proof "exponentially small" allows constants depending on $p$ and a decrease in the positive exponent at successive steps.

Use the [overlap graph](PARITY_SCALE.md#why-a-second-half-bit-is-necessary) with $P$ the law of $(E,F)$, $q$ the common marginal and $Q=q\otimes q$. If $G$ is its edge event, then $P(G)=1-O(\exp(-cm))$, its triangle probability is exponentially small and $Q(G)\le1/2+O(\exp(-cm))$. Also
$$
D_{\rm KL}(P\|Q)=2H(E)-mh(p)-H(E\mid D)\le (1+r^m)L.
$$
By the binary event bound in the earlier proof, $Q(G)=1/2+O(\exp(-c'm))$. The KL chain rule on the event and its complement then leaves only exponentially small conditional divergence on $G$. Thus $P$ is exponentially close in total variation to $Q$ conditioned on $G$ by Pinsker's inequality.

Write $d(x)$ for weighted degree. The triangle bound $\tau\ge2\mathbb E_q d^2-\mathbb E_q d$ implies $\mathbb E_q(d-1/2)^2$ is exponentially small. Pick a vertex whose degree is exponentially close to $1/2$ and whose neighborhood has exponentially little internal edge mass. Such a vertex exists by averaging the sum of the squared degree deviation and the triangle probability through that vertex. Its neighborhood and complement each have mass exponentially close to half. Integrating degree on the neighborhood gives $1/4$ up to exponentially small error by Cauchy–Schwarz. Almost all that mass crosses the partition. Thus $G$ differs from the complete bipartite graph by exponentially little product mass.

It follows that $P$ is exponentially close to a product of the two normalized side laws in random order. For any coordinate let $\alpha,\beta$ be its inclusion probabilities under these side laws. Disjointness gives $\alpha\beta$ exponentially small, and $\alpha+\beta=p$ up to exponentially small error. Assign each coordinate to the more likely side. A union bound over $m$ coordinates shows that, except with exponentially small probability $\delta$, the unordered split is exactly the fixed cut on that partition. Either side may be empty.

An optimal mixture at a fixed price can use only optimal vertices with the same labeled error distribution, by strict concavity of marginal entropy. The graph partition above can also be read off a common near-product approximation. The conclusions below concern vertices, which suffice for the switch price.

### A local estimate for changing a small fraction of trials

Call the larger part A and the smaller part B, so $a=\Pr(D_A=0)\le b=\Pr(D_B=0)$. Allow B empty. Let $w_i(u)$ be the law of the disagreement subset $u$ on side $i$. Let $M$ be the sum of these two measures on the full word alphabet, coinciding only at zero where $M(0)=a+b$. Write
$$
M=C+\ell,\qquad M'=C+g .
$$
Here $C$ counts the original endpoints on trials left unchanged, $\ell$ the original endpoints on changed trials, and $g$ their replacements. The last two measures both have mass $2\delta$. All sums below use the convention $0\log0=0$ and omit absent terms. On a changed pattern $d$ write $u,v$ for the original endpoints and $x,y$ for the replacements. Direct subtraction gives
$$
2(H_{\rm cut}-H')=
\underbrace{\sum_{\rm changed}\pi(d)
\log\frac{M'(x)M'(y)}{M(u)M(v)}}_{T}
+\underbrace{\sum C\log(M'/M)}_{K}.
$$

Two useful consequences are

1. $H_{\rm cut}-H'\le O(\delta)$ uniformly in the partition.
2. Along a sequence with $\delta>0$, $\delta\to0$ and $\delta/a\to\infty$, we have
   $$
   2(H_{\rm cut}-H')\le -(1-L-o(1))\delta.
   $$
   The second bound also holds with B empty **without** $\delta/a\to\infty$.

For the first claim, $K\le\sum g$. Always $M(u)M(v)\ge\pi(d)$. In the ratio with each $M'$ replaced by $M+g$, the pure $M(x)M(y)$ term is at most the denominator. It vanishes unless the change splits a pattern inside one side, when the ratio is $a/(a+b)$ or $b/(a+b)$. In the sum weighted by $\pi(d)$ the cross terms involving $g$ total $O(\delta)$, since a replacement pair determines its union $d$ and the measures have bounded total mass. Jensen applied to $T$ proves the first claim.

### Proof of the sharper local estimate

We give the details because this step distinguishes the switch scale from a much weaker exponential bound. It suffices to argue along subsequences on which the left hand side divided by $\delta$ is bounded below. Otherwise the claim already holds. Pass to a further subsequence with $a/b$ convergent. Choose $\eta\downarrow0$ sufficiently slowly that $\delta/\eta^2\to0$ and, if $a/b\to0$, also $a/(b\eta)\to0$.

**Separating the two new endpoints.** Call an endpoint light if $g\le\eta M$ there and heavy if $M\le\eta g$ there. These are labels for this proof only. The following exceptional events have total probability $o(\delta)$ and contribute at most $o(\delta)$ to $T$.

* Neither replacement endpoint is light. On these labels $\sum M'\le2\delta(1+1/\eta)$. The weighted sum of the ratios in $T$ over the event is at most the square of this bound, hence $o(\delta)$. Jensen gives a contribution at most $x\log(o(\delta)/x)$ for event mass $x$, which is bounded above by $o(\delta)$ and would be negative of order larger than $\delta$ if $x$ were a positive fraction of $\delta$.
* One endpoint is light and the other is not heavy. Both are on the original support, so this is a split inside one side. Changes confined to B have probability at most $a=o(\delta)$, or are impossible for empty B. When $a/b$ stays away from zero the same bound applies to changes confined to A. Any set of changed trials of mass $o(\delta)$ contributes at most $o(\delta)$ by Jensen and the $O(\delta)$ ratio sum from the first claim. When $a/b\to0$, a split inside A has ratio at most $(1+\eta)(1+1/\eta)a/(a+b)=o(1)$ in this case, so again it cannot occur on a positive fraction of changes.

These contradictions use $K\le2\delta$ and the same global ratio-sum bound for the remaining trials. Thus almost every change, relative to $\delta$, has one light endpoint $x$ and one heavy endpoint $y$.

The light endpoint is pure, contained in one original side. Call that side the donor of a transferred subset and the other side the receiver. To avoid confusing a transferred subset with a price, denote it by $J$. Locally reorder the old endpoints as $u$ on the receiving side and $v$ on the donating side. Then
$$
x=v\setminus J,\qquad y=u\cup J,\qquad \varnothing\ne J\subseteq v.
$$
If $x$ is empty, both old sides were active. Choose B as donor. The ratio $M(x)/w_B(0)=1+a/b$ then contributes only $o(\delta)$ to the sum of logs. Indeed either $a/b\to0$, or lightness at zero gives $g(0)\le\eta(a+b)=o(\delta)$.

**The cost of choosing a subset.** For each receiving side $i$ and value $u$, let $\rho_{iu}(J)$ be the probability of a regular transfer $J$ given $D_i=u$, assigning all other cases to the empty choice. The other block is still an independent product sample before the selection. The heavy label $y$ determines $u,J$ once the receiving side is specified. Also $w_{\rm donor}(x)/w_{\rm donor}(v)=t^{-|J|}$. It follows that
$$
T\le \sum_{i,u}w_i(u)\sum_{J\ne\varnothing}
  \rho_{iu}(J)\log\frac{\rho_{iu}(J)}{t^{|J|}}
  +L\delta+o(\delta).
$$
Indeed use $M'(x)\le(1+\eta)M(x)$, $M'(y)\le(1+\eta)g(y)$ and the lower bound $w_i(u)w_{\rm donor}(v)$ on the denominator. Replacing the heavy-label mass by its contributions from each receiving side costs at most $\log2$ per transfer by binary entropy. Other contributions to $g(y)$ can only come from exceptional trials, since light and heavy are disjoint on positive mass. They cost at most their total mass by $\log(1+x)\le x$.

**Accounting for retained labels.** Put $d_i(u)=1-\rho_{iu}(\varnothing)$. Most regular transfers originate in rows with $d_i(u)>\eta$. In fact $\rho_{iu}(J)\le \min(d_i(u),p^{|J|})$, so for smaller rows the ratio $\rho_{iu}(J)/t^{|J|}$ tends uniformly to zero. For bounded $|J|$ use $d_i(u)\le\eta$, and for large $|J|$ use $r^{|J|}$. All ratios are at most one. A positive fraction of transfers in small rows would contradict the assumed lower bound as before. Drop those transfers from the regular class, redefining $\rho$ and $d$ by keeping only the large rows. The displayed upper bound for $T$ still holds by the same argument, with only $o(\delta)$ exceptional mass.

Write $\ell_i(u)$ for the conditional probability of any change given $D_i=u$. The sets $\ell_i>\eta$ have marginal mass at most $\delta/\eta$ on either side. By independence the probability of hitting both is at most $\delta^2/\eta^2=o(\delta)$. Thus regular transfers use a large-loss receiving row and, except for $o(\delta)$ mass, a small-loss donating row.

Split $K$ into $\sum C\log(C/M)$ and $\sum C\log(1+g/C)$. The latter is at most $\delta+o(\delta)$, since each regular transfer has only one light endpoint and on heavy labels $C\le\eta g$ implies a contribution at most $\eta\log(1+1/\eta)g$. For the former, separate the two contributions at zero by the log-sum inequality. Its upper bound is then
$$
\sum_{i,u}w_i(u)\,(1-\ell_i(u))\log(1-\ell_i(u)).
$$
Rows with $\ell_i\le\eta$ contribute $-\delta+o(\delta)$, by counting one donating row per regular transfer and expanding at zero. On the other rows we can replace $\ell_i$ by $d_i$ at cost $o(\delta)$. Their weighted absolute difference is $o(\delta)$ by the double-hit estimate. The function $(1-x)\log(1-x)$ is Lipschitz on $[0,1/2]$, and the rows with $\ell_i>1/2$ have total weight $O(\delta)$, where uniform continuity suffices. Consequently
$$
K\le \sum_{i,u} w_i(u)\rho_{iu}(\varnothing)\log \rho_{iu}(\varnothing)+o(\delta).
$$

**First available subset lemma.** For any selection $J$ contained in a product Bernoulli-$p$ sample, including a possible empty selection, with law $\rho$,
$$
\sum_J \rho(J)\log\frac{\rho(J)}{t^{|J|}}\le-\Pr(J\ne\varnothing).
$$
To prove it, add the nonempty probability to the left and maximize the resulting convex functional over selection rules. A maximizing rule can be chosen by taking the first available subset in a priority order. Indeed, restrict to its positive support, maximize the tangent linear functional there, and use convexity. The linear problem orders the available choices by their coefficients. The empty subset is always in the support because the input can be empty.

Given that all earlier choices were unavailable, the chance $z$ that a particular $j$-set is available is at most $p^j$. The conditioning event is decreasing, and forcing those $j$ bits to one can only decrease its probability. A binary test therefore costs
$$
h(z)\ge z(1-j\log t).
$$
Use $-\log(1-z)\ge z$, $z\le p^j\le p$ and $-j\log r\ge p$. This scalar estimate is checked by `Critical.first_hit`. The successive test outcomes up to the first success encode the selected set exactly. Sum their conditional entropies to prove the lemma.

Applying it row by row to $T+K$ gives at most $-(1-L)\delta+o(\delta)$ as claimed.

### Putting the estimates together

If the approximating cut is W, the sharper estimate contradicts $H'\le H_W$ for any nonzero change. Otherwise the cut has risk gap at least $p^2/2$ over W. Couple the rules using the same orientation on unchanged trials. This gives $|R'-R_{\rm cut}|\le\delta$ even if the Bayes correction changes. The [large-word entropy bound](PARITY_SCALE.md#why-a-second-half-bit-is-necessary) and comparison with W now imply that the price of any non-W winner is exponentially small.

Comparison with its own approximating cut gives $H_{\rm cut}-H'\ge-\lambda\delta$. If $\delta/a$ were unbounded we could pass to a subsequence where it diverges, contradicting the sharper estimate. Hence $\delta=O_p(a)$. The first estimate then gives
$$
H_W-H'\le s f(u)+O_p(a),\qquad a=s e^{-|u|}.
$$
If the size imbalance diverges, the right side is $o(s)$, so the risk gap forces $\lambda=o(s)$. But cutting as evenly as possible saves at least a positive constant times $s$ over W at bounded extra risk, beating this putative winner. For odd lengths use $f(|\log r|/2)>0$. Thus the sides have sizes $m/2+O_p(1)$, $\delta=O_p(s)$, and any price admitting a non-W winner is $O_p(s)$. The nearly balanced cut gives the matching lower order bound on the switch.

For $\lambda=c\exp(-\gamma m)$ with $c>0$, the dividing exponent is therefore
$$
\gamma_c=-\tfrac12\log(1-p).
$$
Below this exponent W eventually wins strictly. Above it a nearly balanced partition emerges on typical trials. At equality the constant matters. Along multiples of four we know that $c<2$ forces adaptive grouping, and sufficiently large $c$ forces W. Section 3 identifies the boundary to leading order.

The dimensionless price $\lambda/s$ has a useful consistency property. Group $k$ bits into a block marked active on any disagreement, with $k\mid m$. Then $p'=1-r^k$ and $(1-p')^{(m/k)/2}=s$. This identity concerns the scale. The [block reduction](PARITY_SCALE.md) also keeps a charge for the internal patterns and must translate the prediction task. In particular the block activity probability can exceed $1/2$, and a Bayes correction on activity flags need not lift to a Bayes correction on words.

## 3. The leading constant and the preferred second decision

Here we sharpen the order estimate above. Define
$$
\phi(v)=(1+v)\log(1+v)-v,\qquad
D(x,y)=y t\sum_{i=1}^\infty \phi((x/y)r^i),
$$
where $D$ with two scalar arguments denotes a function, distinct from the disagreement mask. The series has a geometric tail by $\phi(v)\le v^2/2$ for $v\ge0$. Put
$$
C(x,y)=x+y+(x-y)\log(y/x)+D(x,y)+D(y,x).
$$
Then the asymptotic price in the stated model is
$$
\boxed{\lambda_m^*/s=C(x,y)+o(1),\qquad
(x,y)=\begin{cases}(1,1)&m\text{ even},\\
(\sqrt r,1/\sqrt r)&m\text{ odd}.\end{cases}}
$$
The order of the limits matters. Here $p$ is fixed. For even lengths the coefficient is $2+2D(1,1)>2$.

**A rule attaining the coefficient.** Cut as evenly as possible. If both sides are active use that cut. If only one is active isolate its first disagreement in a fixed ordering and send the remaining disagreements together to the other reader, with the usual fair orientation. Any ordering on each half works. At fixed price below the switch in units of $s$, this gives optimal cost up to $o(s)$. There is no assertion that the ordering rule gives the exact finite optimum.

### Why changes when both sides are active cannot help at this order

By Section 2 we may consider a sequence of non-W winners with $a=s x,b=s y$, $xy=1$, and bounded imbalance. Pass to a subsequence of fixed imbalance. Separate changes into Q, when just one side is active, and N, when both are active. Denote their probabilities by $\delta_Q,\delta_N$, both $O(s)$. All estimates below refer to the original cut. We show that deleting N loses at most $o(s)$ in entropy savings, and that in fact $\delta_N=o(s)$.

First, the sharper local estimate applies to **N alone** if $\delta_N$ is comparable to $s$, even though $\delta_N/a$ stays bounded. In its proof, the only changes possible with two pure replacement endpoints were confined to a single old side. Such changes are now excluded. Indeed one endpoint must be mixed, including coordinates from both sides. This excludes the second exceptional case there. A light empty endpoint costs $o(\delta_N)$ in the log comparison, since $a+b=O(\delta_N)$. Every subsequent step is unchanged. If $\delta_N=o(s)$ instead, use the general $O(\delta_N)$ upper bound.

We must also control the interaction with Q in $\sum M\log M$. Use $M$ for the original masses, and $h_Q,h_N$ for their net changes. For each label the interaction is
$$
g(M+h_Q+h_N)-g(M+h_Q)-g(M+h_N)+g(M),\qquad g(v)=v\log v.
$$
It is nonpositive for opposite signs by convexity. At zero the signs are opposite or one is zero, and at mixed labels $h_Q=0$. On nonempty pure labels there are two remaining cases.

* **Two losses.** Q can remove at most a fraction $\max(a,b)=O(s)$ of any original mass, by independence. Write $u,v$ for the fractional losses from Q and N. For $v\le1/2$ the interaction is $O(Muv)$ by the bounded second derivative of $g$ near $[1/2,1]$ in relative units. For $v>1/2$ it is $o(M)$ uniformly by continuity on $[0,1]$ after rescaling, and these labels have total original mass $O(s)$. Together these cost $o(s)$.
* **Two gains.** The Q gain on a nonempty label $e$ in B is at most $a p^{|e|}$, hence at most $(a/b)M(e)$, and likewise in A. For any fixed $\epsilon>0$, the N gain on pure labels where it exceeds $\epsilon M$ totals $o(s)$. To see this, those labels have original and final mass $O_\epsilon(s)$, and the other new endpoint on such an N trial must be mixed, with total final mixed mass $O(s)$. The weighted sum of the ratios in $T$ on these trials is $O_\epsilon(s^2)$ by the union argument in Section 2. A probability comparable to $s$ would force $T/s\to-\infty$ by Jensen, impossible since $K=O(s)$ and the winner has $H'\le H_W=H_{\rm cut}+O(s)$. On those exceptional labels bound the interaction by $h_N\log(1+h_Q/M)=O(h_N)$. Elsewhere use $h_Q\log(1+\epsilon)$. Let $\epsilon\downarrow0$.

Thus the interaction is at most $o(s)$. Along any subsequence with $\delta_N$ comparable to $s$, deleting N would strictly improve entropy by order $s$ at risk cost at most $\lambda\delta_N=O(s^2)$, a contradiction. This proves the reduction.

### Optimizing the changes on a quiet half

Suppose A is quiet. Under the unconditional product law on B let $\alpha$ be the probability of changing the original split, necessarily by making two nonempty parts of B. Let $\nu(e)$ count the probability of producing a particular nonempty part $e$ on these changed trials. It has total mass $2\alpha$. Use $\beta$ for the reversed situation. Put $d=x(1-\alpha)$, $f=y(1-\beta)$, so the new empty mass is $s(d+f)$. This counts an all-quiet trial twice as required.

Expand $g$ about each old nonempty mass $b t^{|e|}$ in B. The relative increment is
$$
(x/y)\,\nu(e)/t^{|e|} - a\,\mathbf 1_{\{\text{change on input }e\}}.
$$
The nonlinear remainder divided by $s$ sums to
$$
y\sum_{e\ne0} t^{|e|}\phi\left((x/y)\nu(e)/t^{|e|}\right)+o(1).
$$
Indeed the removed fraction is at most $a$ and $|\phi'(v)|=|\log(1+v)|$ is bounded by a constant times $|v|$ here. The discarded error before division by $s$ is $O(a^2)$ using $\sum_e\nu(e)\le2$. Call the displayed main term $P_B$ and use $P_A$ for its counterpart. Adding the linear terms, the exact empty mass term and the original cut saving gives
$$
\frac{2(H_W-H_Q)}s=
-x\log x-y\log y+(d+f)\log(d+f)
+(x-d)(1+\log y)+(y-f)(1+\log x)+P_B+P_A+o(1).
$$
The $\log t$ terms cancel by conservation of disagreement count within each half. The $\log s$ terms cancel by total mass.

### Why the first available singleton is best

Define $F_k=1-r^k$ for $k=0,1,\ldots$, and $F_\infty=1$. The upper bound on $P_B$ is, up to $o(1)$, the piecewise linear interpolation at $\alpha$ of
$$
P_B(F_k)=y t\sum_{i=1}^k\phi((x/y)r^i)=D(x,y)-D(xr^k,y).
$$
Here the right hand side specifies the bound at its knots. We give a proof since selecting a complicated subset of bits might otherwise look more efficient.

Keep only parts of size at most a fixed $K$. The discarded contribution is $O(r^K)$ uniformly since $\nu(e)/t^{|e|}\le r^{|e|}$ and $\sum\nu\le2$. If the donor has at most $2K$ disagreements discard that trial too, at cost $o(1)$ for fixed $K$ by bounded derivative and the vanishing binomial tail. Now at most one kept part occurs per changed trial. Write $\mu$ for this subprobability measure of mass at most $\alpha$.

For any family of nonempty subsets $S$, set $w=\sum_{e\in S}t^{|e|-1}$. Then
$$
\mu(S)\le\min\{\alpha,F(w)\},
$$
where $F$ is the linear interpolation of the $F_k$ at integer arguments. Indeed the probability some member is contained in the sample is at most $1-\prod_{e\in S}(1-p^{|e|})$. The events of being unavailable are decreasing and positively correlated. This follows by induction on independent bits, conditioning on the last bit and using that both conditional probabilities decrease together. Replace $p^j$ by the larger or equal $p\,t^{j-1}$. The new bound is $\mathbb E[1-r^N]$ where $N$ is a sum of independent indicators with means $t^{|e|-1}$. These are valid probabilities because $p<1/2$. Now use concavity of $F$ and $\mathbb E N=w$.

For any $c\ge0$, choose $S$ to consist of the labels with $\mu(e)>c t^{|e|}$. This gives
$$
\sum_e(\mu(e)-c t^{|e|})_+
\le\max_{w\ge0}\{\min(\alpha,F(w))-ct w\}.
$$
For $\alpha=1,c=0$ read the maximum as a supremum. At $\alpha=F_k$ this is $\sum_{i=1}^k t(r^i-c)_+$, since the successive slopes of $F$ are $t r^i$. Between $F_k$ and $F_{k+1}$ it interpolates linearly, as the final segment is included only up to the cap $\alpha$. Integrate these inequalities against the nonnegative second derivative of $v\mapsto\phi((x/y)v)$, using the function and its first derivative vanishing at zero. Then let $K\to\infty$. This proves the bound.

For the priority rule $\alpha\to1$ and the singleton at each fixed index $i$ occurs with probability at least $t r^i-o(1)$ from being first with another disagreement later. Taking any finite initial segment and then increasing its length attains the infinite sum. The same argument applies independently on the other side.


### Optimizing the frequency and the balance

The upper bound is separately convex between successive knots in each of $\alpha,\beta$, so it suffices to check pairs of knots, including their limits. At the knots the bound is
$$
C(x,y)+(d+f)\log(d+f)-d(1+\log y)-f(1+\log x)-D(d,y)-D(f,x).
$$
Use $D(0,y)=0$. It is convenient to maximize this last expression continuously on $[0,x]\times[0,y]$. Let $V$ take values $r^i$ with probabilities $t r^i$, $i\ge1$, which sum to one. Then
$$
D_1(d,y)=\mathbb E\log(1+Vd/y),\qquad
D_{11}(d,y)=\mathbb E\frac{V}{y+Vd}<1/d\quad(d>0).
$$
Along each ray from the origin the expression is strictly convex. At radial parameter $h>0$ the positive second derivative $(d+f)/h$ from the log term dominates $d^2 D_{11}(hd,y)+f^2 D_{11}(hf,x)$. Hence the maximum occurs at the origin or on $d=x$ or $f=y$. On $f=y$ its derivative in $d$ is $\log(1+d/y)-D_1(d,y)\ge0$, and likewise on the other outer edge. Thus the options are the priority limit $C(x,y)$ and the original cut saving $2f_{\rm cut}(u)$, where $f_{\rm cut}$ denotes Section 1's function $f$.

Finally $C(e^{-u},e^u)$ is strictly decreasing in $u\ge0$. To see this replace $D(x,y)$ by $y\phi(c x/y)/c$ and its counterpart by the reversed term, calling the result $C_c$. The desired function is the average over $c=V$. At $c=1$ direct simplification gives $C_1=4 f_{\rm cut}(u)$. The derivative in $c$ is
$$
\partial_c C_c=\frac{y\,k(c x/y)+x\,k(c y/x)}{c^2},\qquad
k(z)=z-\log(1+z).
$$
It increases weakly with $u$. Indeed the numerator is nonnegative, symmetric, homogeneous of degree one and convex in $(x,y)$ by convexity of the perspective of $k$. At fixed sum it increases with imbalance by symmetry and convexity, and $x+y=2\cosh u$ also increases. Subtract the integral from $c$ to one from $C_1$ to obtain strict decrease.

The smallest allowed $u$ is zero or $|\log r|/2$. Even at $u=L/2$ the first three terms of $C$ alone give $(3-L)/\sqrt2>2L$, and they decrease up to that point. Thus the priority limit beats every fixed cut, and the best imbalance is the smallest available. At the switch every non-W winner has risk gap $1/2+o(1)$ by Section 2, so maximizing this normalized entropy saving gives exactly the boxed price coefficient. A tie with a non-W vertex exists by the finite ratio formula. The same comparison below the switch forces minimal imbalance eventually, since the next allowed imbalance has a strict limiting gap.

This also forces $\alpha,\beta\to1$ for non-W winners. The continuous bound at the knots has a unique maximum at the origin for the winning imbalance. Between knots the upper bound lies below interpolation of the knot values, so staying away from the origin costs a positive amount. Thus both active halves almost always keep their original assignment, while **conditional on just one active half, another split becomes almost certain**. The proof does not require uniqueness of the ordering realizing the limiting cost.


## 4. Sparse disagreements and persistent decisions

Set $\theta=-m\log r$, $A=e^{-\theta}$, and take $m\ge2$. Here we require $A>p/2$, a sufficient condition for the empty correction to be optimal for every rule since an empty mask occurs with probability $A$. Denote by $\sigma$ the probability that both endpoints are nonempty. The empty endpoint mass and excess risk are exactly
$$
z=M(0)=1+A-\sigma,\qquad R-R_W=\sigma/2 .
$$

For a nonempty word $e$ write $x_e=M(e)/\pi(e)$. A nonempty endpoint can occur at most once per trial and must be contained in the disagreement mask. Consequently
$$
x_e\le p^{|e|}/\pi(e)=r^{|e|-m}\le e^\theta,\qquad
\sum_{e\ne0}\pi(e)(x_e-1)_+\le2\sigma.
$$
The second bound counts the two new endpoints on split trials. Empty and singleton masks cannot split, so $z\ge A(2+mt)$. Write $F(z)=z\log(z/A)$. Conservation of total mass and mean error weight cancels all terms involving $\log\pi(e)$ in the difference, giving
$$
2(H_W-H)= F(z)-F(1+A)+\sum_{e\ne0}\pi(e)x_e\log x_e.
$$
Use the chord of $x\log x$ from $1$ to $e^\theta$ for increases, zero for decreases, and the tangent of $F$ at $z$ for the empty endpoint. This is the inequality in `Critical.price_cap`. It gives $2(H_W-H)\le\sigma U$ with
$$
U=\frac{2\theta}{1-e^{-\theta}}-1-\log(2+mt).
$$

For a lower bound **split exactly the masks with two disagreements** into singletons. This uses the entire mask to decide how to route a given coordinate. Let
$$
s_2=\binom m2 A t^2,\quad \eta=(m-1)t,\quad z_2=1+A-s_2.
$$
Every singleton has ratio $1+\eta$, doubletons disappear and other nonempty ratios stay at one. Its crossing with W gives
$$
B=\frac{F(z_2)-F(1+A)}{s_2}
  +\frac{2(1+\eta)\log(1+\eta)}{\eta}
\ \le\ \lambda_m^*\ \le\ U .
$$
For the expansion use the lower bound $-1-\log(1+e^\theta)$ on the first term of $B$, from the tangent at $1+A$. Since $t=e^{\theta/m}-1$, expanding both bounds at zero proves
$$
\boxed{\lambda_m^*=1-\log2+\theta/2+O(\theta^2+\theta/m).}
$$
Thus even the first correction to the price is determined. For instance, at $p=1/m^2$ the limiting price is about $0.306853$ nats per failure.

### How much splitting is forced?

For $\lambda<B$, comparison of any optimum with the doubleton rule gives
$$
\sigma\ge s_2\,\frac{B-\lambda}{U-\lambda}.
$$
At $\lambda=1-L+c\theta$ with fixed $c<1/2$ this forces $\sigma/s_2\to1$ as $\theta\to0$ and $m\to\infty$. Indeed the ratio on the right tends to one, and $\Pr(|D|\ge3)\le\binom m3 p^3=O(\theta^3)$ while $s_2\sim\theta^2/2$. Almost every doubleton splits. For $c>1/2$ W eventually wins strictly.

There is also persistence at **fixed sufficiently small positive** $\theta$ with $\lambda\le1-L-\varepsilon$ for fixed $\varepsilon>0$. The same bounds force at least $1-O_\varepsilon(\theta)$ of doubletons to split for all sufficiently large $m$. Their probability tends to $e^{-\theta}\theta^2/2>0$. Any fixed cut separates at most $\lfloor m^2/4\rfloor/\binom m2\to1/2$ of them, even allowing a lottery over cuts independent of the input. Thus a decision sensitive to the particular pair survives on a positive fraction of trials. In the further limit $\theta\to0$ the persistence is conditional on a doubleton, since doubletons themselves become rare.

## 5. What is a fixed point here?

It matters which variables survive a change of scale. There are three distinct operations worth separating.

### Pooling without normalization

An active flag with probability $q$ becomes active with probability $1-(1-q)^b$ after grouping $b>1$ independent flags. Only zero and one are fixed. Keeping the zero, one and two-or-more states does not restore an interior fixed point. Under doubling, $a\mapsto a^2$ and $v\mapsto 2av$ for the first two masses, forcing $a\in\{0,1\}$ and $v=0$ at a fixed point. See `Critical.raw_fixed`.

### Pooling with independent thinning

Keep a finite mean by independently retaining each point of $b$ independent samples with probability $1/b$ and pooling the survivors. For the count $N$ write $G(u)=\mathbb E(1-u)^N$ on $[0,1]$. The operation is
$$
(\mathcal T_b G)(u)=G(u/b)^b .
$$
Now there is a whole line of genuine fixed points $G(u)=\exp(-\theta u)$, one Poisson law for each mean $\theta$. These exhaust the finite-mean fixed points and attract every input of that mean. Indeed $(1-G(u))/u\to\theta$ at zero by dominated convergence, hence $-\log G(u)/u\to\theta$. After $n$ steps the logarithmic slope at $u$ is just the old slope at $u/b^n$. A fixed transform is positive even at $1$ by its equation. The same limit arises from $m$ Bernoulli cells with $p_m=1-\exp(-\theta/m)$, whose transform is $(1-p_m u)^m$.

`Critical.thin_mul` checks composition of pooling factors. `Critical.poisson_fixed`, `Critical.attract` and `Critical.fixed_unique` check invariance, pointwise attraction and uniqueness. Attraction and uniqueness use the right limit of the logarithmic slope at zero and positivity on the open unit interval. The passage from a random count with finite mean to those analytic hypotheses is a mathematical input.

**Keep the locations and the two error labels.** Place points on $[0,1]$ with uniform input intensity $\theta$. Take any finite partition into spatial cells and record a count for each cell and reader. Apply the same transform along every ray $u\mapsto(u v_i)_i$ with $v_i\in[0,1]$. Its slope at zero is $\sum_i v_i\,\mathbb E N_i$. The fixed transform is consequently the product of the Poisson transforms for all those counts. Reader symmetry fixes their means at half the local input intensity. Thus independent fair routing of Poisson points is the unique fixed law under independent pooling and thinning with those spatial means. Counts for just the two readers would miss structure. A balanced spatial cut with a global orientation coin also gives independent Poisson reader totals.

**Does that fixed law minimize the decision objective?** Compare independent routing with an even balanced cut on the Bernoulli grid. Subtract the common $\tfrac12 mh(p_m)$ charge. Their respective entropy limits are
$$
\lim_m\big[mh(p_m/2)-\tfrac12 mh(p_m)\big]=\tfrac12\theta L,
\qquad
L(1-e^{-\theta/2}).
$$
The second is strictly smaller for every $\theta>0$. The risks $1-(1-p_m/2)^m$ and $1-r^{m/2}$ have the same limit. Thus the fixed law is strictly suboptimal at every finite price. Section 6 gives an intrinsic interpretation of this comparison on the limiting space. A weak limit alone need not preserve the entropy comparison. At small fixed intensity and low price we can rule out even convergence of optimal count laws to this fixed law, since its conditional split probability for two disagreements is $1/2$, contradicting Section 4.

### Preserving a shared variable

If one draws a random spatial coloring once, including the orientation coin, and pools independent Poisson inputs **conditional on the same coloring**, one gets a different transformation. Conditional Poisson thinning reproduces that coloring's routed law exactly. Integration over the shared variable gives correlated fixed laws, including the balanced cut and whole-word rule. Independent replication of the coloring at each input would destroy this argument.

Even this family misses the low-price, small-intensity optimum. Conditional on the coloring, two uniform points are separated with probability $2q(1-q)\le1/2$, where $q$ is the fraction of the interval with the first color. Section 4 forces more. A fixed point of a theory of optimized concepts in this regime would have to preserve more information or allow the allocation to be recomputed after a change of scale.

## 6. An optimization problem that survives refinement

For a fixed $0<\theta<\infty$ there is an exact way to pass to a continuum decision problem. Use a Poisson cloud of mean $\theta$ on the unit interval, with iid uniform locations given the count. Permit any measurable exchangeable split of this cloud. Let $\Pi$ be the input law on finite configurations and $M$ the sum of the two endpoint laws. Define $X=dM/d\Pi$. It exists and $0\le X\le2e^\theta$. Indeed a selected endpoint is a subset of the input, and the expected number of all subsets in a measurable family $B$ is $e^\theta\Pi(B)$, by summing $\binom nk$ over the Poisson count for each subset size $k$.

The functional after subtracting the grid charge is
$$
\mathcal J_\lambda=L+\theta/2-\tfrac12\int X\log X\,d\Pi
+\lambda(1-M(\{\varnothing\})/2).
$$
The only possible correction with positive success is empty, since a specified nonempty pattern has probability zero. On the grid copying is optimal for every rule once $p_m/2<e^{-\theta}$, by the empty input alone.

**Exact embedding.** In $m$ equal cells the occupancy flags are independent Bernoulli-$p_m$. Apply any grid rule to these flags, routing all points in an occupied cell together. Conditional on the selected flags, the selected cell contents still have the independent input laws conditioned on occupancy. Thus $X$ on a configuration of occupancy $e$ equals the grid ratio $M_m(e)/\pi_m(e)$. Since
$$
\sum_e M_m(e)\log\pi_m(e)=2m\log r+mp_m\log t=-\theta-mh(p_m),
$$
the continuum functional is exactly the grid objective minus $\tfrac12 mh(p_m)$ for all sufficiently large $m$. This embeds every grid without changing its comparisons. For the independent Poisson routing above, $X=2e^{\theta/2}2^{-|e|}$ on a configuration of size $|e|$, giving the same $\theta L/2$ offset directly.

**Approximation in the other direction.** Given a continuum rule, average its decisions conditional on input flags to obtain a grid rule. On trials where a cell contains more than one point, first replace the decision by W so that an output flag always specifies the allocation of the entire cell. This changes the endpoint measure in total variation by $O(\theta^2/m)$, by counting pairs in the same cell. The embedded grid density is the conditional expectation of this modified density given the endpoint occupancy flags under $\Pi$, by the exact embedding.

The conditional expectations of the original bounded $X$ converge in $L^1(\Pi)$ to $X$, even for nonnested equal grids. Truncate the Poisson count, approximate each bounded function of the sorted locations by a continuous function in $L^1$, and evaluate it on the sorted occupied cell centers. Outside collisions the number and order are recovered exactly, and the location error is at most $1/m$. Conditional expectation is an $L^1$ contraction, so the collision modification also vanishes. Uniform continuity of $v\log v$ on $[0,2e^\theta]$ then gives convergence of the objective, including the empty atom.

It follows that **the renormalized grid minima converge to the continuum infimum** at every fixed finite price. The switch prices converge too, to the supremum of the continuum gain-to-risk ratios against W. Embedding bounds every grid ratio from above by this supremum, and approximation recovers each strictly positive denominator separately. W has zero excess risk and any genuine split has positive excess risk. The limit is strictly positive by the balanced cut and strict decrease of Section 1's $f$. It is finite by Section 4's upper bound, since $A>p_m/2$ eventually for every fixed intensity. Explicitly
$$
0<\lambda^*(\theta)\le\frac{2\theta}{1-e^{-\theta}}-1-\log(2+\theta).
$$
For small $\theta$ Section 4 also determines its first two terms. [Continuum concepts under changes of intensity](PARITY_CONTINUUM.md) develops the resulting phase bounds and proves attainment in a compact space of limiting decision tables. Exact evaluation at arbitrary intensity and attainment by an ordinary measurable rule remain open.

## Reproduction and remaining checks

[Inverse coverage and overlap scaling](PARITY_INVERSE.md#5-renormalization-of-the-overlap-experiment) develops a fluctuation fixed point for rival partitions in the dense regime and distinguishes shared from independently resampled overlaps.

```sh
lake build Rati examples
python3 -B examples/parity_critical.py
```

The script first checks the grouped entropy and risk formulas against direct enumeration in 75 small cases. It then checks the order of the three finite crossing prices in nine examples using rational probabilities and bounded logarithm errors. For priority it groups nonempty endpoints by their first index $i$. Relative to the balanced cut their mass multiplier is $1-s+(i-1)st$ plus $r^i$ for singletons. The program also encloses the unrestricted price in five sparse examples. These finite comparisons are independent of the asymptotic upper-bound argument.

The highest priority for further formalization is the local stability estimate and the selection inequality in Section 3. The latter converts weighted subset selection into the geometric singleton series. The fixed-noise theorem gives a leading price and typical routing. It leaves the narrower window at that leading coefficient, any further levels inside the rare branch, and the effect of tolerating prediction mistakes open.
