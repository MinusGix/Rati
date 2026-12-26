# Inverse coverage and the scale of competing splits

**What would a dense winner have to remember?** Whether a large part scores highly must be predictable from tests that see roughly half of it at a time, each time combined with a fragment of another part. The prediction becomes visible when many of these tests are run on the **same** points. It need not be visible from an isolated half.

The [previous construction](PARITY_REUSE.md) gave strong reuse across different inputs but lost on coverage within one input. Here we invert the coverage requirement for **unrestricted** deterministic rules. No independent marks, spatial cells or prior bounds on frequencies by size are assumed.

## Results

Consider price $1/2$ and intensity $\theta\ge 4\cdot10^{12}$. If a rule splits with positive probability and ties or beats whole-word selection W, then there is a common score threshold and a set of input counts of total Poisson probability **above 1%** with the following properties at each such count $n$.

* Over **68%** of inputs have a unique qualifying split and the rule selects it. The expected number of qualifying splits is between $0.68$ and $1.29$.
* Distinguish an input conditioned to have a particular qualifying split from a fresh input, with the same distribution of distinguished indices. Look only for qualifying rivals that exchange approximately half the points of each part. The fresh input shows a rival **over 53 percentage points more often**.
* Already for one part, in a suitable context, the chance of seeing no rival increases by **over 26.5 percentage points** when the part passes a rare score threshold. Every score used by this test sees only half the part up to $O(\sqrt n)$ points.
* The relevant width in the centered overlap is $\sqrt n$. Windows of width $o(\sqrt n)$ cannot give a positive limiting advantage for the absence test. On the critical scale the fresh experiment has subsequential limits described by Gaussian vectors. The covariance records the overlaps **between rival splits**.

The intensity bound makes all tolerances explicit. It is far from an estimate of a transition. The results are necessary conditions. The existence of a dense winner and unrestricted re-entry are still open.

## 1. A balanced class from the information budget

Recall the [Poisson model](PARITY_DENSE.md#1-an-information-budget-and-a-product-score). A cloud on $[0,1]$ has law $\Pi$ of intensity $\theta$. A rule decomposes it into an unordered pair and orients the pair fairly. Write $P$ for the ordered output law, $q$ for either marginal and $Q=q\otimes q$. Under $\nu$ each possible unordered decomposition counts once on each input, again with fair orientation. Write $X=2\,dq/d\Pi$, $V=e^\theta$ and $Z=dQ/d\nu$. Off the joint empty atom $Z=X(e)X(f)/(2V)$ and at that atom the denominator is $4V$. The rule's chosen pairs have $dP/d\nu=1$ and all others have zero density. Thus

$$
I=D_{\rm KL}(P\|Q)=-\mathbb E_P\log Z,\qquad
\lambda\sigma\le G:=I_W-I,\qquad I_W\le\log 2
$$

for a competitor splitting with probability $\sigma$. At half a nat the [dense bound](PARITY_CONTINUUM.md#separating-two-kinds-of-frequent-split) gives $\sigma>0.95$ and $I<0.219$.

### Balance size and log density together

For each part $e$ center its size and log density by subtracting $\theta/2$ from each. Choose two radii independently and uniformly,

$$
R\in[20000,40000]\sqrt\theta,\qquad L\in[60000,120000].
$$

A part is central if both absolute deviations lie within the radii. For noncentral parts use the sign of the size deviation if outside the size band, otherwise the sign of the log deviation. Zero-density labels can be put in the negative log tail since they have zero marginal mass. The empty part is outside the size band.

For one coordinate, a pair is either both inside or outside on opposite sides, except on an interval of radii of length at most the absolute sum of their centered values. For opposite signs the critical interval lies between their magnitudes. For equal signs it lies below the larger magnitude. Thus the average probability of failing either test is at most

$$
\frac{\mathbb E|N-\theta|}{20000\sqrt\theta}
+\frac{\mathbb E_P|\log X(e)+\log X(f)-\theta|}{60000}
\le 10^{-4}.
$$

The count bound uses variance $\theta$. For the other term, $\mathbb E_P Z\le1$ gives $\mathbb E_P|\log Z|\le I+2/e$ by $\log^+x\le x/e$. Adding the orientation correction of at most $\log4$ gives less than three. Fix radii realizing the bound.

Let $b$ be the probability both parts are central, $a$ the probability of opposite noncentral signs, and $d=1-a-b\le10^{-4}$ the rest. Then $b\le\sigma$, $q(C)\le b+d$, and the total mass of both noncentral classes is at most $a+d$.

### Charging for the other pairs

The integrals of $Z$ over the three chosen events under $P$ are at most $(b+d)^2,(a+d)^2/2,1$ respectively. Indeed they are $Q$-masses and the middle estimate uses $2xy\le(x+y)^2/2$. Let $J$ denote any nonnegative improvement to the central Jensen estimate, so that on the central event

$$
\mathbb E_P[1_{CC}\log Z]\le b\log((b+d)^2/b)-J.
$$

The default is $J=0$. Apply Jensen on the other events and use $x\log(1+d/x)\le d$. With $g(x)=x\log x$, $g(0)=0$, we obtain

$$
\begin{aligned}
G&\le \log 2+g(b)+g(a)-a\log 2+4d+d\log(1/d)-J\\
 &\le B(b)-J+0.0024,\qquad B(b)=b\log(2b)+g(1-b).
\end{aligned}
$$

For the last line use $g(a)\le g(a+d)+d\log(1/d)$ and bound the error by $5d+2d\log(1/d)$. The endpoint convention applies throughout. Since $B$ is convex, its maximum on $[0,0.95]$ is at an endpoint. Neither endpoint plus the error reaches $0.475$. Thus **$b>0.95$**. This step localizes the list to parts with simultaneously balanced sizes and scores.

## 2. Find a common threshold and many counts

At threshold $t>0$ a candidate is a **hit** if both parts are central and $Z>t$. Let $v_n(t)$ be the expected number of hits conditional on $n$ points, and $f_n(t)$ the probability the rule chooses a hit at that count. Let $v,F$ be their respective averages over $N\sim\mathrm{Poisson}(\theta)$. In particular $F(t)=P(CC,Z>t)$.

There exists a threshold with

$$
f_n>1.38(1-e^{-v_n})
\tag{1}
$$

on counts carrying more than $0.01$ of the input probability. Suppose instead the exceptional counts have probability at most $0.01$ at every threshold. Since $f_n\le\min(v_n,1)$, the possible excess in (1) is at most $1-1.38(1-e^{-1})<0.2$ by convexity up to one and monotonicity beyond. Concavity of the benchmark gives

$$
F(t)\le1.382-1.38e^{-v(t)}.
$$

Use the [rank argument](PARITY_REUSE.md#4-a-stronger-test-for-unrestricted-competitors) with weight one up to rank $r=0.69$ and $w(x)=1/(1.382-x)$ thereafter. Indeed $1.382-r\le1.38e^{-r}$, so the integral of $w$ up to $F(t)$ is at most $v(t)$. Integrating in $t$ shows that the central scores in decreasing order, multiplied by $w$, still have integral at most $q(C)^2$. Jensen therefore charges $J(b)=\int_0^b\log w(x)\,dx$ in Section 1.

Now $J(1)=[g(x)-x]_{0.692}^{0.382}>0.197$. The missing tail is at most $-(1-b)\log(0.382)$, so $g(1-b)-J(b)\le-J(1)$. This is impossible since $\log2-1/2+0.0024<0.197$. The threshold in (1) may depend on the rule and intensity. It is the same for every witness count.

Fix such a count and drop the index $n$. Since $f\le\min(v,1)$, inequality (1) forces $0.68<v<1.29$. Two useful consequences are

$$
2f-v>0.68,\qquad (2+v)f>2.55v .
\tag{2}
$$

Substitute the lower curve from (1) and check the endpoints $0.68,1.29$. Both differences are concave, the second having second derivative $-1.38v e^{-v}$. If $M$ is the number of hits, then

$$
1_{\{M=1,\ \text{chosen hit}\}}\ge2\cdot1_{\{\text{chosen hit}\}}-M.
$$

This proves the uniqueness statement. No independence between hits entered the proof.

## 3. Inverting the list into a fragment test

Name the $n$ points independently of their locations. Index all unordered bipartitions by $i$. Write $H_i$ for the hit indicator and $p_i=\mathbb E H_i$, so $v=\sum_i p_i$. Order the two sides of a partition arbitrarily for computing overlaps. The absolute centered overlap

$$
D(i,j)=\left|\,|A_i\cap A_j|-|A_i||A_j|/n\,\right|
$$

is invariant under either change of orientation. Compare two experiments.

| Experiment | Distinguished partition $i$ | Cloud conditional on $i$ |
|---|---|---|
| Fresh | probability $p_i/v$ | iid uniform points |
| Hit-conditioned | probability $p_i/v$ | iid uniform points conditioned on $H_i=1$ |

The second experiment weights clouds proportionally to their hit counts. It tests a listed pair, without conditioning on the decision rule selecting it. In both experiments ask whether **any** $j\ne i$ hits with $D(i,j)\le w$. Let $\Delta_n(w)$ be the fresh probability of seeing such a rival minus the hit-conditioned probability.

### Why the gap has a direction

In the hit-conditioned experiment the probability of seeing a rival is at most

$$
\frac{\mathbb E[M\,1_{M\ge2}]}{v}
\le\frac{2(v-f)}{v}.
$$

In the fresh experiment condition on a cloud with a chosen hit $j$. The distinguished partition remains independent. By exchangeability it is uniform at fixed side size, using an independent fair orientation. At sizes $k,l$ the intersection is hypergeometric with mean $kl/n$ and variance

$$
\frac{k(n-k)l(n-l)}{n^2(n-1)}\le \frac{4n}{63}
$$

for $n\ge64$. The centered overlap of a partition with itself is $k(n-k)/n$. All hits have both sizes within $40000\sqrt\theta$ of $\theta/2$, so the fractions lie in $[0.48,0.52]$ for the stated intensities. In particular $i=j$ is outside the window $w=2\sqrt n$. Chebyshev gives fresh probability at least $f-1/63$. By (2),

$$
\boxed{\Delta_n(2\sqrt n) \ge f-1/63-2(v-f)/v>0.53.}
$$

The decision rule was used to certify enough unique hits. The actual measurement only reads rival hit bits.

### A predictor for one rare part

Use the **absence** of rivals as the positive prediction. Starting in the hit-conditioned experiment, replace the first side by a fresh sample of its size, then the second. At the end we have the fresh experiment. One replacement lowers the mean absence probability by more than $0.265$.

For the first replacement fix the distinguished indices and the second part. Under the hit condition the first part is distributed as iid points conditioned on the event

$$
E=\{x\in C,\ X(x)>2Vt/X(\text{partner})\}.
$$

After replacement it is unconditioned. For the second replacement keep the original first part as the reference defining $E$ and use the independently redrawn first part as the testing context. Averaging gives some fixed context and threshold in which

$$
\Pr(\text{no rival}\mid E)-\Pr(\text{no rival})>0.265.
$$

The testing and reference contexts may therefore be different. The predictor only compares scores of recombined parts. If the tested part has $k$ points and a rival has $l$ on one side, that score uses $kl/n+O(\sqrt n)=k/2+O(\sqrt n)$ points of the tested part. The complementary score uses the rest. Each query uses both scores. The collection of queries can involve all the points.

Along increasing intensities these are rare labels. On size $k$ their iid probability is at most $2e^{-\theta/2+120000}/\Pi(N=k)=2^{-k+o(k)}$ by the central density bound and the factorial estimate $\log(k!)=k\log k-k+O(\log k)$. Thus the result is a conditional prediction advantage, or equivalently a covariance above $0.265\Pr(E)$. It does not give 26.5 percentage points of accuracy on a population where almost every example is negative.

This is a restriction on a particular test made of scores on overlapping configurations. Arbitrary functions of all proper subsets could simply reconstruct the original points. The result does not assert that one random half predicts the whole, or that the same prediction recurs after every deletion.

## 4. How much of the hierarchy must a test read?

### A square-root window

For a window of width $w$, denote by $h_{kl}(w)$ the chance that a uniform $k$-set and a fixed $l$-set have centered overlap at most $w$. For $w=o(n)$ self-comparisons are excluded eventually. In the fresh experiment, testing the chosen hit gives a lower bound and counting all hits gives an upper bound,

$$
f\min_{k,l}h_{kl}(w)
\ \le\ \Pr(\text{fresh rival})\ \le\
v\max_{k,l}h_{kl}(w).
$$

The extrema are over eligible sizes. This uses independence of the distinguished partition from the **entire** fresh list. There is no independence assumption within that list.

For $w/\sqrt n\to0$, both bounds tend to zero by the normal limit below. Thus $\limsup\Delta_n(w)\le0$. For $w/\sqrt n\to\infty$ with $w=o(n)$, Chebyshev and (2) give $\liminf\Delta_n(w)\ge0.55$. For $w=t\sqrt n$ with fixed $t>0$, the hypergeometric window probability tends uniformly to $h(t)=2\Phi(4t)-1$, where $\Phi$ is the standard normal CDF. Hence

$$
\liminf\Delta_n(t\sqrt n)\ge0.55-(1-h(t)).
$$

This describes a crossover scale for the **positive absence advantage**. The difference of two increasing detection curves need not itself be monotone.

For illustration suppose there is exactly one hit, uniformly distributed among balanced splits. The conditioned experiment has no rivals. The exact fresh probabilities are computed by counting half-sets.

| Points | Exactly centered | Within $\sqrt n/4$ of center |
|---:|---:|---:|
| 64 | 19.71% | 78.90% |
| 256 | 9.91% | 73.94% |
| 1024 | 4.98% | 71.20% |
| 4096 | 2.49% | 69.76% |
| Limit | 0 | 68.27% |

This is an illustration of the scaling law. It is not a proposed optimal encoder.

### Number of queries

Given the distinguished index in the fresh experiment, any specific eligible rival hits with probability at most $2^{-n+o(n)}$. All partitions with its side sizes are exchangeable and there are at least $\binom n l/2=2^{n-o(n)}$ of them, while $v<1.29$. A search testing at most $2^{(1-\epsilon)n}$ rival bits has vanishing fresh success for each fixed $\epsilon>0$. Even for adaptive search, condition on its independent random seed and follow its all-negative path until the first positive. A union bound on that path suffices.

Consequently the positive absence advantage requires exponentially many tests in this oracle model. A rule with direct access to the points, an algebraic shortcut, or additional score values is outside this lower bound. The witness is a collective property. It gives no efficient algorithm for learning a part.

### What the old examples detect

A cut on two regions has a unique decomposition on clouds meeting both regions. A test admitting only its cross-region pairs can have a large absence advantage. Such pairs form a bipartite graph and fail the [six-way requirement](PARITY_COVERAGE.md#4-six-parts-that-can-be-used-in-every-pairing).

Conversely, take the [two-type construction](PARITY_REUSE.md#2-a-fixed-family-with-two-types-of-parts) and list a fixed nonempty selection of its AA, AB and BB tiers. On collision-free addresses the rival indicators on a single input are independent of the distinguished hit, since they use different subset keys. Their probabilities depend only on sizes and tiers. The resulting response tends to zero, even though the reused core passes the six-way test. To control conditioning, collisions cost at most $2^n$ times their probability in the sum over hits, which still vanishes with the chosen resolutions and a nonvanishing tier volume. This observation concerns tier lists. For arbitrary rankings the previous uniform coverage theorem is the applicable exclusion.

## 5. Renormalization of the overlap experiment

### The limiting fresh curve remembers a matrix

For a realized fresh list of $m$ hits, choose representative sides $B_j$ of sizes $l_j$. Associate to each point $i$ a vector with coordinates

$$
z_{ij}=2(1_{\{i\in B_j\}}-l_j/n),\qquad
K_{jh}=\frac1n\sum_i z_{ij}z_{ih}
=4\left(\frac{|B_j\cap B_h|}{n}-\frac{l_jl_h}{n^2}\right).
$$

This is a positive semidefinite Gram matrix. Its diagonal tends to one. Changing an orientation flips the corresponding coordinate, with no effect on the absolute-overlap test. Uniformly reorder the list if necessary.

Conditional on this list and a distinguished size $k$, the signed standardized overlaps are

$$
T_j=\frac4{\sqrt n}\left(|A\cap B_j|-kl_j/n\right)
=\frac2{\sqrt n}\sum_{i\in A}z_{ij}.
$$

For fixed $m$ and $K\to K_*$ they converge jointly to a centered Gaussian with covariance $K_*$. Here is a direct derivation. Mark points independently with probability $p=k/n$, then if the count differs from $k$, add or remove a uniformly chosen subset of the needed size. The corrected set is uniform. Given the original count the added or removed set alone is uniform of its size $d$. Its sum of any centered coordinate has second moment $O(d)$ by sampling without replacement. Since $\mathbb E d\le\sqrt n$, the scaled correction vanishes in mean square.

Before correction the centered independent sum in direction $u$ has variance $4p(1-p)u^\top K u$ and summands bounded by $O_u(n^{-1/2})$. Expanding each characteristic function through second order and multiplying yields $\exp(-u^\top K_*u/2)$ in the limit, since the total cubic remainder is $O_u(n^{-1/2})$ and $p\to1/2$. This proof includes singular matrices. It gives the one-dimensional window limit uniformly by applying the argument to any sequence of eligible sizes.

The list length is tight since $\mathbb E m=v<1.29$. Pass to a subsequence on which the joint law of the length and Gram matrix converges, first at each bounded length and then by a diagonal argument. The fresh detection curve at $t\sqrt n$ has limit

$$
\boxed{\mathbb E_{m,K}\Pr_{G\sim N(0,K)}
       \{\min_{1\le j\le m}|G_j|\le4t\}.}
$$

An empty list contributes zero. For finite $t$ boundary atoms are absent since each marginal is standard normal. This yields convergence by truncation and the preceding conditional limit. No Gaussian law for the **hit-conditioned** overlaps has been assumed. The latter sample is biased toward compatible rows. Bounding its deviation from the fresh curve is precisely the inverse question.

### What pooling fixes

Pool $b$ independent standardized vectors by adding and dividing by $\sqrt b$. Conditional on one shared $K$, the characteristic function on every ray is fixed. If replicas instead draw their covariances independently, a mixture generally changes. In a direction with variance $v=u^\top K u$, the pooled conditional variance is the average of $b$ independent copies of $v$. Its variance shrinks by $1/b$, and the unconditional fourth moment falls by $3(1-1/b)\operatorname{Var}(v)$. Iteration converges to the Gaussian with the mean covariance at fixed dimension. For a random list length, condition on that length before pooling. Shared-covariance and independent-covariance pooling agree in law in every direction only if the covariance is constant almost surely at that length, using a consistent choice of coordinates.

This is the fluctuation analogue of [pooling conditional on a shared variable](PARITY_CRITICAL.md#preserving-a-shared-variable). Count means live at the Poisson scale, while centered overlaps live at the square-root scale. The fixed objects here are conditional fluctuation laws. This operation does not optimize or reapply a splitting rule to a pooled cloud.

### How this fits the original decision tables

The [deletion-consistent tables](PARITY_CONTINUUM.md#keeping-the-decisions-available-after-deletion) can recover the test without the original locations. At fixed intensity and root size $n$, attach independent Poisson completion clouds to a named root subset $e$. The fraction of completions on which the table selects $e$ as an endpoint converges to $X(e)/V$ for nonempty $e$. Use disjoint completion batches for all nonempty subsets of the root. This recovers the **joint** score array, including its correlations with the actual decisions. Every finite approximation is a readout of one larger table, hence unchanged in distribution by sampling a still larger table and restricting first. The limit gives the same property, with the score threshold applied after taking the limit in case of ties.

More formally, all mixed moments of these bounded scores times any fixed root-table indicator are probabilities of finitely many completion tests averaged over independent counts. They determine the joint law by polynomial approximation on a finite cube. Thus the score array can also be recovered in the compact closure by weak limits of these laws. The finite inequalities above were proved for ordinary rules. A strict advantage in the closure would already give ordinary competitors. No continuity of a discontinuous hit test at a tie or inheritance by every tied limit rule is needed.

This identifies what restriction preserves, how the rival overlap fluctuations rescale, and where a shared variable enters. The score is evaluated at the original intensity. Restriction to a smaller input does not change that intensity parameter or make the restricted rule optimal at the smaller scale.

## 6. A price-dependent inverse bound

Consider any sequence of nontrivial competitors at a fixed positive price as $\theta\to\infty$. In Section 1 take the two lower radii to be $\theta^{3/4}$ and $\theta^{1/4}$ and the upper radii to be twice these values. Then $d=o(1)$, the eligible side fractions tend to half and the [rare-split bound](PARITY_CONTINUUM.md#excluding-vanishing-split-rates) keeps $\sigma$ away from zero. Since $\lambda\sigma\le B(b)+o(1)$, $b$ is bounded away from zero too.

For $0<r<1$ put

$$
c=\frac{r}{1-e^{-r}},\quad
J_c(b)=\int_r^{\max(r,b)}-\log(c-x)\,dx,\quad
\Lambda(r)=\max\{B(r)/r,\ \log2-J_c(1)\}.
$$

If $\lambda>\Lambda(r)$ then for all sufficiently large intensities **some** count and threshold satisfy $f>c(1-e^{-v})$. Indeed the reverse inequality everywhere gives the same upper bound after count averaging. Since $c-r=ce^{-r}$, the weight in Section 2 works with $c$ in both places. Thus $\lambda b\le B(b)-J_c(b)+o(1)$. The right-hand function before the error is convex separately on $[0,r]$ and $[r,1]$. Above $r$ its second derivative is $1/b+1/(1-b)-1/(c-b)>0$. Bounding by the chords from the three endpoints gives the contradiction.

For these witness counts $r<v<L=\log(c/(c-1))$. The full rival experiment with windows much wider than $\sqrt n$ but $o(n)$ has limiting lower bound $\min(r,2/L-1)$ on the response. To check it, put $a=\min(r,2/L-1)$ and use concavity of $(2+v)c(1-e^{-v})-(2+a)v$ on $[r,L]$ as in (2).

### A stronger test at lower prices

Independently retain each eligible rival test with probability $s\in[0,1]$. Write $U(s)=1-\mathbb E(1-s)^M$ for fresh detection on the full list. In the hit-conditioned experiment absence among **all other** independently retained candidates has probability $U'(s)/v$. This follows by weighting a cloud with $M$ hits by $M/v$ and removing the distinguished hit. In the fresh experiment absence on the entire list has probability $1-U(s)$. Consequently

$$
f\le U(1)=1-e^{-v}+v\int_0^1 e^{-v(1-s)}
\left[\frac{U'(s)}v-(1-U(s))\right]\,ds.
$$

The identity follows by integrating the linear differential equation with $U(0)=0$. The integral weights have total mass $1-e^{-v}$. Thus some retention probability gives an absence advantage greater than $c-1$ before restricting to crossing rivals. Applying that restriction can only increase the conditioned absence probability. With $\sqrt n\ll w\ll n$ it increases the fresh absence probability by $o(1)$ by the hypergeometric tail and bounded $v$. This supplies a strictly positive inverse bound even when the unthinned estimate is weak.

For a critical window $t\sqrt n$, the fresh loss from discarding out-of-window hits is at most $L(1-h(t))+o(1)$ by the union bound. In the unthinned test the lower bound based on the chosen hit loses at most $1-h(t)+o(1)$. Hence the limiting inferior of the best response over retention probabilities is bounded below by

$$
\max\{0,\ \min(r,2/L-1)-(1-h(t)),\ c-1-L(1-h(t))\}.
$$

Zero is available by retaining nothing. The table gives conservative asymptotic bounds using explicit choices of $r$. The last column takes the broad-window limit. The continuous ratios in the preceding formulas are necessary conditions on competitors. They do not locate phase transitions.

| Price | $r$ | Required ratio $f/(1-e^{-v})$ above | Response lower bound |
|---:|---:|---:|---:|
| 0.125 | 0.25 | 1.130 | 0.130 |
| 0.25 | 0.35 | 1.185 | 0.185 |
| 0.40 | 0.55 | 1.300 | 0.364 |
| 0.50 | 0.69 | 1.384 | 0.560 |
| 0.60 | 0.80 | 1.452 | 0.715 |
| 0.65 | 0.90 | 1.516 | 0.857 |

As $r\uparrow1$, both terms of $\Lambda(r)$ tend to $\log2$ and the response lower bound tends to one. The bound describes how a surviving split branch would have to organize itself as the price approaches the full information budget.

## 7. Which reusable groups must also show the hierarchy?

There is a joint result if we accept a smaller response. Work asymptotically with $\lambda\ge1/2$ and the shrinking relative bands of Section 6. Section 1 still gives $b>0.95$ eventually since its error tends to zero. Call a count **strong** when at some threshold its chosen-hit probability exceeds $c(1-e^{-v})$, with $c$ from Section 6. All other counts are weak. Draw two independent parts from $q$ conditioned on the central class. Write $\alpha$ for the probability the pair is chosen for its union **and** its union count is strong. No list cutoff is imposed on this pair.

Let $m$ be the Poisson probability of weak counts and $w\le m$ the probability of a central chosen pair on weak counts. On that portion of the input law the rank charge is at least $mJ_c(w/m)$, by averaging the weak coverage bounds conditional on those counts. If $m=0$ take the charge to be zero. Put $j=J_c(1)$ and $L=-\log(c-1)$. The missing tail of the integral costs at most $L(m-w)$, giving

$$
mJ_c(w/m)\ge wj-(1-b)(L-j).
$$

Use the central product budget separately for strong and weak counts. The two available $Q$-masses are $x=\alpha q(C)^2$ and at most $y=(1-\alpha)q(C)^2$. Jensen and the rank charge bound the central log-score contribution by

$$
(b-w)\log\frac{x}{b-w}+w\log\frac{y}{w}-wj+(1-b)(L-j)
\le b\log\frac{x+e^{-j}y}{b}+(1-b)(L-j).
$$

The last step is the weighted log inequality. Use limits for zero masses. Combining with Section 1, for $L-j\le\log 20$ the term $g(1-b)$ absorbs the final error since $1-b\le0.05$. Therefore

$$
\lambda b\le b\log\!\big(2b[\alpha+(1-\alpha)e^{-j}]\big)+o(1),
\qquad
\liminf\alpha\ge\frac{e^\lambda/2-e^{-j}}{1-e^{-j}} .
$$

Apply the [weighted clique estimate](PARITY_COVERAGE.md#4-six-parts-that-can-be-used-in-every-pairing) to the graph of these chosen strong-count pairs.

| Price | $r$ | Pair density eventually above | Group | Probability above | Absence advantage at each union size |
|---:|---:|---:|---|---:|---:|
| 0.50 | 0.10 | 0.680 | Four parts, six pairs | 0.97% | 5 points |
| 0.60 | 0.20 | 0.815 | Six parts, fifteen pairs | 0.44% | 10 points |

The last column uses the retention test from Section 6. The group probabilities use independent draws from the **central conditional marginal**. Every pair in such a group is recovered and its input size supports a rival-suppression experiment. Its particular union need not hit the threshold witnessing that experiment. Thresholds and retention probabilities may differ across sizes. This is weaker than a common test certifying all the individual unions.

## 8. What remains to establish

[Iterating inverse coverage](PARITY_RECURSION.md) extracts a common list whose members predict one another under repeated balanced refinement. The resulting depth grows logarithmically. An experiment with a hidden level distinguishes the information in the hierarchy from the dependence charged by the decision problem.

The inverse condition forces a relation between the event that a large part qualifies and an aggregate of scores on recombinations of its fragments. The strongest half-nat response and the six-way test could still be witnessed by different parts of the distribution. A sharper joint result would put strong suppression on the edges themselves. Another question is whether the score hierarchy can compress the exponential search into a smaller state that survives repeated restriction.

### Reproduction and scope

```sh
lake build Rati examples
python3 -B examples/parity_inverse.py
```

[Inverse.lean](../Rati/Condensation/Inverse.lean) proves the finite list counts, weighted observation bounds, rank comparison, scalar exclusion and response estimates, variance bound, discounted product budget and Gaussian pooling identity. [The verifier](../examples/parity_inverse.py) checks the constants with outward decimal arithmetic, enumerates small lists and overlap laws, and computes the example with integer binomial coefficients. The Poisson reduction, conditional experiments, asymptotic and compactness arguments, and Gaussian limit are mathematical proofs outside Lean.
