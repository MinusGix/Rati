# Iterating inverse coverage

**A dense competitor forces a recursive hierarchy of tests.** One can keep a common set of candidate splits so that every candidate is predictable from others in the set. Each step approximately halves every cell of the preceding refinement. This continues for $(1-o(1))\log_2 n$ steps on $n$ points.

The recursion partitions the original points into increasingly fine intersections. Each new score still recombines fragments into a part of size about $n/2$. We have not shown that a good rule on $n$ points induces good rules on isolated inputs of sizes $n/2,n/4,\ldots$.

**What does the hierarchy cost?** The answer depends on which information is being measured.

| Experiment | Information |
|---|---|
| Hide the level containing the unique selected hit | The nested answers recover the level exactly, carrying $\log d$ nats at depth $d$. |
| Follow a random branch from a fixed root | After the first rival test, the additional divergence between the chosen and independent laws is at most $2\epsilon_n$ times their original divergence, with $\epsilon_n\to0$. |
| Hide the level again, using independent parts sampled at the same counts | A competitive rule forces even this experiment to convey $\Omega(\log d)$ information about the level. |

So the hierarchy has a growing information requirement, but the two outputs can carry information about the level even when sampled independently at the given sizes. The decision problem charges the divergence **between** the joint and product laws. Counting the information about the level once per output would give the wrong charge.

**Unrestricted re-entry remains open.** The last experiment gives a sufficient obstruction to a dense phase. The [spatial example](#7-a-hierarchy-with-bounded-endpoint-information) explains why the number of levels alone cannot prove return.

## 1. What the first inverse theorem supplies

Use the [inverse coverage model](PARITY_INVERSE.md). We study deterministic rules with a fair final orientation, at price $1/2$ and intensity $\theta\ge4\cdot10^{12}$. Suppose the rule splits with positive probability and ties or beats W, which sends the whole word to one reader. Write $P$ for the joint law of the ordered parts, $q$ for either marginal and $Q=q\otimes q$. Then

$$
I=D_{\rm KL}(P\|Q)<0.219.
$$

The [common threshold result](PARITY_INVERSE.md#2-find-a-common-threshold-and-many-counts) supplies witness counts of total Poisson probability above $0.01$. Fix any such count $n$ and give the points random names independent of their locations. The candidates are unordered bipartitions of the names. Candidate $i$ hits if both parts are central and the product score exceeds the threshold. Centrality requires each size to be within $40000\sqrt\theta$ of $\theta/2$ and each log density to be within a fixed band about $\theta/2$. Denote the hit event by $H_i$, its probability by $p_i$, the expected list size by $v=\sum_i p_i$, and the probability that the rule chooses a hit by $f$. All probabilities here are conditional on count $n$, with fresh iid locations.

$$
f>1.38(1-e^{-v}),\qquad 0.68<v<1.29,\qquad v-f<0.29 .
$$

For the last inequality maximize $v-1.38(1-e^{-v})$ at the endpoints by convexity. Discard indices of probability zero. The probabilities are constant within size classes by exchangeability. Sizes on both sides lie in $[0.48n,0.52n]$, so every class has at least $n$ members and $p_i\le v/n<1/2000$.

The earlier result gives a large response **on average**. Iteration needs a response at every node we might visit. This is why we first change the list.

## 2. A single core that works at every node

Write $m(S)=\sum_{i\in S}p_i$ and $U(S)=\Pr(\bigcup_{i\in S}H_i)$. Choose a sublist $C$ maximizing

$$
U(S)-c(1-e^{-m(S)}),\qquad c=1.38 .
$$

The full list gives a positive value. Therefore $C$ is nonempty and, since $U(C)\le\min(m(C),1)$, we again have $0.68<m(C)<1.29$ and $U(C)>0.68$. The choice is made before sampling locations. The maximizing set need not preserve permutation symmetry.

Fix **any** $i\in C$. Put $m=m(C)$, $p=p_i$, $u=U(C)$ and $w=U(C\setminus\{i\})$. Deletion cannot increase the objective, giving

$$
u-w\ge c e^{-m}(e^p-1)\ge c e^{-m}p.
$$

The probability of no other core hit conditional on $H_i$ is $(u-w)/p$. The fresh probability is $1-w$. Using $w\ge u-p$,

$$
\boxed{\frac{u-w}{p}-(1-w)> c-1-p>0.379.}
$$

If we remove rivals of total hit mass $\eta$, the fresh absence probability rises by at most $\eta$ and the conditional absence probability cannot fall. The response therefore remains above $0.379-\eta$. No conditional independence is involved. This one-sided stability is what makes recursion possible.

There is also plenty of mass from actual decisions. A core hit that fails to be the unique selected core hit witnesses at least one unselected hit in the full list. Consequently

$$
a_n:=\Pr(\text{the rule selects the unique core hit}\mid n)
\ge U(C)-(v-f)>0.39.
$$

Thus we can use either the weights $p_i/m$ or the probabilities $a_i/a_n$, where $a_i$ is the probability of selecting $i$ as the unique core hit at count $n$. Both are dominated pointwise by $p_i/0.39$. The latter distribution need not give every index positive mass.

## 3. The recursive construction

Let $L=\log n$ and set

$$
d=\left\lfloor\log_2(n/L^7)\right\rfloor,\qquad
\delta=\frac1{10L^2},\qquad
\epsilon_n=100n^5\exp(-L^3/100).
$$

The formulas use natural logarithms except for the base-two depth. Here $L\ge28.9$, $d\ge7$, and $\epsilon_n<e^{-90}$. These are conservative sufficient bounds.

Start with the one cell of all names and $T_0=C$. At step $s=1,\ldots,d$ choose any $i_s\in T_{s-1}$ and split each current cell by that partition. Let $\mathcal P_s$ be the resulting cells. For a candidate $j$ with representative side $A_j$ of size $k_j$, retain it in $T_s$ exactly when it was in $T_{s-1}$ and

$$
\left|\frac{|A_j\cap B|}{|B|}-\frac{k_j}{n}\right|
\le s\delta\qquad\text{for every } B\in\mathcal P_s .
$$

Either representative gives the same test. In particular $i_s$ drops out, since its fraction on each new cell is zero or one. Every child is itself a possible parent. All choices and lists along a path use only the names and the population statistics, independently of the particular locations being tested.

**Recursive inverse theorem.** For every admissible history through step $s\le d$,

1. There are $2^s$ cells, each of size between $n/2^{s+1}$ and $2n/2^s$.
2. The omitted mass $m(C\setminus T_s)$ is at most $\epsilon_n$. In particular the next list is nonempty.
3. Suppression of hits in $T_s$ by the parent at this step satisfies
   $$
   \Pr(\text{no hit in }T_s\mid H_{i_s})-
   \Pr(\text{no hit in }T_s)>0.37 .
   $$

The conditional probability at a node conditions on **that node's** hit. The statement does not require all ancestor hits on the same sample. Indeed a unique core hit excludes all the others. The child events are genuine hits in the original model. Substituting a noisy Boolean prediction for each child and propagating errors up a circuit is a different problem.

### Proof of the size and mass bounds

The size conditions imply $n\ge0.96\theta$ and $|k_j/n-1/2|\le41000/\sqrt n$. Each split therefore takes a fraction $1/2\pm\gamma$ of each existing cell, where $\gamma=41000/\sqrt n+d\delta$. At the first step the size bound alone suffices. We have $2d\gamma<1/2$. To check it, let $D(L)=(L-7\log L)/\log2$. The product $D(L)e^{-L/2}$ decreases and $D(L)/L$ increases on this range. Up to $L=40$, use $41000D(L)e^{-L/2}<0.18$ and $D(L)/L<0.52$. Above 40 use $0.005$ and $1/\log2$ respectively. Bernoulli's inequality and $(1+2\gamma)^d\le e^{2d\gamma}$ prove the first claim. In particular every cell has size at least $L^7/2$.

For any fixed cell $B$, a uniformly named $k$-set has probability at most

$$
2(n+1)\exp(-2|B|\delta^2)\le 2(n+1)\exp(-L^3/100)
\tag{1}
$$

of missing its expected fraction by more than $\delta$. Generate independent Bernoulli labels of mean $k/n$ and condition on exactly $k$ successes. That count is a mode, with probability at least $1/(n+1)$. Before conditioning, the centered log moment generating function for one label has second derivative at most $1/4$ (the variance of a tilted Bernoulli), so it is at most $t^2/8$. Optimizing the exponential tail bound gives (1).

Apply (1) to a fixed history. The sum of the original $p_j$ over failures is bounded by $v$ times the worst failure probability by size, since the **full** weights are exchangeable. There are fewer than $2n$ cells across all levels. The union bound is smaller than $\epsilon_n$, including the discarded parents. This proves the second claim without assuming symmetry of the core. Section 2 then proves the third claim.

This is uniform in the history because the same deterministic estimate works for each fixed history. It is not a union bound over exponentially many histories chosen from a realized cloud.

### What the iterations see

At depth $s$ a score uses about half of **every** one of $2^s$ cells. Intersections get smaller by a factor of about two per step, down to a polylogarithmic number of points. Yet an endpoint is still assembled from about half the original names. The [one-part replacement argument](PARITY_INVERSE.md#a-predictor-for-one-rare-part) applies at every node, giving a one-part prediction gap above $0.185$ in a suitable context. The contexts can vary by node.

The structure is a hierarchy of recombinations. The same rare configurations participate in many branches. There is no conclusion that a cell alone is a concept, that it carries an optimal decision at its own intensity, or that this large family of tests has an efficient implementation.

### The hierarchy at the union sizes of reusable groups

The extraction also iterates the [price-dependent group result](PARITY_INVERSE.md#7-which-reusable-groups-must-also-show-the-hierarchy). For any fixed $0<r<1$, put $c=r/(1-e^{-r})$. At a count satisfying $f>c(1-e^{-v})$, maximize the same excess with this $c$. Now

$$
r<m(C)\le v<\log(c/(c-1)),\qquad
\text{response at every core index}>c-1-\max_i p_i.
$$

Indeed the first inequality follows by strict concavity of $c(1-e^{-v})$ and its intersection with the diagonal at $r$. The others follow by the same volume and deletion arguments. For the asymptotic size bands in that result the size bias is $O(n^{-1/4})$, so $d$ times the bias still tends to zero. The mass discarded by the cell tests is $o(1)$ by (1) with $v$ bounded. Thus at every such count, every level has response at least $c-1-o(1)$.

In particular along competitive sequences at half a nat there are groups of **four** mutually reusable parts whose six union sizes each support a logarithmic hierarchy with response above five percentage points ($r=0.1$). At price $0.60$ there are groups of **six** with all fifteen union sizes supporting response above ten points ($r=0.2$). This links the two kinds of structure at the level of counts. The individual group edges need not belong to the extracted cores. The stronger selected-mass and information bounds below use the original half-nat witnesses of Section 1.

## 4. Following a root costs little beyond the first test

Let $B_s$ be the bit recording whether $T_s$ contains at least one hit. The bits can only go from one to zero. A single path has at most $d+2$ possible strings $B_0,\ldots,B_d$. There is a much stronger statement for a random continuation of a fixed root.

Fix $n$ and $i_1\in C$. Draw the remaining indices independently from either weight distribution in Section 2, then condition on the entire path being admissible. The path is public. For **every** fixed input cloud,

$$
\Pr_{\rm path}(B_1\ne B_d)\le\epsilon_n .
\tag{2}
$$

To see this, if $B_1=1$, fix one hit $j\in T_1$ before drawing the continuation. Whenever the next split divides a cell, require the fraction of $A_j$ in each daughter to differ from its fraction in the mother by at most $\delta$. Success through step $s$ keeps $j$ in $T_s$, by the slack $s\delta$. If $B_1=0$ the string is already constant.

Here are details controlling selection bias. Under a uniform split at a given size, conditional on the daughter size within a fixed mother, that daughter is uniform in the mother. The hypergeometric count of points from $A_j$ has the same law as counting a uniform marked set of the mother's given composition in a fixed daughter. Thus (1) applies again when the daughter has size at least $L^7/2$. We need this only on admissible steps. Weighting by either path distribution multiplies the uniform bound by at most $v/0.39<4$, by domination before summing over sizes. This argument also bounds failure of admissibility for the next split, testing the cells of the current prefix and all earlier prefixes. It works for both orientations.

In the independent proposal, bound the first failure at each step given a successful past. Fewer than $4n$ cell tests per step and at most $n$ steps cost at most $32n^2(n+1)e^{-L^3/100}$ in total. Conditioning on admissibility costs a factor below two. This proves (2). The unconditional proposal with a random first index also has rejection probability at most $\epsilon_n$. The estimate for every input in (2) is essential because an information comparison can put great weight on inputs rare under the fresh law.

### Divergence of the transcript

At a fixed root take any two input laws $R,S$ with finite $D(R\|S)$. Write $Y$ for the public continuation and $B_1,\ldots,B_d$. Then

$$
0\le D(R_Y\|S_Y)-D(R_{B_1}\|S_{B_1})
\le 2\epsilon_n\big[D(R\|S)-D(R_{B_1}\|S_{B_1})\big].
\tag{3}
$$

The lower bound is data processing. For the upper bound, work separately on each fiber of $B_1$. Using the same public continuation for two inputs in that fiber, the transcripts agree except on path probability at most $2\epsilon_n$ by (2). Every output event therefore has conditional probability $h(x)$ with oscillation at most $2\epsilon_n$ across the fiber.

For completeness, if a signed measure $\mu$ has nonpositive total mass, subtract $\inf h$ before integrating. This gives $\int h\,d\mu\le 2\epsilon_n\mu^+(\Omega)$. Take the supremum over output events. For conditional probability laws $R',S'$ on the fiber, apply this to $\mu=R'-tS'$ for $t\ge1$ and $\mu=tS'-R'$ for $t\le1$. Integrate the bounds against $dt/t$. The identity

$$
x\log x-x+1=\int_1^\infty (x-t)_+\,\frac{dt}t+
\int_0^1(t-x)_+\,\frac{dt}t
$$

gives contraction of KL divergence by $2\epsilon_n$. Combining fibers by the chain rule proves (3), including when the observer sees the random path.

For the decision objective, apply this conditional on the count and the distinguished partition of the named outputs under $P,Q$. Those statistics can be included in the transcript. Outside the supported roots output a constant after the statistics. On supported roots use exactly the same continuation kernel for both laws. Random naming preserves divergence because it is a common randomization and the original ordered parts can be recovered by forgetting names. Thus the total additional divergence of these later answers is at most $2\sup_n\epsilon_n\, I$. This tends to zero for competitive sequences.

This controls **the nested existence answers**. It places no such upper bound on the information revealed by publishing every candidate hit, every score, or the internal state of a physical encoder.

## 5. Hiding a level forces growing information

Change the sampling experiment. First draw an admissible path by taking $d$ independent indices with probabilities $a_i/a_n$ and conditioning on admissibility. Then choose a uniform hidden index $K\in\{1,\ldots,d\}$ independently of the path. Generate a cloud conditional on the actual decision selecting $i_K$ as the **unique core hit**. These conditional laws exist at every index used in the proposal.

Now $i_K\in T_{K-1}$ and $i_K\notin T_K$. Nesting and uniqueness give

$$
B_s=1_{\{s<K\}}\quad (0\le s\le d).
$$

The transition position determines $K$ without error. In particular

$$
I(K;B_0,\ldots,B_d\mid n,\text{path})=\log d=\log\log n+O(1).
$$

Even without assuming a selected unique hit, sampling the cloud conditional only on $H_{i_K}$ gives correct decoding by this transition whenever $i_K$ is the sole core hit, with probability above $0.379$ by Section 2. If a decoder is correct with probability $p$, the error bit costs at most $\log 2$ nats and a wrong answer leaves at most $d$ possibilities. The same conditional information is therefore at least $p\log d-\log 2$.

The exact code uses real selected decisions. Its source event at each witness count has probability above $0.39$ before choosing a distinguished index. The individual indices are rare. In this experiment the path and input are correlated through the hidden level. The fixed-root experiment of Section 4 used a continuation independent of the input. This is why its later answers could carry so little new divergence.

| $n$ | Guaranteed depth $d$ | Bits in the hidden level |
|---:|---:|---:|
| $2^{42}$ | 7 | 2.807 |
| $2^{64}$ | 25 | 4.644 |
| $2^{128}$ | 82 | 6.358 |
| $2^{256}$ | 203 | 7.665 |

These are values of the depth formula **if the count is a witness**. The theorem does not prescribe the exact witness counts.

## 6. Independent outputs must support the code too

Could the growing information about $K$ force $I$ to diverge? The product law itself is required to carry some of it.

Add random names to the ordered parts. Write $T=(n,i)$ for their total count and unordered partition of names. Let $A$ mean that $n$ is a witness, and that $i$ is the unique core hit. Under $P$ the distinguished pair is always the actual decision, so $a=P(A)>0.01\cdot0.39=0.0039$. Under $Q$ we do **not** require that the rule selected $i$. Conditional on $T$, $Q$ samples independent parts at the prescribed sizes, with the names assigned accordingly. Orientation is immaterial. Put

$$
p_t=P(A\mid T=t),\qquad q_t=Q(A\mid T=t),\qquad
\bar q=\mathbb E_{T\sim P(\cdot\mid A)} q_T .
$$

The chain rule and the binary event bound imply

$$
I\ge\mathbb E_{P_T}D_{\rm KL}(\mathrm{Bern}(p_T)\|\mathrm{Bern}(q_T))
\ge -h(a)-a\log\bar q,
$$

where $h$ is binary entropy in nats. For the second step drop the nonnegative cross-entropy of the failure term, use concavity of $h$ and apply Jensen under $P(T\mid A)$. Thus

$$
-\log\bar q\le 0.219/a+1-\log a<63.
$$

We used $h(a)\le a(1-\log a)$. The constants are intentionally loose.

Sample the count according to $P(N\mid A)$, the path and hidden level as in Section 5, and the input from $Q$ given $T=(n,i_K)$. Before rejecting invalid paths, the sampled $(n,i_K)$ has exactly law $P(T\mid A)$. Conditioning on admissibility separately at each count changes an average success probability by at most $\sup_n\epsilon_n<e^{-90}$. Hence the transition decoder succeeds with probability greater than $e^{-63}-e^{-90}>e^{-64}$ even using the product law.

Writing $d_{\min}$ for the smallest depth on the witness counts, this proves

$$
I_Q(K;B_0,\ldots,B_d\mid n,\text{path})\ \ge\
e^{-64}\log d_{\min}-\log 2 .
$$

The subscript means the **conditional product experiment** just defined. It does not assign a preexisting hidden index to an unconditional pair of independent outputs. The bound is meaningful asymptotically and extremely weak numerically. All witness counts are $\theta+O(\sqrt\theta)$, so the right side grows as $\Omega(\log\log\theta)$.

**A new route to re-entry.** If the conditional product experiment for every putative competitive sequence has level information $o(\log\log\theta)$, that class must return to W. A direct vanishing bound on transition decoding success would suffice too. Independence of the two draws given their sizes does not imply either bound. The observer inspects their recombinations and the two draws are placed in the named slots of a hidden partition.

## 7. A hierarchy with bounded endpoint information

Here is a check on the proposed additive-cost argument. At each large intensity take the [two-region cut](PARITY_COVERAGE.md#2-a-sharp-construction-for-cloud-first-hits) with regional means $\theta/2-4$ and $\theta/2+4$. Given $\theta$ these are fixed regions. Use the cut rule and a score threshold $Z>0.49$ on central pairs. The nonempty cross pair scores $1/2$, the small-region pairs score $e^8/2$, and the large-region pairs score $e^{-8}/2$. All pure nonempty labels meet the log-density band.

For $|n-\theta|\le2\sqrt\theta$, the two regional counts are binomial complements with means $\theta/2+O(\sqrt\theta)$ and variance at most $n/4$. The central size bands of Section 1 give $f>0.99$ eventually by Chebyshev. At most one cross candidate is present. Extra candidates require all points in the smaller region. Their conditional expected count is at most

$$
2^{n-1}(1/2-4/\theta)^n\le e^{-8n/\theta}/2<0.001
$$

eventually. Thus $v\le1.001$ and the threshold passes $f>1.38(1-e^{-v})$. Sections 2–5 apply directly.

The endpoint mutual information is at most $\log 2$ at **every** intensity. Conditional on the fair orientation bit, the two restricted Poisson clouds are independent. The two outputs therefore share at most the entropy of that bit. As intensity diverges each nonempty part reveals its region and hence its orientation, so the information tends to $\log 2$. This example loses at half a nat and fails the [six-way compatibility requirement](PARITY_COVERAGE.md#4-six-parts-that-can-be-used-in-every-pairing). It refutes a universal cost proportional to depth for the recursive tests alone. It does not refute unrestricted return.

## 8. Relation to concept renormalization

One step refines every current cell and keeps the candidates that approximately bisect its daughters. The surviving list is part of the state. A single split or just the number of cells would discard which alternative decompositions can be used on the next step. The earlier [overlap fluctuation law](PARITY_INVERSE.md#5-renormalization-of-the-overlap-experiment) describes a window of order $\sqrt n$ about the mean overlap. Here a wider tolerance is needed in the proof to preserve nearly all candidate mass **simultaneously** across an increasing number of cells. We have not proved a critical-width hierarchy at all depths.

The [decision tables](PARITY_CONTINUUM.md#keeping-the-decisions-available-after-deletion) can supply the scores for this procedure by independent completion tests at the original intensity. For finite $n$ the core optimization uses their joint hit law. The maximizer can be chosen in a fixed order of the named partitions. The core itself need not commute with deletion or be unique. Scale consistency of the ambient table does not make this recursion a fixed point of the optimizer.

[Independent hierarchies and latent cuts](PARITY_LATENT.md) sharpens this question. A dense competitor must support simultaneous decoding on three unions of independently drawn parts. The follow-up also improves the product success guarantee to 12% using a different root selection, and proves a linear information cost for a shared cause that makes the parts independent.

## Reproduction and scope

```sh
lake build Rati examples
python3 -B examples/parity_inverse.py
python3 -B examples/parity_recursion.py
```

[Recursion.lean](../Rati/Condensation/Recursion.lean) proves core extraction by finite optimization, the deletion and filtering inequalities, selected uniqueness counting, cell bounds, the depth decoder, the signed-measure inequality on finite sets and the scalar transfer bound. [The verifier](../examples/parity_recursion.py) checks constants, enumerates an example with a redundant candidate, and verifies decoding on a binary cube. The concentration, probability-space and information-theoretic arguments linking the lemmas remain mathematical proofs outside Lean.
