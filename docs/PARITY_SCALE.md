# Coarse graining shared concepts

**What does a parent have to remember about its children?** For a group that moves together, one bit of state suffices if the decision requires a completely correct word. A reader who can tolerate one error needs three states. Both reductions are exact even when the original encoder can inspect the microscopic disagreement pattern.

A second question is whether such groups emerge on their own. Five bits already provide a counterexample to a universal tree of fixed groups. At large sizes there is a positive result. With fixed independent noise and a positive price per incorrect word, every optimal rule eventually sends all the disputed coordinates to the same side with probability approaching one.

This continues the [four-bit experiment](PARITY_PHASE.md). All costs use natural logarithms. The two readers have words $B$ and $C=B\oplus D$, with $B$ uniform and an independent disagreement mask $D$ of iid Bernoulli-$p$ bits, $0<p<1/2$. The joint encoder sees both words, respects exchange of readers and simultaneous bitwise translation, and preserves agreements. We retain exact decoding by the private slots. As before, the errors $E=S\oplus B$ and $F=S\oplus C$ are exchangeable disjoint subsets with union $D$. We minimize
$$
H(E)+\lambda R,\qquad \lambda\ge0,
$$
where a reader predicts the shared word $S$ from its report. The error law is independent of that report, so we may optimize over a fixed correction $z$, with failure probability $\Pr(|E\oplus z|\ge k)$. Copying uses $z=0$. The price is per failed **word**, independent of length.

## 1. An exact transformation of the optimization problem

Fix a partition into blocks. Call a block **coherent** if, whenever it contains disagreements, all its disputed coordinates go to the same reader. The choice can still depend on every other block. Coherence is a constraint on a rule, not a claim that the unrestricted optimum obeys it.

For copying with threshold $k$, replace each block $i$ by
$$
T_i=\min(k,|D_i|).
$$
A coarse encoder sees the $T_i$, splits the active blocks between the readers with the same exchange symmetry and outputs an error record $J$. Each $J_i$ is either zero or the entire $T_i$. The downstream failure is $\sum_i J_i\ge k$. Then
$$
\boxed{\min_{\rm coherent}\big[H(E)+\lambda R\big]
=\frac12\sum_i[H(D_i)-H(T_i)]
+\min_{\rm coarse}\big[H(J)+\lambda R\big].}
$$
The minimum on the left permits arbitrary inspection of the original patterns. There is no hidden requirement that the fine encoder first forget the microscopic state. The same identity holds for any independent block laws and any loss determined by the coarse input and the selected classes.

For a fixed nonzero correction, refine each class to record whether the block is active and its capped distance from the correction if assigned to the reader. The distance when unassigned is known. This gives the same reduction for that predictor. Optimize over corrections separately. Merely using the copying formula for every prediction problem would require justification.

### Why microscopic inspection cannot beat this bound

Draw the classes first. Independently prepare a table $U$ with one entry $U_{ic}$ for each positive-probability nonzero class of each block. An entry is a potential fine pattern sampled from the law of $D_i$ conditioned on $T_i=c$. Prepare all entries independently, even for unused classes. Read the entry corresponding to each realized class. This gives exactly the original product law.

1. Conditional on any table, the fine rule induces a legal coarse rule. Given $U$, the records $E$ and $J$ determine one another. Hence $H(E\mid U)=H(J\mid U)$, and the conditional entropy plus conditional expected loss is bounded below by the coarse optimum.
2. Observing $E$ reveals exactly the selected entries and their indices, and may give clues about the remaining entries through the routing choices. Define a reference posterior $\rho_E$ that fixes the revealed entries and leaves the others independent with their priors. The entropy identity is
   $$
   H(E)=H(J\mid U)
   +\mathbb E\log\frac{\rho_E(U)}{\Pr(U)}
   +\mathbb E_E D_{\rm KL}\!\left(\Pr(U\mid E)\,\|\,\rho_E\right).
   $$
   The middle term is the expected sum of the surprisals of the selected entries. Exchange gives each active block probability $1/2$ of being selected, conditional even on its fine input and the rest of the table. Thus this term is exactly $\tfrac12\sum_i H(D_i\mid T_i)$. The last term is nonnegative.
3. Lift an optimal coarse rule by ignoring the table when routing. Unselected entries then retain their independent priors given $E$. The divergence vanishes and the lower bound is attained.

This gives a diagnostic for compression. The price of an arbitrary routing policy above the optimum splits into its average conditional suboptimality and the extra information it leaks about unselected details.

[Scale.lean](../Rati/Condensation/Scale.lean) proves the reference-posterior decomposition, lower bound and equality condition on finite laws. The independent-table construction and identification of the offset above are mathematical applications.

### Iteration and the flow of the loss

For a block of $b$ iid bits, let $r=1-p$. The exact-word transformation sends
$$
p\longmapsto q_b=1-r^b,\qquad
\text{offset per block}=\tfrac12[b h(p)-h(q_b)] .
$$
The flow adds in the variable $-\log(1-p)$. Blocking by $b$ and then $c$ gives $q_{bc}$, and the offset telescopes. The fixed points are zero and one. Any positive activity flows to one under repeated blocking by a factor greater than one. A coarse activity rate can exceed $1/2$ even though the raw flip rate cannot. The four-bit phase certificate is used only in its stated domain.

For one tolerated fault let $(a,v)$ denote the probabilities of zero and exactly one disagreement, respectively. The remaining mass is $1-a-v$. The merge law is
$$
(a,v)\star(a',v')=(aa',\,av'+va').
$$
For $b$ equal leaves, $(a,v)=(r^b,bpr^{b-1})$. The offset for merging two states is half the decrease in their summed entropy. Lean checks associativity, commutativity and the telescoping charge. More generally the state is the probability generating polynomial with all powers $x^j$ for $j\ge k$ identified with $x^k$. Multiplication gives capped convolution. This defines a renormalization operation on the source law, decision statistic and entropy baseline together.

If the parent is artificially limited to the active/inactive flag and the groups are equal, let $N$ be its number of assigned active groups. A one-fault-tolerant loss then becomes
$$
(1-\alpha)\Pr(N\ge1)+\alpha\Pr(N\ge2),\qquad
\alpha=\frac{bpr^{b-1}}{1-r^b}.
$$
The effective weight flows toward the any-error loss. This projection can miss better policies. The three-state theory retains the distinction between a light group (one disagreement) and a heavy group (at least two).

**Tree shape.** Regrouping the same coherent leaves without changing the final partition cannot affect the answer. A scalar entropy plus a capped distribution suffices. A hierarchy becomes substantive when a parent may break a child apart in some contexts, when different levels have their own losses or when the noise is correlated. A tree of always-coherent merges alone cannot explain every emergent grouping.

## 2. What actually emerges at five bits?

At the selected $p=0.2272$, **without any imposed blocks**, the optimal rule at $\lambda=0.148$ for either decision is described by a small directed graph. For example, choose
$$
1\leftrightarrow2,\qquad 3\leftrightarrow4,\qquad 5\to1 .
$$
On two disagreements, split them. On one, three or five disagreements, give them all to one reader. On four disagreements, find the sole position $i$ where both reports agree. Separate the disputed bit named by its arrow $i\to j$ from the other three. In every case assign the two parts with a fair coin.

The agreeing bit determines the **role** of a disputed bit even though it contributes no error itself. With agreement at 1 or 2 the same triple 345 recurs. Reusing the triple concentrates the error law. The same happens for 3 and 4. These are not fixed groups of coordinates that must move together. Every pair can be separated on a double disagreement.

There are $5\cdot3\cdot4=60$ versions, choosing the extra vertex, the matching on the other four and the target of the extra arrow. At this noise rate the complete price schedules are:

* **Any error.** The arrow rule has entropy about 1.64339128 and failure probability 0.48645105. Above $\lambda_*=0.45511977083734\ldots$ the optimum takes the whole word from a single reader. Both types win at equality.
* **Two or more errors.** The arrow rule remains optimal for every price. It simultaneously minimizes entropy and attains the pointwise risk floor. For at most two disagreements both readers can be within one mistake. From three up, at most one can be, and this rule always keeps one within range.

For exact prediction, any nonzero correction has success probability at most $p/2$, since a specified bit must be wrong. This loses to copying under the arrow rule. For tolerance, the distance argument applies to any correction since $E$ and $F$ have distance $|D|$. At $p=0.45$ and zero price the ten fixed partitions into two and three bits win instead. These two noise rates do not locate all five-bit transitions.

### How the finite certificate works

[parity_five.py](../examples/parity_five.py) covers all $2^{49}$ allowed vertices. A vertex chooses one unordered split of every nonempty disagreement pattern, and strict concavity of entropy reduces the search over randomized kernels to such vertices as in the [four-bit proof](PARITY_PHASE.md). Classify the ten double decisions as a graph up to permutation. This leaves 34 graphs. Branch on the triples, quadruples and full set.

If an error atom already has mass $c$, let $u$ be the sum of all remaining pattern contributions that could land there. On $[c,c+u]$, replace $-x\log x$ by its chord. This underestimates entropy including at $c=0$. The resulting linear objective can be minimized independently for each unassigned pattern. We discard a branch only when this lower bound strictly exceeds the cost of a known feasible rule. Atom counts are integers with common denominator $2\cdot625^5$ for the first noise rate. The logarithm and slope bounds round outwards.

The zero-price proof visits 2,378 nodes. The proof at the analytically specified crossing of the arrow and whole-word lines visits 10,510. The verifier encloses that crossing between 0.4551197708373394 and 0.4551197708373401. The price-interval lemma in [Phase](../Rati/Condensation/Phase.lean) covers the gap between these checks. Beyond the crossing the whole-word rule minimizes exact failure on each disagreement pattern. The 45% check visits 330,798 nodes.

## 3. Coherent groups at larger sizes

Fix two **prescribed** blocks of $b$ bits each, still at 22.72% noise. Use **split** to take one block from each reader and **whole** to take both from the same reader. On a single active block the two rules have the same law. For tolerance two conditional rules also occur.

* **Heavy only** takes both together exactly when both blocks are heavy. Otherwise split.
* **Except light pairs** takes both together unless both are light. On two light blocks splitting prevents any reader from losing two bits.

| Bits per group | Total bits | Exact-word switch from split to whole | One-fault-tolerant schedule as price rises |
|---:|---:|---:|---|
| 2 | 4 | 0.285913 | Split → 0.768677 → heavy only |
| 4 | 8 | 0.234776 | Split → 1.060690 → heavy only |
| 6 | 12 | 0.175305 | Split → 1.193626 → heavy only |
| 7 | 14 | 0.147542 | Split → 0.780891 → whole → 1.255183 → except light pairs |
| 8 | 16 | 0.122488 | Split → 0.389633 → whole → 1.646776 → except light pairs |
| 10 | 20 | 0.081728 | Split → 0.158221 → whole → 2.460110 → except light pairs |
| 11 | 22 | 0.065906 | Split → 0.110478 → whole → 2.876664 → except light pairs |
| 16 | 32 | 0.020677 | Split → 0.024463 → whole → 5.022269 → except light pairs |
| 32 | 64 | 0.000362 | Split → 0.000364 → whole → 12.311912 → except light pairs |
| 64 | 128 | 0.000000095 | Split → 0.000000095 → whole → 27.699682 → except light pairs |

At 0.148 nats per failure the first switch to whole occurs at $b=7$ for exact recovery and $b=11$ for tolerance. The high-price rule under tolerance distinguishes light and heavy blocks. A single active flag cannot implement it.

**A nested example.** Start with eight bits. If only four prescribed pairs must remain coherent, the parent solves the four-bit problem at $q_2=0.40278016$. At zero price it employs the singleton rule A. If pairs of pairs must themselves move together, the parent instead has two blocks of size four and splits them. The first constraint admits all encoders satisfying the second. Its optimum is strictly better at zero price because no optimal A rule keeps any particular two of its four children together on every input.

### Why the table remains small

For exact recovery, $a=(1-p)^b$ and $q=1-a$. The two coarse atoms are inactive and active. When both are active there are only two choices. The two-bit proof gives the entropy difference and the failure difference,
$$
\lambda_*=\frac{2a\log2-(1+a^2)h(1/(1+a^2))}{(1-a)^2}
\ \sim\ 2\log(2)(1-p)^b .
$$
A nonzero correction requires at least one specific nonempty block error pattern, of probability at most $a p/[2(1-p)]<a$, whereas the split rule succeeds with probability $a$.

For tolerance, the two active classes give four ordered pairs of classes. Each permits either split or whole, giving only 16 candidate rules. [parity_scale.py](../examples/parity_scale.py) checks all 16, including the asymmetric choices. It also checks 64 refined rules for a singleton correction. In its own block, active patterns are classified as the exact corrected bit, that bit plus one other, or anything else. The second block retains its two active classes. The predicted word is within one mistake for the zero error, either of the first two classes alone, or the exact corrected bit with one other-block error.

A correction of weight at least two within one block can succeed only when the reader receives that block's error and it lies in a radius-one ball. Its probability is at most $(a+v)/2$ since the ball about zero contains the most probable $b+1$ patterns. If the correction touches both blocks, at least one block must match a specific nonempty pattern exactly. The union bound gives success at most $a p/(1-p)$. Both bounds lose to split's $a+v$ success. This proves that optimizing the prediction does not lower the reported costs.

The larger-size certificate uses fixed-point logarithm enclosures with a geometric tail and checks every competing line at each price boundary, plus the final risk ordering. Sizes 2 through 12 and 16, 24, 32 and 64 are checked. The table makes no unrestricted finite-size optimality claim outside the five-bit experiment.

## 4. A large-size theorem without imposed groups

Let $m$ grow with $p\in(0,1/2)$ fixed. Let $T_m$ be the entropy optimum over **all** exchange-symmetric, translation-equivariant, agreement-preserving word encoders in the model. The [earlier bundle bound](PARITY_SYMMETRY.md#what-is-being-saved) trapped the excess over $mh(p)/2$ between approximately half a bit and one bit. We can close that gap:
$$
\boxed{T_m=\tfrac12 m h(p)+\log2-O_p(e^{-c_p m})}
$$
for some $c_p>0$. The one-bit term is the total overhead for the entire word. One fair coin selecting the whole reader attains this asymptotically. The proof below is mathematical. [Overlap.lean](../Rati/Condensation/Overlap.lean) verifies the weighted graph inequality in its central step.

### Why a second half-bit is necessary

Let $P$ be the joint law of $(E,F)$, $q$ their common marginal and $Q=q\otimes q$. By joint entropy accounting,
$$
2H(E)=mh(p)+H(E\mid D)+I(E;F).
$$
Nonempty patterns require at least a fair coin, so $H(E\mid D)\ge(1-a)\log2$, where $a=(1-p)^m$. It remains to show that the two errors also share almost a bit of **mutual information**.

Set $r=\exp(-mp^2/8)$ and $\delta=r+2^{mp/2}(1-p/2)^m$. Form a symmetric graph on error words. An ordered pair $(e,f)$ is an edge if the sets are disjoint, their union has size at least $mp/2$ and $P(e,f)\ge rQ(e,f)$. Ignore zero-mass vertices.

* Under $P$ the edge event has probability at least $1-\delta$. The likelihood cutoff removes at most $r$ and the small union tail is bounded using $\mathbb E[2^{-|D|}]=(1-p/2)^m$.
* Draw three independent words from $q$. A triangle has at least one vertex of size at least $mp/4$. Fix that vertex $e$. The other two must form an edge whose union misses $e$. On edges their product measure is bounded by $P/r$. Under $P$ the union is the original iid mask, which misses $e$ with probability $(1-p)^{|e|}\le r^2$. Summing over which vertex is large bounds the triangle probability $\tau$ by $3r$.
* Write $s$ for the edge probability under $Q$ and $d(x)$ for the weighted degree. The common neighborhood of two vertices has mass at least $d(x)+d(y)-1$. Integrating on edges gives $\tau\ge2\mathbb E d^2-s\ge s-1/2$, using $(d-1/2)^2\ge0$. Therefore $s\le1/2+3r$.

For $\delta\le1/2$ and $3r<1/2$, data processing of $D_{\rm KL}(P\|Q)$ to the edge indicator yields
$$
I(E;F)\ge (1-\delta)\log\frac{1}{1/2+3r}-h(\delta)
\ge\log2-\delta\log2-6r-h(\delta).
$$
The resulting explicit bound is
$$
\tfrac12 mh(p)+\log2-\varepsilon_m\ \le T_m\le H(E_{\rm whole})\le\tfrac12 mh(p)+\log2,\qquad
\varepsilon_m=\tfrac12[(a+\delta)\log2+6r+h(\delta)] .
$$
The upper bound follows by revealing the selector coin. The lower error is exponentially small at fixed $p$. This argument gives no uniform convergence as $p$ tends to zero arbitrarily fast.

### A price selects a macroscopic group

At any **fixed** $\lambda>0$ with exact-word loss, every optimizer has risk at most $(1-a)/2+\varepsilon_m/\lambda$ by comparison with the whole-word policy. Any nonzero correction succeeds with probability at most $p/2$. Therefore once $\varepsilon_m/\lambda<(1-p)/2$, copying is optimal for an optimizing rule. Let $s_{\rm split}$ be the probability that *both* sides receive at least one disputed bit. Exchange gives the exact identity
$$
R=\tfrac12(1-a+s_{\rm split}),\qquad
s_{\rm split}\le 2\varepsilon_m/\lambda.
$$
At $p=0.2272$, $\lambda=0.148$, $m=2048$ the bound is below $0.000258$. This is a statement about the chance of grouping all disagreements together. It does not assert a fixed optimal finite tree or say which reader is chosen. At zero price the entropy estimate alone gives no such rigidity.

More generally let a reader tolerate a fixed $j$ mistakes. The two error words cannot both be within $j$ of any common correction unless $|D|\le2j$. Whole-word selection has risk at most $1/2$. For any optimum, the chance that both endpoints miss the chosen prediction is at most
$$
\Pr(|D|\le2j)+2\varepsilon_m/\lambda .
$$
Indeed twice the risk equals one plus the probability of two misses minus the probability of two successes. A correction with more than $j$ ones forces two misses whenever $D$ avoids any specified $j+1$ of those ones, an event of probability $(1-p)^{j+1}$. Eventually the optimal correction therefore has weight at most $j$. With probability tending to one, the smaller side of the split contains at most $2j$ disagreements. Tolerance permits a bounded fringe around a large group.

## 5. Reproduction and scope

```sh
lake build Rati examples
python3 -B examples/parity_five.py
python3 -B examples/parity_scale.py
```

The calculations use the existing Rati and mathlib dependencies and Python's standard library. The five-bit result is unrestricted **within the stated word model**. The larger finite tables impose two equal coherent blocks. The large-size bound drops that constraint again. The Lean components establish the entropy comparison, associative state update, telescoping charges and weighted triangle inequality. The application to potential marks, the search certificates and the asymptotic argument have not been fully formalized.

[Critical prices and fixed points](PARITY_CRITICAL.md) sharpens this argument for exact-word failure. The unrestricted switch has the same exponential scale $(1-p)^{m/2}$ as two prescribed equal groups, with a larger leading coefficient. A second decision when one half has no disagreements changes that coefficient. With sparse disagreements the note instead obtains a Poisson limit and a decision problem that survives refinement.
