# Can independent hierarchies share an organizing variable?

**They can carry a joint code without sharing a seed.** If a dense competitor exists at half a nat, take three independent central parts. On each of the three unions, generate a separate hierarchy and hide a separate level. With probability **above 17.9%** the rule recovers all three pairs and all three hierarchies decode their levels. Each part participates twice. This strengthens the [earlier result about union sizes](PARITY_INVERSE.md#7-which-reusable-groups-must-also-show-the-hierarchy) to a statement about the actual pairs.

**A shared cause would be expensive.** If a variable $S$ makes the two ordered parts conditionally independent, then

$$
\boxed{I(S;E,F)>0.0272\,\theta,\qquad I(E;F)<0.219.}
$$

The first bound holds even for an explanation that only supplies a spatial cut assigning the points to the two parts, with a small error allowance. It rules out a common cause recoverable from each part and proves eventual return to whole-word selection W for rules with sublinear information in such an explanation.

**Local agreement is a separate test.** On the independent draws, the probability of accepting a decoding triangle and having two local encoders name the same successful cut is at most $e^{-0.021\theta}$. This holds even with public randomness and unlimited state spaces. Section 4 also bounds the cost of pooling different messages.

**Unrestricted re-entry remains open.** The objective charges the second quantity. Section 6 gives deterministic rules in this very model for which the first grows at least linearly while the second stays bounded. They lose at half a nat. This distinction matters for attempts to deduce a decision cost from a hierarchy.

## 1. Which notion of sharing?

Use the [dense model](PARITY_DENSE.md#1-an-information-budget-and-a-product-score). A cloud $D$ has Poisson law $\Pi$ of intensity $\theta$ on the unit interval. A deterministic rule chooses one unordered decomposition of $D$ and orients it fairly. Its ordered law is $P$, its marginal is $q$, and $Q=q\otimes q$. All information is in nats. Assume a positive split rate $\sigma$ and a tie or win against W at price $1/2$. For $\theta\ge50000$ this gives $\sigma>0.95$ and $I=I(E;F)<0.219$.

| Meaning of a shared variable | Consequence |
|---|---|
| A discrete record $S=f(E)=g(F)$ read by either side | $H(S)\le I$ by data processing. Even a fair shared bit is too expensive. |
| A cause with $E\perp F\mid S$ | Every such cause has $I(S;E,F)>0.0272\theta$. In particular it cannot also be a common record. |
| A variable supplying a measurable coloring of space that nearly separates the parts | The same lower bound applies. It can always be done with at most $(\theta+2)\log 2$ nats. |
| A public hierarchy of named partitions | The names can carry a hidden level by the assignment of points to slots. This experiment does not require a common record in the unnamed parts. |

The infimum of the second cost is Wyner common information. We allow standard Borel latent spaces and arbitrary conditional laws. A public deterministic rule or score table has no per-sample information cost here. The bound concerns the variable needed on the realized trial.

## 2. Three independent paths on the same three parts

For this and Section 3 take $\theta\ge4\cdot10^{12}$. Use the [central class](PARITY_INVERSE.md#1-a-balanced-class-from-the-information-budget) $C$, with part sizes $\theta/2\pm40000\sqrt\theta$ and simultaneous log-density bounds. Put $b=P(C,C)>0.95$, $c=q(C)\ge b$, and $q_C=q(\cdot\mid C)$. Let $\nu$ count every unordered candidate once on each cloud, divided evenly over orientations, averaged over $\Pi$. Write $Z=dQ/d\nu$. On selected pairs $dQ=Z\,dP$. Only candidates with both parts central enter the following lists.

### A gap paid for by the unchosen candidates

Clip scores at $K=1000$. On each cloud let $s$ be the clipped score of the selected pair, zero if ineligible. Let $r$ be the largest clipped score among the other candidates, zero for an empty list. Then

$$
\alpha=\mathbb E_\Pi s/c^2>0.82.
$$

Indeed the loss in the central log-score integral from clipping is at most $\mathbb E_P[1_{CC} Z]/K\le1/K$ by $\log^+ u\le u$. Jensen on the clipped scores and the [central accounting bound](PARITY_INVERSE.md#charging-for-the-other-pairs) give

$$
\sigma/2\le b\log(2b)+(1-b)\log(1-b)+b\log\alpha+0.0024+1/K.
$$

If $\alpha\le0.82$, the right side is at most $\sigma\log(1.64)+0.0034<\sigma/2$. The same estimate uses only the earlier error allowance for the noncentral events and $c\le b+10^{-4}$.

The clipped score sum on each cloud is at least $s+r$. Its expectation is at most $c^2$. Thus

$$
\mathbb E_\Pi (s-r)_+ \ \ge\ 2\mathbb E_\Pi s-c^2 .
$$

For a pair $x,y$ let $H(x,y)$ be zero unless it is the selected central pair, and otherwise $(s-r)_+/Z(x,y)$, with zero at a zero denominator. It is a symmetric weight in $[0,1]$. Under $q_C^{\otimes 2}$,

$$
\mathbb E H>0.64,\qquad H\,d(q_C^{\otimes 2})\le (K/c^2)\,dP .
$$

For three iid draws from $q_C$, the triangle weight is at least $\mathbb E H(2\mathbb E H-1)>0.1792$. Indeed the common neighborhood weight is at least the sum of degrees minus one. Multiply by $H$, integrate, and use the nonnegative variance of degree. On every contributing triangle **each decision is the strict score maximum on its own union**, including against all other central candidates. Clipping can create ties, so this test is conservative.

### A decoder that does not see the split

For each of the three pairs independently, given its two sizes, generate the [balanced refinement path](PARITY_RECURSION.md#3-the-recursive-construction) on $n$ names with depth $d=\lfloor\log_2(n/(\log n)^7)\rfloor$. Propose each row uniformly from partitions of those sizes, conditioning the path on admissibility. The hypergeometric bound there applies directly to a uniform size class. Choose $K_{ij}$ uniformly from the levels, independently of the paths and all the other choices. Place the parts in those two slots at that level, assigning their names uniformly, with a fair order at equal sizes. The same part gets fresh names for each partner.

Start with **all** central-size candidates and apply the same nested filters. At each step report the largest clipped central score among survivors, including zero as a default. The hidden partition survives until its own step and drops out there. On a contributing edge the first strict decrease from the initial maximum therefore decodes the hidden level. Equivalently one can use existence bits at a threshold just below the initial maximum. Each decoder sees only its own named cloud and path. No matching of names across clouds or inspection of the other decoders is needed.

The three successes and three recoveries occur together with probability above $0.1792$. This implies a joint information lower bound of $0.1792\cdot 3\log d_{\min}-\log 2$ for the vector of levels given sizes and paths, by the error-bit argument applied conditionally and averaged. Here $d_{\min}$ is the minimum allowed depth. This experiment uses maxima. The next result uses a fixed threshold and also tests whether a hit suppresses rival hits.

## 3. A fixed threshold with many responsive decisions

There is one threshold $t$ at which **more than 51.6% of all input clouds** give a unique selected central hit at a root with a persistent response. We trade some of the [previous response size](PARITY_RECURSION.md#2-a-single-core-that-works-at-every-node) for much more mass. A root is a row that can generate a refinement. The pool of rivals is allowed to be larger than the pool of roots.

### The step in the rank weight

Let $F(t)$ be the probability of selecting a central pair with $Z>t$ and $v(t)$ the expected number of such candidates. Use the original scores. Some $t$ satisfies

$$
2F(t)-v(t)>0.71.
$$

Otherwise $F+(F-0.71)_+\le v$ at every threshold. In the [rank integral](PARITY_REUSE.md#from-coverage-to-a-rank-penalty) give the first $0.71$ units of selected mass weight one and the rest weight two. The displayed inequality bounds the weighted score integral by $c^2$, so the Jensen penalty is at least $(b-0.71)\log 2$. This would give

$$
\sigma/2\le b\log(2b)+(1-b)\log(1-b)-(b-0.71)\log 2+0.0024
\le 0.71\log 2-(1-b)+0.0024<\sigma/2.
$$

Here $1-b<0.05$ and $b\le\sigma\le1$. This is a single threshold chosen before the input or its count.

### Retain roots with a measurable response

Fix the count and write $f,v$ for the conditional selected probability and expected number at this threshold. Name the points uniformly. For candidate $i$ put $p_i=\Pr(H_i)$ and $a_i=\Pr(i\text{ is selected and the only hit})$. Then $\sum a_i\ge 2f-v$ by counting. Use as roots those indices with $p_i>0$ and

$$
a_i/p_i\ge 1-f+0.02 .
$$

Write $g$ for the sum of $a_i$ on these roots. At discarded indices $p_i-a_i\ge(f-0.02)p_i$. At retained indices $p_i-a_i\ge(f-0.02)(p_i-a_i)$. Adding gives

$$
(f-0.02)(v-g)\le v-\sum a_i\le 2(v-f),\qquad
g\ge 1.6(2f-v)-0.6 .
$$

For the affine bound put $u=2f-v\le f$. It is automatic for $u\le0.375$. Otherwise substitute the proposed lower bound for $g$ in the left side and subtract $2(v-f)$. This is affine in $u$. At $u=f$ it is $0.6(1-f)(f-0.02)$, and at $u=0.375$ it is $2f^2-2.415f+0.7575>0$. Thus the substitution gives a nonnegative difference, as required.

We can set $g=0$ at counts with $v>2$ since the affine bound is then negative. Averaging gives mass above $1.6\cdot0.71-0.6=0.536$. Discard counts with $g<0.02$, leaving **above $0.516$**.

Use the full list of positive-probability indices as the initial rival pool. At each step choose any retained root still in the pool. Filter the whole pool by the cell tests of Section 2. At every admissible prefix the omitted hit mass is below $e^{-90}$ by the [cell estimate](PARITY_RECURSION.md#3-the-recursive-construction) with $v\le2$. Therefore eligible roots always remain. Conditional on the current root hitting, absence among the next survivors has probability at least $a_i/p_i$. On a fresh cloud its probability is at most $1-f+e^{-90}$. The response exceeds $0.019$ at **every** step.

### The product experiment at the same threshold

Let $A$ denote the retained unique-selection event, with $a=P(A)>0.516$. For a distinguished named partition $T=(n,i)$ include actual selection in the definition of $A$ even under $Q$. Sample counts according to $P(N\mid A)$, propose rows with weights $P(T=(n,i)\mid n,A)$, and hide a uniform level. Generate **independent** parts with the prescribed sizes and assign them to that row. Before path rejection, the success probability of the existence-bit decoder is at least

$$
\mathbb E_{P(T\mid A)} Q(A\mid T)
\ge a\exp(-1-0.219/a)>0.12
$$

by the [conditional divergence calculation](PARITY_RECURSION.md#6-independent-outputs-must-support-the-code-too). The strict bound survives conditioning the paths on admissibility. Indeed each proposal is dominated by $p_i/0.02$, so the uniform size-class tail is multiplied by at most $100$. Even summing $4n^2$ cell tests costs less than $e^{-80}$ at $\log n\ge28.9$, decreasing thereafter. The existence bits carry at least $0.12\log d_{\min}-\log 2$ nats about the level.

The experiments in Sections 2 and 3 answer different questions. We have not proved simultaneous fixed-threshold suppression at all three edges of an independent triple.

## 4. How much does a spatial explanation cost?

Return to $\theta\ge50000$. A cut is any measurable set $B$ of locations. It succeeds for $x,y$ if, in either orientation, it places the points of $x$ inside and those of $y$ outside with at most $\max(2,0.01|x\cup y|)$ mistakes in total. A state $S$ can specify a cut $B_S$ measurably. It can depend on the entire ordered pair and have extra randomness.

### Why a single cut fails on triangles

Give locations signs $+1$ on $B$ and $-1$ elsewhere. Write $U(x)$ for the sum on a part, and $m=\mathbb E_\Pi U$. For any compatible triangle with $n=|x\cup y|\ge0.7\theta$ and a successful cut on its first edge,

$$
|U(x\cup z)-U(y\cup z)|=|U(x)-U(y)|\ge0.98n>0.68\theta .
$$

The third part cancels. At least one of the other two unions deviates from $m$ by more than $0.34\theta$. This holds for every measurable cut, however fine or irregular.

Take a symmetric edge weight $0\le H\le1$ on iid parts of law $\rho$ with $H\,d\rho^{\otimes2}\le M\,dP$. For any event on one pair union the triangle integral over that event is at most $M$ times its Poisson probability. Drop the other two factors. The lower Poisson count tail is at most $e^{-0.045\theta}$ by the quadratic bound. For either sign the centered log moment generating function of $U$ at $t>0$ is at most $\theta(e^t-1-t)$ by the independent Poisson counts on the two regions. Taking $t=0.29$ gives either tail at most $e^{-0.044\theta}$. Thus

$$
\mathbb E[H_{12}H_{13}H_{23}\,1_{\{B\text{ succeeds on }12\}}]\le5M e^{-0.044\theta}.
$$

Now fix **any prior** on cuts, independent of the draws, and let $w(x,y)$ be its probability of success. Call an edge easy for this prior when $w\ge e^{-0.04\theta}$, and hard otherwise. Average the bound over the prior and use the threshold. The triangle mass with its first edge easy is at most $5M e^{-0.004\theta}$. In particular, in Section 2, $M=1000/c^2$. Even after deleting all triangles with **any** easy edge the joint decoding probability exceeds $0.179$. This applies separately to each prior chosen in advance, including one designed for the rule.

### Can the two parts independently name the same explanation?

There is a stronger obstruction for local records. Give each part its own encoder, private randomness, and a public random seed independent of the parts. Each encoder sees its own part and produces a state in a common standard Borel space. A matching state specifies one cut, possibly using the public seed. The encoders need not coincide. They have no size limit.

Consider the event that the first two states agree, their cut succeeds on that edge, and the triangle is accepted by independent coins with probabilities $H_{ij}$ on all three edges. For the weight in Section 2 acceptance guarantees all three decodings. **The joint event has probability at most $e^{-0.021\theta}$.**

Condition on the public seed. For any fixed state $s$ with local probabilities $p_s,q_s$, the joint event through that state has probability at most
$$
\min(p_s q_s,\Delta)\le \sqrt{\Delta}\,(p_s+q_s)/2,
\qquad \Delta=5M e^{-0.044\theta}.
$$
The first bound uses independence **before** testing the triangle, the second uses the fixed cut estimate. Only common atoms can contribute to agreement by independence and Fubini. Sum over them and average over the seed. With $M\le1000/0.95^2$, $\sqrt\Delta<e^{-0.021\theta}$. Conditional on acceptance the bound is divided by the acceptance probability, which exceeds $0.1792$. This applies to summaries computed separately from the parts. A decoder that examines their union has extra information.

The two encoders might instead send **different** messages $L_1,L_2$ and let a third party compute the cut from both and the public seed $R$. Suppose it succeeds almost surely on accepted triangles. For independent central draws $X,Y$ this requires
$$
I(X;L_1\mid R)+I(Y;L_2\mid R)>0.0077\theta .
$$
Indeed replace the messages by independent samples from their respective marginals given $R$. The divergence to this experiment equals the displayed sum by conditional independence of the two local experiments. Leave the third draw and acceptance mechanism unchanged. Under the replacement, acceptance and cut success together have probability at most $\Delta$, since the cut is now independent of the points. Under the true law this event has probability above $0.1792$. The binary divergence bound gives at least $0.1792\log(1/\Delta)-\log 2>0.0077\theta$. Thus even pooling low-information summaries of two independent hierarchies cannot supply the spatial explanation on this test.

### Transfer to actual decisions

Now use $\rho=q$ and $H=\min(1,1000\,dP/dQ)$. Mark the easy edges. The [marked triangle inequality](PARITY_DENSE.md#2-triangles-with-a-marked-edge) gives

$$
P(\text{easy})\log 2\le I+2\cdot5000 e^{-0.004\theta}+0.001,
\qquad P(\text{hard})>0.68 .
$$

This has four consequences.

* A menu of at most $e^{0.04\theta}$ cuts, fixed before the input, can cover less than $32\%$ of decisions. Use its uniform prior. The rule may inspect the whole cloud to choose from the menu.
* Even without a size limit, two local encoders on the **actual ordered pair** agree on a successful cut with probability below $32\%$. Fix their random tapes, independent of the input, making the encoders deterministic. Mark agreement and success, averaging the indicator with its transpose to preserve symmetry. The triangle integral for each orientation is at most $\sqrt{5000e^{-0.044\theta}}$ by the local argument applied under iid $q$ before weighting. The marked inequality works for a fractional mark $m$ by using $1+m$ in the clipped log estimate and $\log(1+m)\ge m\log 2$. Thus the same numerical bound holds for the expected mark under $P$, which is the desired probability by fair orientation. Average over the tapes.
* With the hypotheses of Section 3, more than $0.516-0.32=0.196$ of all decisions are **both responsive unique roots and hard**. The same prior can be used in the independent triangle test.
* Suppose $B_S$ succeeds almost surely. Take the marginal law of $S$ as prior. Given the pair, its posterior is supported on a set of prior mass $w$. The conditional KL divergence is at least $-\log w$ by restricting the prior to that set, infinite if the mass is zero. Integrating gives
  $$
  I(S;E,F)\ge\mathbb E_P[-\log w(E,F)]>0.0272\theta .
  $$

If the cut sometimes fails, with failure probability $\epsilon$, the binary event bound instead gives $I(S;E,F)\ge(0.68-\epsilon)0.04\theta-\log 2$. This robustness statement concerns the quality of the cut. Approximate conditional independence alone has not been converted to such a cut.

### The order of the cost is sharp for supplying cuts

Start with a dyadic grid of at least $\theta^2$ cells and refine until all input points occupy different cells. Let $J$ count refinements. For $j\ge0$, $\Pr(J>j)\le2^{-j-1}$ by the expected number of colliding pairs. Thus $\mathbb E J\le1$ and $H(J)\le2\log 2$ by comparison with the geometric prior $2^{-j-1}$. Give occupied cells their exact ordered side and fill the rest with independent fair bits. Conditional on $J$ and the pair, this costs $|D|\log 2$ in KL against fair bits on the whole grid. The marginal minimizes average KL, so the state consisting of $J$ and the coloring has information at most $(\theta+2)\log 2$. This is an information bound. The literal grid description may be much longer, and conditioning on it need not make the parts independent.

## 5. Why conditional independence forces a cut

Assume $E\perp F\mid S$. If the information cost is infinite there is nothing to prove. Otherwise, for almost every $s$ the conditional product $R_s\otimes T_s$ is absolutely continuous with respect to $P$, hence with respect to $\Pi\otimes\Pi$. It produces the rule's selected pairs almost surely.

Fix $s$. For each size $k\ge2$ on the first side, give the points a uniform random ordering and distinguish one point $x$, leaving a context $r$ of $k-1$ points. Write $A(r,x)$ for positivity of the joint density in these coordinates. Do the same for a size $l\ge2$ on the other side with predicate $B(u,y)$. Absolute continuity and independence imply that for almost all contexts $r,u$, almost every $(x,y)$ with $A(r,x)$ and $B(u,y)$ is accepted.

Suppose the two sections for fixed contexts overlapped on a set of positive length. For almost every pair of points in the square of that overlap, **both** assignments
$$
(r\cup\{x\},u\cup\{y\}),\qquad (r\cup\{y\},u\cup\{x\})
$$
would be selected. The points are distinct and disjoint from the contexts almost surely. Both contexts are nonempty and disjoint, so these are distinct even as unordered partitions of the same cloud. This contradicts uniqueness. The overlap has measure zero.

Fubini now puts the point first. Almost every point appears with positive context measure on at most one side, since the two context measures multiply. Take the union over the countably many size pairs. Color a point positive when it has positive context measure at some size $\ge2$ on the first side. The color is jointly measurable using densities of the law with $s$ included relative to the state marginal times the uniform coordinate measures. By random ordering, almost surely **every** point on the first side of size at least two has positive color, and every point on the second side of size at least two has negative color. The two possible singletons cost at most two mistakes. Section 4 applies.

This is where deterministic unordered selection matters. An encoder that can select both assignments on the same cloud need not satisfy the swap obstruction. For optimizing the original reward, the earlier reduction to deterministic components still applies. A restriction on a mixture's latent cost does not automatically pass to its components.

## 6. Does the latent cost imply re-entry?

**It does for restricted implementations.** A sequence of deterministic rules that admits spatial explanations of cost $o(\theta)$ eventually loses strictly to W whenever it splits with positive probability. This includes conditional product implementations with that information budget. The argument also extends to every fixed price $\lambda>0$. Otherwise along a competitive subsequence the [rare-split estimate](PARITY_CONTINUUM.md#excluding-vanishing-split-rates) bounds $\sigma$ away from zero. Use $K=\theta$ in the marked estimate. Then $P(\text{hard})\log 2\ge\lambda\sigma-o(1)$, so the linear cost persists.

**The two information quantities can diverge even in this model.** Consider the [two-type marked rule](PARITY_REUSE.md#2-a-fixed-family-with-two-types-of-parts), using W also above $2\theta$ points and on collisions of the full input identifiers. Use identifier order to enumerate ties. At each intensity this is a finite table on a finite partition of point space for the allowed input sizes. Only finitely many identifier, mark and clock comparisons can be queried. Conditional on the ordered list of point cells, count, and oriented assignment, the individual points are independent within their cells using an initial iid ordering. The overflow case needs only the W orientation. Thus a finite conditional product explanation exists at each intensity.

The truncation preserves the limiting planted graph. Its change in marginal total variation tends to zero by the Poisson tail, and typical planted unions have size $\theta+o(\theta)$. In the [density moment calculation](PARITY_REUSE.md#why-planting-is-legitimate-for-the-output-distribution) the one-edge and two-edge limits are unchanged for this reason. Use as edges the selected AA pairs with $2<Z<2.5$, so $H\,dQ\le2.5\,dP$. Their triangle probability tends to $r^3 h_{AA}^3>0.14$ with $r\simeq0.557658$ and $h_{AA}\simeq0.940025$. For any prior the triangle mass with an easy first edge vanishes by Section 4. Dropping the other two factors gives $2.5P(\text{hard})>0.14$ eventually. Hence every exact conditional product explanation costs **more than $0.00224\theta$** eventually.

Yet $I(E;F)<5.5$ uniformly. Reveal which of three possibilities occurred, a split or either W orientation. This costs at most $\log 3$, and either W case has zero conditional dependence. For the split case let $M$ be the set of marked parts, with $\Pi(M)\le12.5e^{-\theta/2}$. Relative to $\Pi(\cdot\mid M)^{\otimes2}$ the conditional split density is at most $e^\theta\Pi(M)^2/(2\sigma)\le78.125/\sigma$ by the Poisson decomposition formula. Divergence to any product law bounds mutual information from above, so
$$
I(E;F)\le\log 3+\sigma\log(78.125/\sigma)\le\log 3+\log(78.125)<5.5.
$$
Use the continuous limit at zero. These rules lose by the earlier coverage theorem. They disprove a general inference from a diverging latent cost to diverging endpoint dependence. They do not settle what is possible below $0.219$ nats.

## 7. What would close the gap?

A **common record** is the kind of concept formalized by [CommonPart](../Rati/Condensation/CommonPart.lean). Requiring it to screen off the two outputs is now excluded. A **latent cause** would have to carry extensive information, much of it unavailable as a common record. The shared score function can still organize many independent paths at zero per-trial cost.

One precise remaining test is to compress the *responsive decisions alone*. Fix the threshold and roots of Section 3. Could their persistent suppression imply a menu of $\exp(o(\theta))$ spatial cuts that covers all but $o(1)$ of those decisions, with one percent error? Even covering $0.32$ of the original input law this way would contradict Section 4. A proof must exploit the suppression or the very small information budget. The marked example shows why triangle compatibility and bounded endpoint information alone are insufficient.

There is also a version without a size constraint. If the two endpoints could independently name the same successful cut on at least $63\%$ of the responsive decisions, the unconditional success probability would exceed $0.63\cdot0.516>0.32$. The local records must be computed separately, using the same procedure on all inputs. Conditioning on being responsive is for evaluating success only. Giving the encoders access to the recombined cloud would invalidate the bound. This is the missing step in passing from a hierarchy that an observer can decode to a concept either participant can use alone.

[Local reconstruction](PARITY_RECONSTRUCTION.md) tests both proposals. Persistent response and the responsive population bound alone allow a counterexample. The stronger coverage and information requirements for a winner still matter.

### Reproduction and proof scope

~~~sh
lake build Rati examples
python3 -B examples/parity_latent.py
python3 -B examples/parity_recursion.py
python3 -B examples/parity_reuse.py
~~~

[PointSeparation.lean](../Rati/Condensation/PointSeparation.lean) proves the two almost-everywhere section arguments given acceptance and swap exclusion. [Latent.lean](../Rati/Condensation/Latent.lean) proves the score-gap inequality, finite weighted decoder triangle bound, rank and root estimates, signed cancellation, finite agreement, prior and KL inequalities, and the numerical cost implication. [The verifier](../examples/parity_latent.py) checks the constants and finite examples. The continuum model, reduction to the measurable sections, information chain rules, concentration and limiting applications are mathematical proofs outside Lean.
