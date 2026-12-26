# Exact pinning near independence

For a fair bit and its noisy copy, let each reader also see an independent finite mask. Minimize worst excess over both mask laws, finite extensions, and all private and shared records that decode the two reports. In the notation of [the pinning formula](PARITY_PINNING.md),

$$\boxed{\quad 31/64\le p<1/2\quad\Longrightarrow\quad
    \operatorname{optimum}(p)=V(p).\quad}$$

Two independent biased bits suffice. [Every optimizer](#all-ties) has the same form up to symmetries and choice of marking events. [Identically distributed masks](#which-mask-laws-can-attain-the-minimum) need three values for exact optimality. The shared record announces the first eligible reader, or neither. [ParityExactFlags](../Rati/Condensation/ParityExactFlags.lean) proves this without any interval check. The lower endpoint is a sufficient bound on the correlation $k=1-2p$, with no claim of a transition there.

The difficulty is the overlap of the two announcements. A competitor could use many labels, alternate the priority order at different intersections, or occasionally announce nothing despite a flag. We account for all three possibilities. The key is to charge each deviation in proportion to its probability. A fixed additive error, however small, would allow arbitrarily close competitors.

## Finding the two flags

The [finite reduction](PARITY_HIGH_NOISE.md#why-arbitrary-masks-cannot-save-much-more) lets us work with a deterministic table $S(i,j)$ on the two reports. Write $A=H(S\mid X)$, $B=H(S\mid Y)$ and $J=I(X;Y\mid S)$. For a table costing at most $V$, choose a frequent label $z$, let $D=1_{S\ne z}$ and flag rows $R$ and columns $C$ where the conditional mean of $D$ is at least $1/2$. Put
$$x=P(R),\quad y=P(C),\quad e=P(D\ne 1_{R\cup C}),\quad m=P(D=1).$$
Here $m\le2I$, with $I=\log 2-h(p)$ in nats. Define $\rho$ by $\rho(1-\log\rho)=I$ on $(0,1)$, $\ell=-\log\rho$, and $P_0=I/\ell$. We have $I\le1/1024$, $\ell\ge8$, and $\rho\le k/288$.

Comparing the [stability bound](PARITY_HIGH_NOISE.md#spend-the-singleton-budgets) with the explicit equal-mark construction gives $e\le3\rho^2$. The singleton budgets give $\max(x,y)\le\rho+33\rho^2$ and the joint cost forces $x+y\ge2\rho-39\rho^2$. Thus
$$|x-\rho|, |y-\rho|\le k\rho/4.$$
See [ParityFlagScale](../Rati/Condensation/ParityFlagScale.lean) and [ParityFlagLocation](../Rati/Condensation/ParityFlagLocation.lean).

## The frequent label

Write $U=R^c\times C^c$, $T=P(U)$, $Y_i=P(C\mid i)$, $X_j=P(R\mid j)$ and $g_{ij}=1+k\sigma_i\tau_j$, the density of the report law relative to the product of its marginals. The signs $\sigma_i,\tau_j$ denote the reported bits. Extend the likelihood ratio on $U$ to the whole table by
$$g^*_{ij}=\frac{Tg_{ij}}{(1-Y_i)(1-X_j)}.$$
It satisfies $|g^*-1|\le 1/30$ and $|\log g^*|\le 1/28$. Let $r$ be the unnormalized law for $z$, $\bar r$ the one for $U$, $M=\sum r=1-m$, and $r_i,r'_j$ the marginals of $r$. Each of $r$ and its marginals differs in $\ell^1$ from its ideal counterpart by at most $e$. Write $J_z$ and $J_U$ for the respective masses times the mutual information conditioned on each event.

Testing relative entropy against $g^*$ only on occupied cells gives
$$M J_z\ge M\sum r\log g^* -\sum r_i r'_j(g^*-1)+\sum_{D=1}r_i r'_j g^* .$$
The sum inside the first term is at least $J_U-e/28$. The second sum vanishes for the ideal law, so its magnitude is at most $2e/30$. The last sum is at least $7K/8\ge7e/48$ by $g^*\ge7g/8$ and the [hole bound](PARITY_HIGH_NOISE.md#keep-the-zero-cells). Hence
$$J_z\ge J_U+e/32\ge J(2x,2y)+e/32.$$
Here $J(q,r)$ denotes the joint cost of priority with mark probabilities $q,r$. The last step uses the [rectangle comparison](PARITY_PINNING.md#which-bit-should-the-readers-flag). Lean proofs are in [ParityFlagTilt](../Rati/Condensation/ParityFlagTilt.lean), [ParityFlagDistance](../Rati/Condensation/ParityFlagDistance.lean), and [ParityFlagRectangle](../Rati/Condensation/ParityFlagRectangle.lean).

## The rare labels

Sample an intersection by drawing a row and a column independently from the respective marginals conditioned on $R,C$. Set $a_{ij}=1$ if the actual label has conditional probability at most $1/2$ in its row, and $0$ otherwise. Define $b_{ij}$ using the column. Write $a,b$ for their means, $r_i,s_j$ for their row and column averages and
$$
D_A=E[r_i(1-r_i)],\quad D_B=E[s_j(1-s_j)],\quad
U_2=\Pr(a_{ij}=b_{ij}=1),\quad Z=\Pr(a_{ij}=b_{ij}=0).
$$
Thus $a+b=1+U_2-Z$. For the pinned rule with left priority, the left reader knows the answer at each intersection and only the right reader pays.

When both charges vanish, the label has probability above $1/2$ in a flagged row and so differs from $z$. Its product reference mass in the joint information exceeds the product of the original marginal masses times $1/(4m)$. The nonnegative divergence terms $u\log(u/v)+v-u$ on these cells alone give $J-J_z\ge xyZ$. This is [ParityCollisionJoint](../Rati/Condensation/ParityCollisionJoint.lean).

Assume $a\le b$, exchanging readers if necessary. Then
$$ a\le 2a(1-a)+U_2,\qquad a(1-a)\le D_A+D_B+U_2+Z.$$
For the second inequality draw $i,j,i',j'$ independently. On $a_{ij}=1,a_{i'j'}=0$, one of the four transitions on the path
$$a_{ij},\ a_{ij'},\ 1-b_{ij'},\ 1-b_{i'j'},\ a_{i'j'}$$
goes from one to zero. [ParityCollision](../Rati/Condensation/ParityCollision.lean) proves this accounting inequality for any two Boolean tables.

## Singleton budgets

Let $G(x)=h((1+k)x)$ and $F(x)=\tfrac12(h((1-k)x)+G(x))$. The bound for $A$ is
$$A\ge F(y)-(1-a)xG(y)+\tfrac58xyD_A-4\ell e.$$
Interchange readers for $B$. On an unflagged row use the binary entropy of $D$, losing at most $4\ell$ per disagreement with $C$ by the chord from zero to $Y_i$. On a flagged row the charge-one cells in $C$ have total conditional mass $t\le Y_i$. No label has probability above $1-t$, so the row entropy is at least $h(t)$.

Put $v=Y_i$, $u=(1+k)y$, $r=r_i$. Then $t\ge(1-k)yr$ and $(1-k)y(1-r)\le v-t\le u(1-r)$. The entropy chord with remainder gives $v h(t)\ge t h(v)+t(v-t)$. Replacing $t/v$ by $r$ directly would cost a logarithmic factor. Instead use the slope $d=h'(u)$ for both terms. Concavity gives
$$0\le h(v)-vd\le h(u)-ud=-\log(1-u)\le2v.$$
Since $t-rv\ge-2kyr(1-r)$ and $(t-rv)+(1-r)(u-v)\ge0$,
$$
(t-rv)h(v)+(1-r)v(h(u)-h(v))
\ge(t-rv)(h(v)-vd)\ge-4kyvr(1-r).
$$
Together with $t(v-t)\ge (1-k)^2y^2 r(1-r)$ this yields
$$h(t)\ge h(v)-(1-r)G(y)+\tfrac58yr(1-r).$$
Average, using $E h(Y_i)\ge F(y)$ by concentration. The two steps are [ParityCollisionEntropy](../Rati/Condensation/ParityCollisionEntropy.lean) and [ParityCollisionRow](../Rati/Condensation/ParityCollisionRow.lean).

## Returning to the pin

Compare with marks $2x,2y$ in that order. By [weighted concavity](../Rati/Condensation/ParityPinningPrices.lean), there are positive prices $\alpha,\beta$ with $|\alpha/P_0-1|,|\beta/P_0-1|\le 1/(16\ell)$ such that
$$0\le J(2x,2y)-V+\alpha(F(y)-xG(y)-V)+\beta(F(x)-V).$$
Take the upper price on the side of a mark above its pinned value and the lower price otherwise. The first pinned mark is at most $4\rho$, by testing $F(2\rho)\ge I$.

For $0<q,r\le4\rho$, put $d=1-p$, $s=dq$, $w=1-q/2-(1-s)r/2$, $N_f=(1-s)(1-fr)$. Twice the derivative of $J$ with respect to the second mark is
$$-I+s\log(1+k)+p\log(N_p/w)+(1-q)d\log(N_d/w).$$
Replacing each log ratio by $N_f-w$ costs at most $k^2\rho$. The two weighted differences sum to $-(1-s)kq/2-(1-s)(k-s)kr/2$. The first-order term cancels against $s\log(1+k)$, leaving a joint slope within $8k^2P_0$ of $-I$. The singleton slopes at the trial marks differ from $\ell$ by at most $k$ and the cross term has magnitude at most $3k^2$. Thus the indicated price perturbations suffice. See [ParityFlagSlope](../Rati/Condensation/ParityFlagSlope.lean) and [ParityFlagPrices](../Rati/Condensation/ParityFlagPrices.lean).

Finally, $\alpha G(y)/y$ and $\beta G(x)/x$ both lie within $P_0/8$ of
$$P_0(1+k)(1+\ell-\log(1+k)).$$
So exchanging a collision charge costs at most $P_0/4$ per unit mass. The two variance terms and the excess $U_2$ cover that cost by the path inequality. The joint cost covers the missing charges and the $e/32$ term covers the singleton errors. [ParityFlagComparison](../Rati/Condensation/ParityFlagComparison.lean) gives the resulting inequality, instantiated in `Labeling.regret` for tables in the indicated neighborhood,
$$
\max(A,B,J)\ge V+\frac e{128}+\frac{xyZ}4
    +\frac{P_0xy}{32}(D_A+D_B+U_2).
$$
In particular no table can beat the pin. At equality the rare event is exactly the union of the flags, and the same reader pays throughout their intersection.

## All ties

In this interval the following description is **necessary and sufficient**. It applies to any decodable system, even one defined on a finite extension with extra randomness.

* Choose the priority order, a bit value $b$, and one event in each mask law. Write $q,r$ for the unique pinned rates in this order. The events must have probabilities $q$ and $r$, respectively.
* A reader qualifies exactly when its bit is $b$ and its mask lies in the chosen event. The shared record must give the same partition as the first qualifying reader or neither. All [three labels occur](../Rati/Condensation/ParityFlagCount.lean). Their names are immaterial.
* Each private record must be a function of its own report and the shared message. The decoder must still recover the report from that pair of slots. The slot indexed by the empty set is never charged and has no restriction.

In particular $A=B=J=V$ and $H(S)=I+V$, so **every optimum** has $I(S;X)=I(S;Y)=I(X;Y)$. The converse needs the priority hypothesis. For example, appending a fresh independent fair bit to $S$ leaves both mutual informations unchanged while increasing both singleton costs by $\log 2$. See [ParityFlagSlots](../Rati/Condensation/ParityFlagSlots.lean) for `High.optimal_iff`, `High.strict_of_random` and `High.equal_information`.

### From charges to labels

In the order selected above, the vanishing penalties give $e=0$, $a=0$, $b=1$. Thus the three priority costs at $2x,2y$ are bounded above by the corresponding table costs. [Uniqueness of the pinned marks](../Rati/Condensation/ParityBalance.lean) forces $2x=q,2y=r$ and all budgets are [tight](../Rati/Condensation/ParityFlagSaturation.lean).

In every row, the label determines $D$. The resulting lower bound $H(D\mid X)$ is already at least $F(y)-xG(y)$ by the unflagged-row comparison. Equality in entropy forces equality of the partitions on each row. In a flagged row the label is constant. Otherwise it distinguishes exactly the column flag.

In each column, **every** flagged row pays the column charge. This follows from $b=1$ on the intersection, and from the strict majority of $z$ in an unflagged column. Let $t$ be the conditional mass of those rows. We have $0<t<1/2$, and equality forces the entropy in the column to be $h(t)$. Some label must have mass above $1/2$ since otherwise the entropy is at least $\log 2$. Its complement contains the flagged rows, so must have mass exactly $t$ by strict monotonicity. There is no entropy to distinguish labels inside the complement either. Hence each column distinguishes exactly the row flag.

The two families of partitions [determine the whole table](../Rati/Condensation/ParityFlagPartition.lean). The flagged rows all give the same answer across all columns. The other rows agree with one another in each column and separate the two kinds of column. The [local flag theorem](PARITY_PINNING.md#which-bit-should-the-readers-flag) forces concentration at the same bit value. The complementary description of the second flag is excluded by its small mass.

### Why hidden randomness cannot help even in a tie

Give the first reader the independent seed used to draw the extension. This weakly decreases the cost, so the enlarged table is optimal too. Its first singleton still costs $V$. Equality in [conditional entropy under refinement](../Rati/Condensation/Correspondence.lean) means that given the original report, the seed and shared label are conditionally independent. Consequently a label seen at one seed must still be possible at every other seed in that row.

For a priority table in **either** order, two rows sharing a label in possibly different columns must agree at the original column. If the row reader has priority, the label identifies its flag. If the column reader has priority, its wins are constant down that column and all other labels identify the row flag. Thus no seed can change a label at a fixed pair of original reports. [ParityFlagTables](../Rati/Condensation/ParityFlagTables.lean) and [ParityFlagSeed](../Rati/Condensation/ParityFlagSeed.lean) prove these steps. [TwoReader.private_cost](../Rati/Condensation/TwoReader.lean) finishes the private-slot classification.

## Which mask laws can attain the minimum?

For a finite mask law $\mu$ let $\mathcal E(\mu)=\{\mu(A):A\text{ is a subset of the mask alphabet}\}$. [ParityFlagMasks](../Rati/Condensation/ParityFlagMasks.lean) gives the entire test for a fixed pair of laws.

$$\boxed{\quad (q,r)\in\mathcal E(\mu)\times\mathcal E(\nu)
       \ \ \text{or}\ \ (r,q)\in\mathcal E(\mu)\times\mathcal E(\nu).\quad}$$

Two differently biased binary masks attain the optimum. If the laws must coincide, **three atoms are necessary and sufficient**. Indeed $0<q<r$ and $q+r<1$. Given events of masses $q,r$, choose a point in the first, a point in the second outside the first, and a point outside both. Conversely the law $(q,r-q,1-r)$ works with the first atom and the first two atoms. Draw independently from this law. The mask events have different definitions even though the laws agree.

[ParityCommonMask](../Rati/Condensation/ParityCommonMask.lean) proves the strict loss for every common binary law, including arbitrary extensions. The [identical-bit estimate](PARITY_HIGH_NOISE.md) shows how small that strict loss can be.

## Verification

`High.table_lower` covers all finite tables. `High.unrestricted` applies the reduction to arbitrary extensions and decodable slots. `Weak.optimum_eq_pinScore` combines the converse with attainment. The [Lean example](../examples/Condensation.lean) states the interval explicitly.

```sh
lake build Rati.Condensation.ParityExactFlags Rati.Condensation.ParityFlagCount \
  examples/Condensation.lean
```
