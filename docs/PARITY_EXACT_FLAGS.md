# Exact pinning and every optimizer for $3/10\le p<1/2$

Let each reader see a fair bit or its noisy copy, together with an independent finite mask. Minimize worst excess over both mask laws, finite extensions and all private and shared records that decode the reports. In the notation of [the pinning formula](PARITY_PINNING.md),

$$\boxed{\quad 3/10\le p<1/2\quad\Longrightarrow\quad
    \operatorname{optimum}(p)=V(p).\quad}$$

Two independent biased bits suffice. [Every optimizer](#all-ties) has the same form up to symmetries and choice of marking events. [Identically distributed masks](#which-mask-laws-can-attain-the-minimum) need three values for exact optimality. [ParityExactFlags](../Rati/Condensation/ParityExactFlags.lean) proves the converse without a table search. The endpoint $3/10$ comes from the estimates below. The [first improvement over AND](PARITY_THRESHOLD.md) occurs much earlier. The [full proof](PARITY_SOLUTION.md) uses this analytic estimate for the high-noise interval and proves [all equality cases](PARITY_EQUALITY.md), including the ties at the crossing.

Here is the strategy. Derive two flags from the most frequent message, which we call **silence**. Prove that silence has to be almost exactly the rectangle where neither flag is set. Where the flags overlap, the readers could use more labels, alternate who has priority, or stay silent. We charge each departure in proportion to its probability. Even an arbitrarily small fixed additive error would lose the equality cases.

## Finding the two flags

The [finite reduction](PARITY_HIGH_NOISE.md#why-arbitrary-masks-cannot-save-much-more) lets us work with a deterministic label table $S(i,j)$ on the two reports. Write $A=H(S\mid X)$, $B=H(S\mid Y)$, $J_S=I(X;Y\mid S)$, $I=\log 2-h(p)$ and $t=V(p)$. For correlation $k=1-2p$ put $a=1-k$, $b=1+k$. By [integrating the derivative of information](../Rati/Condensation/ParityCorrelation.lean),
$$k^2/2\le I=(a\log a+b\log b)/2\le25k^2/48\le1/12.$$

Use **unconditional flag probabilities** in this proof. Write $J(x,y)$ for the joint cost of priority with mask marks $2x,2y$. Put
$$F(x)=\tfrac12[h(ax)+h(bx)],\qquad G(x)=h(bx).$$
Then the priority costs are $F(y)-xG(y),F(x),J(x,y)$. At the pin $(u,v)$ they all equal $t$, with $0<u<v$. In particular $J(u,u)>t$. Since $F(u)=t<I$, the estimate $F(x)\ge x(1-\log x-I-1.16x)$ for small $x$ gives [useful bounds on the center](../Rati/Condensation/ParityPinCenter.lean),
$$u\le\min(1/58,k^2/9),\qquad -u\log u\le0.072.$$

Suppose a table costs at most $t$. Choose a frequent label $z$ with $m=\Pr(S\ne z)\le2I$ by [concentration](../Rati/Condensation/ParityConcentration.lean). Let $D=1_{S\ne z}$. Flag rows $R$ and columns $C$ where the conditional mean of $D$ is at least $1/2$. Write
$$
x=\Pr(R),\quad y=\Pr(C),\quad s=x+y,\quad
e_+=\Pr(D=1,R^c,C^c),\quad e_-=\Pr(D=0,R\cup C),\quad e=e_++e_-.
$$
These are stray announcements, erased flags and total mistakes. Let $e_C,e_R$ be the erased probabilities where **only** the column or **only** the row was flagged. Then $e_C+e_R\le e_-$.

Each flag predicts $D$ with error at most $I/(2\log 2)$ by the entropy chord to $1/2$. Hence $m\le x+0.061$. Also $s\le4m\le2/3$. The density relative to the product of the report marginals is $g_{ij}=1+k\sigma_i\tau_j$ for the two bit signs $\sigma_i,\tau_j$. Thus
$$s-0.7s^2\le s-2bxy\le\Pr(R\triangle C)\le0.121.$$
This forces [the first size bound](../Rati/Condensation/ParityFlagDisagreement.lean) $s\le0.14$.

## What a mistake costs in the silent rectangle

Let $U=R^c\times C^c$, $T=\Pr(U)$ and $M=1-m$. Write $J_z,J_U$ for the mass times conditional mutual information on the actual and ideal silent events. The central estimate is

$$
J_z\ge J_U+0.02e_++\big(\tfrac12+\log(1-s)\big)e_-
\ge J(x,y)+0.02e_++\big(\tfrac12+\log(1-s)\big)e_-.
$$

The last step is the [rectangle comparison](PARITY_PINNING.md#which-bit-should-the-readers-flag). The larger coefficient on erasures matters because only erasures can save singleton entropy. Here is how to get the first inequality.

Write $\phi(w)=-w\log w$, $d_i=\Pr(D=1\mid i)$ and similarly $d'_j$ for columns. The [exact decomposition](../Rati/Condensation/ParityCells.lean) is
$$J_z=E[(1-D)\log g]+E\phi(1-d_i)+E\phi(1-d'_j)-\phi(M).$$
For $J_U$ replace $1-D$ by $1_U$. The tangent at $T$ gives $-\phi(M)+\phi(T)\ge(1+\log T)(e_--e_+)$.

* In an unflagged row let $Y=\Pr(C\mid i)\le by$ and $d_i=Y+d-r$, with $d,r$ the conditional stray and erased masses. The chord from $Y$ to $1/2$, using $\phi(1-Y)\le Y-Y^2/2$, and the derivative bound in the reverse direction give
  $$\phi(1-d_i)\ge\phi(1-Y)+(\log 2-3Y/4)d-r.$$
* In a flagged row the silent probability $w=1-d_i$ is at most $1/2$. The conditional mean of $(1-D)\log g$ is at least both $w\log a$ and $I-(1-w)\log b$. Adding $\phi(w)$ gives at least $w/2$. Use the first bound up to $p$ and concavity with the second bound between $p$ and $1/2$.

Apply these inequalities also to the columns and count the log term only once on the overlap. A stray announcement has coefficient at least $2\log2-3bs/4-1-\log T-\log b\ge0.02$, using $1-s\le T\le1-s+bxy$. An erasure on one flag has coefficient at least $1/2+\log T$, and erasing both costs more. The proofs are [ParitySilenceChord](../Rati/Condensation/ParitySilenceChord.lean), [ParitySilenceRows](../Rati/Condensation/ParitySilenceRows.lean) and [ParitySilencePenalty](../Rati/Condensation/ParitySilencePenalty.lean).

## Locating both flags

The joint gain $P(x,y)=-\partial_y J(x,y)$ has an especially simple derivative. Put $T_0=1-x-y+bxy$ and $w=(1-bx)(1-by)/T_0$. Then $P(0,0)=I$ by continuous extension, $b-w=k/T_0$, and
$$
\partial_yP=\frac{k^2(1-2x)}{(1-ay)(1-by)T_0},\qquad
\partial_xP=b\log(w/b)+b-w\le0.
$$
These [identities](../Rati/Condensation/ParityMarginalGain.lean) control the gain uniformly even as $I\to0$.

Let $D_+=(x-u)_++(y-u)_+$. If $P\le KI$ in the current square, decreasing the joint cost from $J(u,u)$ to $J(x,y)$ can pay for at most
$$c e_-\le K I D_+,\qquad c\le\tfrac12+\log(1-s).$$
In an unflagged row, comparing the entropy of $D$ with $h(Y)$ via the chord to zero loses at most $L(y)=1.52-\log y$ per erased flag. Dropping the flagged rows gives
$$A\ge F(y)-xG(y)-L(y)e_C\qquad(y>0).$$
If $y>u$, use $A\le F(u)$ and concavity of $F$. With $G(y)\le C_0 y F'(y)$ and $L(y)\le H F'(y)$ this gives $(y-u)_+\le C_0xy+H e_C$. Adding the other reader's bound gives $D_+\le2C_0xy+H e_-$. The two inequalities close because $K I H<c$.

| $\max(x,y)$ at most | $s$ at most | $C_0$ | $H$ | $K$ | $c$ | Consequence |
|---:|---:|---:|---:|---:|---:|---|
| 0.14 | 0.14 | 2.3 | 2.1 | 1.46 | $1/3$ | $D_+\le5s^2$, hence $s\le0.05$ |
| 0.05 | 0.05 | 1.85 | 1.60 | 1.12 | 0.44 | $D_+\le1.425s^2$, hence $s\le0.04$ and $\max(x,y)\le0.02$ |
| 0.02 | 0.04 | 1.72 | 1.44 | 1.05 | 0.45 | $D_+\le4.8xy$ and $e_-\le0.94xy$ |

Use $s\le 2u+D_+$ at each step. The final line gives $s\le2.11u$ and each excess is at most $3.5u^2$. If $x<u$, then $y>u$ since $J(x,y)\le t<J(u,u)$. The [gain bounds](../Rati/Condensation/ParityGainBounds.lean) $0.97I\le P\le1.05I$ give $0.97(u-x)\le1.05(y-u)$. Thus
$$|x-u|, |y-u|\le4u^2,\qquad m\le1/12.$$
See [ParityHiddenFlags](../Rati/Condensation/ParityHiddenFlags.lean), [ParityFlagWindows](../Rati/Condensation/ParityFlagWindows.lean), [ParityFlagSurplus](../Rati/Condensation/ParityFlagSurplus.lean) and [ParityFlagNeighborhood](../Rati/Condensation/ParityFlagNeighborhood.lean).

## The rare labels

Sample an intersection by drawing a row and a column independently from their marginals conditioned on $R,C$. Set $a_{ij}=1$ if the actual label has conditional probability at most $1/2$ in its row, and $0$ otherwise. Define $b_{ij}$ using the column. Write $a_0,b_0$ for their means, $r_i,s_j$ for their row and column averages and
$$
D_A=E[r_i(1-r_i)],\quad D_B=E[s_j(1-s_j)],\quad
U_2=\Pr(a_{ij}=b_{ij}=1),\quad Z=\Pr(a_{ij}=b_{ij}=0).
$$
Thus $a_0+b_0=1+U_2-Z$. For the pinned rule with left priority the left reader knows the answer at each intersection and only the right reader pays. In Lean the corresponding quantities include the factor $xy$.

When both charges vanish, the label is a strict majority in a flagged row, so differs from $z$. Its product reference mass in the joint information is at least $1/(4m)\ge3$ times the product of the original marginal masses. For a cell of mass $l$ and reference mass $r$, the divergence term $l\log(l/r)+r-l$ is nonnegative and at least $r/2-l\log2$. Since the cell density is at most $1.4$, summing just these cells gives $J_S-J_z\ge xyZ/2$. See [ParityCollisionJoint](../Rati/Condensation/ParityCollisionJoint.lean).

Assume $a_0\le b_0$, exchanging readers if necessary. Then
$$ a_0\le 2a_0(1-a_0)+U_2,\qquad a_0(1-a_0)\le D_A+D_B+U_2+Z.$$
For the second inequality draw $i,j,i',j'$ independently. On $a_{ij}=1,a_{i'j'}=0$, one of the four transitions on the path
$$a_{ij},\ a_{ij'},\ 1-b_{ij'},\ 1-b_{i'j'},\ a_{i'j'}$$
goes from one to zero. [ParityCollision](../Rati/Condensation/ParityCollision.lean) proves this for any two Boolean tables.

## Recovering the cost of splitting an intersection

The sharper singleton estimate is
$$A\ge F(y)-(1-a_0)xG(y)+0.6xyD_A-L(y)e_C.$$
Interchange readers for $B$. There are two gains over the previous estimate, one from charging some collisions to the row and the other from splitting that charge across columns.

Let $\delta=k(y-|E[\tau 1_C]|)$. The conditional column probability $Y$ equals $ay+\delta$ or $by-\delta$. By [ParityFlagSpread](../Rati/Condensation/ParityFlagSpread.lean), $E h(Y)\ge F(y)+k\delta/2$. To see the gain, split $h(Y)=\phi(Y)+\phi(1-Y)$. The first part uses the information difference $I(k)-I(z)\ge(k^2-z^2)/2$ at $z=k-\delta/y$. Concavity suffices for the second part.

In a flagged row let $r=r_i$ and let $l$ be the conditional mass of the charged cells in $C$. Then $0\le l\le Y\le1/2$. No label has probability above $1-l$, so the row entropy is at least $h(l)$. Moreover
$$l\ge ayr,\quad ay(1-r)\le Y-l\le by(1-r),\quad l-rY\ge-\delta.$$
Use the chord with remainder $Yh(l)\ge lh(Y)+l(Y-l)$, where $l(Y-l)\ge ay r(1-r)Y$. To replace $l/Y$ by $r$ use the common slope $d=h'(by)$. The bounds $0\le h(Y)-Yd\le2Y$ and $h(Y)+(by-Y)d\le G(y)$ give
$$h(l)\ge h(Y)-(1-r)G(y)+0.6yr(1-r)-2\delta.$$
Averaging costs at most $2x\delta$, already covered by $k\delta/2$ since $x\le k/4$. See [ParitySplitEntropy](../Rati/Condensation/ParitySplitEntropy.lean) and [ParitySplitRow](../Rati/Condensation/ParitySplitRow.lean).

## Returning to the pin

Choose the two singleton prices by setting one derivative at a time to zero,
$$\boxed{\qquad
\alpha=\frac{P(u,y)}{F'(y)-uG'(y)},\qquad
\beta=\frac{P(y,x)+\alpha G(y)}{F'(x)}.\qquad}$$
In the expression below, first move $x$ to $u$ at fixed $y$, then move $y$ to $v$ at fixed $u$. The derivative at the start of **each** move is zero. By separate concavity neither move can increase the expression, which vanishes at the destination. Thus [ParityStationary](../Rati/Condensation/ParityStationary.lean) gives
$$0\le J(x,y)-t+\alpha(F(y)-xG(y)-t)+\beta(F(x)-t).$$

The important quantity is how much we lose by moving an intersection charge from one reader to the other. Put $U(x)=G(x)/x$. The logarithms in $U$ and $F'$ grow without bound at zero. They cancel in $R(x)=U(x)-bF'(x)$. In the neighborhood above,
$$
\begin{aligned}
0\le R(x)&\le1.16,\qquad R(x)-R(y)\le0.045,\\
\beta F'(x)-\alpha F'(y)&=P(y,x)-P(u,y)+\alpha(G(y)-uG'(y))\le0.068\alpha .
\end{aligned}
$$
The second line uses $|P(y,x)-P(u,y)|\le0.03\alpha$ and $|G(y)-uG'(y)|\le0.038$. With $F'\ge3.79$ and $|F'(x)-F'(y)|\le0.175$, these give
$$0.9u\le\alpha\le0.024,\quad |\beta-\alpha|\le0.065\alpha,\quad
\beta U(x)-\alpha U(y)\le0.22\alpha.$$
See [ParityPinSlope](../Rati/Condensation/ParityPinSlope.lean), [ParityUnitResidual](../Rati/Condensation/ParityUnitResidual.lean) and [ParityPriceDifference](../Rati/Condensation/ParityPriceDifference.lean).

Multiply the sharper singleton inequalities by the prices and add the joint bound. The cost of exchanging charges is at most $0.22\alpha a_0xy$. Use $a_0\le 2(D_A+D_B)+3U_2+2Z$ from the path argument. The variances and extra charges pay for the first three terms since $\alpha\le\beta U(x)\le0.17$. The joint cost pays for $Z$. The two erasure losses have prices $\alpha L(y),\beta L(x)\le0.15$ and disjoint masses, while each erasure costs at least $0.45$ jointly. [ParityPriceExchange](../Rati/Condensation/ParityPriceExchange.lean) and [ParityPinRegret](../Rati/Condensation/ParityPinRegret.lean) now yield
$$
\max(A,B,J_S)\ge t+\frac e{100}+\frac{xyZ}8
    +\frac{uxy}{16}(D_A+D_B+U_2).
$$
This proves the converse. At equality the rare event is exactly the union of the flags, and the same reader pays throughout their intersection.

There is a second estimate for $p\ge31/64$. It uses the explicit entropy scale $\rho(1-\log\rho)=I$ from [the high-noise analysis](PARITY_HIGH_NOISE.md). In the corresponding neighborhood, `Labeling.regret` gives penalties $e/128$, $xyZ/4$ and $Ixy(D_A+D_B+U_2)/(32|\log\rho|)$. It uses a [likelihood ratio on the ideal rectangle](../Rati/Condensation/ParityFlagTilt.lean) and [bounds around the explicit scale](../Rati/Condensation/ParityFlagPrices.lean).

## All ties

In this interval the following description is **necessary and sufficient**. It applies to any decodable system, even one defined on a finite extension with extra randomness.

* Choose the priority order, a bit value $b$, and one event in each mask law. Write $q,r$ for the unique pinned rates in this order. The events must have probabilities $q$ and $r$, respectively.
* A reader qualifies exactly when its bit is $b$ and its mask lies in the chosen event. The shared record must give the same partition as the first qualifying reader or neither. All [three labels occur](../Rati/Condensation/ParityFlagCount.lean). Their names are immaterial.
* Each private record must be a function of its own report and the shared message. The decoder must still recover the report from that pair of slots. The slot indexed by the empty set is never charged and has no restriction.

In particular $A=B=J_S=V$ and $H(S)=I+V$, so **every optimum** has $I(S;X)=I(S;Y)=I(X;Y)$. The converse needs the priority hypothesis. For example, appending a fresh independent fair bit to $S$ leaves both mutual informations unchanged while increasing both singleton costs by $\log 2$. See [ParityFlagSlots](../Rati/Condensation/ParityFlagSlots.lean) for `High.optimal_iff`, `High.strict_of_random` and `High.equal_information`.

### From charges to labels

In the order selected above, the vanishing penalties give $e=0$, $a_0=0$, $b_0=1$. Thus the three priority costs at $2x,2y$ are bounded above by the corresponding table costs. [Uniqueness of the pinned marks](../Rati/Condensation/ParityBalance.lean) forces $2x=q,2y=r$ and all budgets are [tight](../Rati/Condensation/ParityFlagSaturation.lean).

In every row, the label determines $D$. The resulting lower bound $H(D\mid X)$ is already at least $F(y)-xG(y)$ by the unflagged-row comparison. Equality in entropy forces equality of the partitions on each row. In a flagged row the label is constant. Otherwise it distinguishes exactly the column flag.

In each column, **every** flagged row pays the column charge. This follows from $b_0=1$ on the intersection, and from the strict majority of $z$ in an unflagged column. Let $t$ be the conditional mass of those rows. We have $0<t<1/2$, and equality forces the entropy in the column to be $h(t)$. Some label must have mass above $1/2$ since otherwise the entropy is at least $\log 2$. Its complement contains the flagged rows, so must have mass exactly $t$ by strict monotonicity. There is no entropy to distinguish labels inside the complement either. Hence each column distinguishes exactly the row flag.

The two families of partitions [determine the whole table](../Rati/Condensation/ParityFlagPartition.lean). The flagged rows all give the same answer across all columns. The other rows agree with one another in each column and separate the two kinds of column. The [local flag theorem](PARITY_PINNING.md#which-bit-should-the-readers-flag) forces concentration at the same bit value. The complementary description of the second flag is excluded by its small mass.

### Why hidden randomness cannot help even in a tie

Give the first reader the independent seed used to draw the extension. This weakly decreases the cost, so the enlarged table is optimal too. Its first singleton still costs $V$. Equality in [conditional entropy under refinement](../Rati/Condensation/Correspondence.lean) means that given the original report, the seed and shared label are conditionally independent. Consequently a label seen at one seed must still be possible at every other seed in that row.

For a priority table in **either** order, two rows sharing a label in possibly different columns must agree at the original column. If the row reader has priority, the label identifies its flag. If the column reader has priority, its wins are constant down that column and all other labels identify the row flag. Thus no seed can change a label at a fixed pair of original reports. [ParityFlagTables](../Rati/Condensation/ParityFlagTables.lean) and [ParityFlagSeed](../Rati/Condensation/ParityFlagSeed.lean) prove these steps. [TwoReader.private_cost](../Rati/Condensation/TwoReader.lean) finishes the private-slot classification.

## Which mask laws can attain the minimum?

For a finite mask law $\mu$ let $\mathcal E(\mu)=\{\mu(A):A\text{ is a subset of the mask alphabet}\}$. [ParityFlagMasks](../Rati/Condensation/ParityFlagMasks.lean) gives the entire test for a fixed pair of laws.

$$\boxed{\quad (q,r)\in\mathcal E(\mu)\times\mathcal E(\nu)
       \ \ \text{or}\ \ (r,q)\in\mathcal E(\mu)\times\mathcal E(\nu).\quad}$$

Two differently biased binary masks attain the optimum. If the laws must coincide, **three atoms are necessary and sufficient**. Indeed $0<q<r$ and $q+r<1$. Given events of masses $q,r$, choose a point in the first, a point in the second outside the first, and a point outside both. Conversely the law $(q,r-q,1-r)$ works with the first atom and the first two atoms. Draw independently from this law. The mask events have different definitions even though the laws agree.

[ParityCommonMask](../Rati/Condensation/ParityCommonMask.lean) proves the strict loss for every common binary law, including arbitrary extensions. The [common binary formula](PARITY_BINARY.md) gives the exact loss at every noise, and the [identical-bit estimate](PARITY_HIGH_NOISE.md) shows how small it can be.

## Verification

`High.table_lower` covers all finite tables. `High.unrestricted` applies the reduction to arbitrary extensions and decodable slots. `Weak.optimum_eq_pinScore` combines the converse with attainment. The [Lean example](../examples/Condensation.lean) states the interval explicitly.

```sh
lake build Rati.Condensation.ParityExactFlags Rati.Condensation.ParityFlagCount \
  examples/Condensation.lean
```
