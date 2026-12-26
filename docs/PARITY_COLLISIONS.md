# How to price the overlap of two flags

The [binary estimate](PARITY_FLAG_BOUND.md) forgets which nonsilent label was announced. Near the optimum that loses just the information we need. On the overlap, an optimal priority table tells the second reader that the first reader spoke. Someone must pay for that distinction.

[Marked.support](../Rati/Condensation/ParityFlagSupport.lean) proves a conditional converse for arbitrary finite report and label alphabets. It takes **scalar inequalities** on the two flag probabilities and prices. Under these inequalities a table meeting the pin score must have the priority partition, up to renaming labels. This step includes ties. The [full proof](PARITY_SOLUTION.md) verifies these inequalities on rectangles near the pin and excludes cheaper tables on the rest of the domain.

## A charge on actual agreements

Keep the notation $p,I,A,B,J,x,y,\theta$ from the binary estimate. Write $a=2p$, $b=2(1-p)$ and $\phi(t)=-t\log t$. Choose a cap $c\in[1/2,1]$.

On the rectangle where both flags fire, charge the row reader if the cell is a nonsilent agreement and its label has conditional probability at most $c$ in that row. Charge the column reader by the transposed test. Both charges use the **product of the two marginal laws**. If a fraction $r$ of marked columns is charged in a row, the corresponding conditional probability is exactly $byr$. The agreement requirement gives this identity.

Let $w$ be the probability of silence in this row, and $H_i$ its label entropy. [Packing](../Rati/Condensation/ParityFlagPacking.lean) gives the following estimates.

* If a nonsilent label exceeds the cap, it avoids all charges. Keeping it and silence separate gives $H_i\ge\phi(w)+h(byr)$.
* If all nonsilent labels are capped and $w\le1-c$, then $H_i\ge\phi(w)+\phi(c)+\phi(1-c-w)$. This includes ties for the most likely label.
* For $w\ge1-c$ the ordinary binary bound $H_i\ge h(w)$ suffices.

For prices $P_a\ge P_b$, the credit earned for speaking is at least

$$
(1-w)P_b+(p-w)_+(P_a-P_b).
$$

At most $p$ mass of expensive disagreements can be silent. This explains one breakpoint. The cap explains the other. The [marked row tests](../Rati/Condensation/ParityFlagRebate.lean) check the endpoints $0,1-\theta$ and the breakpoints $p,1-c$ when they occur in the interval. Concavity fills the intervals. The chord estimate $h(byr)\ge r h(by)+byr(1-r)$ pays extra for a partial assignment.

## When both readers decline

Let $C_X,C_Y$ be total charges, $V_X,V_Y$ the integrals of $r(1-r)$ on each side, $T$ the mass charged twice, and $N$ the mass charged by neither. These are all measured on the rectangle of product mass $xy$. Orient the readers so $C_X\le C_Y$. [The collision inequalities](../Rati/Condensation/ParityFlagAllocation.lean) give

$$
C_X+C_Y=xy+T-N,\qquad C_X\le2(V_X+V_Y)+3T+2N.
$$

Consequently the row price $\tau-\delta+\varepsilon$, column price $\tau$, and variance price $2\delta$ recover at least $\tau xy-(\tau+2\delta)N+\varepsilon C_X$ whenever $\tau\ge3\delta\ge0$. We can use either orientation when $\delta=0$.

Silence and bit disagreements are already discounted in the [cell tests](../Rati/Condensation/ParityFlagIntersection.lean). For the remaining missed mass $Z\le N$, the same nonsilent label has conditional probability greater than $c$ for both readers. Its product reference density is at least $c^2/m$, where $m$ is the total announcement probability. The [joint contribution](../Rati/Condensation/ParityFlagUnpaid.lean) pays at least $c^2/(2m)-0.6932b$ per unit of $Z$.

The unknown $m$ drops out by combining two tangents. At the proposed silent mass $M$, the convex function $-\phi(1-m)$ has remainder at least $(m-(1-M))^2/2$. Use the tangent $d(2\zeta-m)$ to $c^2/(2m)$, where $d=c^2/(2\zeta^2)$. Completing the square and using $Z\le xy$ gives the fixed fee

$$
Q=d(2\zeta-(1-M))-0.6932b-\tfrac12xy d^2 .
$$

[FlagReserve](../Rati/Condensation/ParityFlagReserve.lean) also allows a price on announcements outside the union, which can raise this fee.

## Why the prices meet the pin exactly

Set $M=1-x-y+bxy$, $K=1+\log M$ and $f_r(u)=\phi(1-u)+r h(u)$. For each density $g\in\{a,b\}$ set

$$
P_X(g)=\frac{f_\beta(gx)}{gx}-K-\log g,\qquad
P_Y(g)=\frac{f_\alpha(gy)}{gy}-K-\log g.
$$

Use $R_X=pP_X(a)+(1-p)P_X(b)$ and similarly for $R_Y$. Set $x\tau=\beta h(bx)$ and $U+\tau=b(K+\log b+P_X(b)+P_Y(b))$. Now the [exact identity](../Rati/Condensation/ParityFlagIdentity.lean) is

$$
I+K-M+xR_X+yR_Y-xyU
=J_{\rm priority}(x,y)+\alpha A_{\rm priority}(x,y)+\beta B_{\rm priority}(x,y).
$$

Here the private biases are $2x,2y$. Choose $\beta$ so the right side is stationary in $x$, and $\alpha$ so it is stationary in $y$ after moving the first coordinate to its pinned value. Separate concavity permits both moves. The [comparison](../Rati/Condensation/ParityFlagAnchor.lean) gives a lower bound of $(1+\alpha+\beta)V(p)$ for $0<x,y\le1/4$, on either side of the crossing.

The [refined inequality](../Rati/Condensation/ParityFlagRefined.lean) retains explicit nonnegative error terms. With positive slack $\varepsilon$, equality forces $C_X=N=0$, no announcement outside the flags, and $m=1-M$. Hence all intersections are agreements and every cell in the [flag union](../Rati/Condensation/ParityFlagExactArea.lean) speaks. If $c<1-bx$, [equality in the row and column budgets](../Rati/Condensation/ParityFlagExactLines.lean) determines the entire partition. The first flag speaks on its whole row. Elsewhere the second flag decides between a reply and silence.

Run `lake build Rati.Condensation.ParityFlagSupport` for the theorem and its dependencies. The [example](../examples/Condensation.lean) gives the stationary comparison separately, so its hypotheses are visible.
