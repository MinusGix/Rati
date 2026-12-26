# A two-variable converse for independent masks

**Lean proves the unrestricted minimum is $h(p)/2$ through $p=0.157$.** At these noise levels every optimal shared record singles out one agreeing bit pair. Both private masks may have arbitrary finite laws. The [full classification](PARITY_EQUALITY.md) also accounts for hidden randomness and the private slots.

This step covers $[0.115,0.157]$ with **72 boxes** in the noise and two flag probabilities. No enumeration of labelings is needed. The endpoints $0.115,0.157$ indicate where different estimates work. The [actual threshold](PARITY_THRESHOLD.md) is $p_\star\approx0.158955682874116$. The [overlap argument](PARITY_COLLISIONS.md) and the [full cover](PARITY_SOLUTION.md) continue the proof through $p=0.30$.

A [sharper bound for overlapping flags](PARITY_COLLISIONS.md) recovers the priority partition at equality under explicit scalar price conditions.

## What to measure

Take an arbitrary deterministic table of labels $S(i,j)$ for the two reports. The [reduction to tables and lifting of ties](PARITY_EQUALITY.md#what-the-checker-must-distinguish) suffice to handle the original problem. Let $I=\log 2-h(p)$ and $t=V(p)$. Suppose each of

$$
A=H(S\mid X),\qquad B=H(S\mid Y),\qquad J=I+A+B-H(S)
$$

is at most $t$. If no realized label has surprise at most $2t$, the [agreement gate is forced](PARITY_EQUALITY.md#why-the-gate-is-forced). Otherwise call such a label silence and let $D$ indicate any other label. The [sharp gain bound](PARITY_MASKS.md#a-sharp-bound-per-exceptional-outcome) gives $m=E D<0.31$.

Flag rows and columns where the conditional probability of $D=1$ reaches $\theta$. Write $x,y$ for the **unconditional** masses of the two flags, and $d_i,e_j$ for the conditional announcement probabilities. We use $\theta=0.535$. The entropy chord gives $1.3(x-m)\le A$ and $1.3(y-m)\le B$. Since $t\le0.219$, both flag masses lie in $[0,1/2]$. The density $g$ of the report law relative to the product of its marginals equals $2p$ on disagreements and $2(1-p)$ on agreements.

## The price inequality

Choose nonnegative prices $\alpha,\beta$ for the two singleton costs and put

$$
f_r(d)=-(1-d)\log(1-d)+r h(d).
$$

A proposed silent mass $M>0$ gives a tangent of slope $k=1+\log M$. A lower bound on $k$ works as well. Choose $\mu\ge0$ and set $K=k-\mu$ and $D_0=k-M-0.31\mu$. Then $D_0\le Km+(1-m)\log(1-m)$.

Keep only the contribution of silence to conditional mutual information. Its row and column terms combine with the binary lower bounds on $A,B$ to give

$$
J+\alpha A+\beta B\ge I+D_0+E f_\alpha(d_i)+E f_\beta(e_j)-E[D(K+\log g)].
$$

We distribute the last charge between the two reports. Pick base rates $L_X,L_Y$, credits $P_X(g),P_Y(g)$ and fixed payments $R_X,R_Y$ for marked rows and columns.

* When neither report is flagged, require $L_X+L_Y\ge K+\log g$.
* In a flagged row, require $f_\alpha(d_i)+E[D P_X(g)\mid i]\ge R_X$. The column test exchanges the readers.
* In an unflagged row, require $f_\alpha(d_i)$ to pay $L_X$ per announcement on unflagged columns and $K+\log g+P_Y(g)$ per announcement on flagged columns. Again exchange the readers for the column test.
* On the overlap allow a loss of $U$ per unit **product** mass, where $U\ge0$ and $U\ge g(K+\log g+P_X(g)+P_Y(g))$ at both densities.

On a cell with one flag, the credit cancels. The overlap costs at most $xyU$, independent of how the flags are spread over the bit values. The [resulting inequality](../Rati/Condensation/ParityFlagDual.lean) is

$$
\boxed{\quad (1+\alpha+\beta)t\ \ge\ I+D_0+xR_X+yR_Y-xyU.\quad}
$$

A strict violation at every possible $(x,y)$ excludes the frequent candidate, including a tie.

## Finite tests for each report

**Flagged rows.** Given one row, the masses $a,b$ of announcements on disagreeing and agreeing columns satisfy $0\le a\le p$, $0\le b\le1-p$ and $a+b\ge\theta$. Since $p\le\theta\le1-p$, the minimum of

$$
f_\alpha(a+b)+aP_X(2p)+bP_X(2(1-p))
$$

occurs at one of $(p,1-p),(0,1-p),(0,\theta),(p,\theta-p)$. See [ParityFlagCorners](../Rati/Condensation/ParityFlagCorners.lean).

**Unflagged rows.** Write $H(d)=f_\alpha(d)-L_X d$. Require $H(\theta)\ge0$ and for each density require

$$
yg(K+\log g+P_Y(g)-L_X)
\le \min\{H(\min(yg,\theta)),H(\theta)\}.
$$

Average these bounds over flagged columns using their marginal weights, substituting zero wherever the cell is silent. The mean of the clipped arguments is at most $d_i\le\theta$. Concavity gives the bound at the mean and then at $d_i$ by interpolating with $\theta$. [ParityQuietEnvelope](../Rati/Condensation/ParityQuietEnvelope.lean) handles empty flags too. [ParityFlagPayments](../Rati/Condensation/ParityFlagPayments.lean) combines both row tests.

## Checking whole boxes in Lean

Store $xP_X(g),yP_Y(g)$ at the two endpoints of each marginal interval. A zero width has zero scaled credits. This makes the conditions for one width linear or convex while the other is fixed. In the unflagged test the two upper bounds mean that some $w\in[0,\theta]$ satisfies $w\le yg$ and the requested payment is at most both $H(w)$ and $H(\theta)$. This formulation interpolates even where clipping begins. See [ParityFlagPoint](../Rati/Condensation/ParityFlagPoint.lean) and [ParityFlagSegment](../Rati/Condensation/ParityFlagSegment.lean).

Hold the prices fixed between the two noise endpoints. The density is affine, $g\log g$ is convex, and $f_r(1-p)$ is concave. An entropy tangent at the upper endpoint bounds $t\le h(p)/2$ from above and $I-t$ from below. Thus [eight corner checks suffice](../Rati/Condensation/ParityFlagPrism.lean). [ParityFlagRegions](../Rati/Condensation/ParityFlagRegions.lean) joins the boxes and justifies exchanging the readers.

| Noise band | Boxes up to exchange | Lower bound on the entropy slope |
|---|---:|---:|
| $[0.115,0.145]$ | 12 | 1.774 |
| $[0.145,0.155]$ | 25 | 1.695 |
| $[0.155,0.157]$ | 35 | 1.680 |

A floating-point linear program proposed the prices. [ParityFlagRational](../Rati/Condensation/ParityFlagRational.lean) and [ParityFlagBox](../Rati/Condensation/ParityFlagBox.lean) prove the soundness of the rational tests. [ParityFlagCover](../Rati/Condensation/ParityFlagCover.lean) contains all the data and checks it with `decide +kernel`. The solver and the C++ checker are unnecessary for this proof.

Run `lake build Rati.Condensation.ParityFlagCover Rati.Condensation.ParityFlagReduction` to check the cover and `TiesOnFour.of_cover`. The [example](../examples/Condensation.lean) applies the resulting classification for all noise levels.
