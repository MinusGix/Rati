# The common binary threshold

Give each reader a fair bit and an independent draw from the same biased coin. The two fair bits disagree with probability $0<p<1/2$. The coin bias can depend on $p$. Write $C_2(p)$ for the minimum worst excess over these laws, all finite extensions and all exact encoders. Use nats throughout, and let $h$ denote binary entropy.

**When does this extra randomness help?** The answer can be read from one three-way announcement. Choose $q$ so that
$$
\frac{h(pq)+h((1-p)q)}2=\frac{h(p)}2.
$$
On each side mark bit one with probability $q$. Announce the first mark, the second mark if the first is absent, or silence. Write $S$ for the announcement and $X,Y$ for the reports, with $X$ first. Then
$$
C_2(p)<b(p)\quad\Longleftrightarrow\quad I(S;X)>I(X;Y),
\qquad b(p)=\min\{h(p)/2,\log 2-h(p)\}.
$$
[The information test](../Rati/Condensation/ParityBinarySolution.lean) allows a different choice of bias and encoder to realize the saving. The announcement used in the test spends the whole gate budget on one singleton.

| Quantity | Certified open interval |
|---|---|
| First crossing $p_\Delta$ for a common binary law | $(0.160109564507229876,0.160109564507229878)$ |
| Critical atom $q_\Delta$ | $(0.127427698752478337,0.127427698752478343)$ |
| Peak $C_2(p_\Delta)$ in nats | $(0.219925758846261779,0.219925758846261782)$ |

The [ordered-test calculation](PARITY_ONSET.md#one-inverse-for-a-common-binary-law) gives a unique zero $p_\Delta$ of the information difference. [ParityBinaryThreshold](../Rati/Condensation/ParityBinaryThreshold.lean) proves that once arbitrary records can save, a saving remains possible at every higher noise below $1/2$. So the main challenge is a **lower bound at one point**. It must hold even if a shared encoder can assign a random label to each of the sixteen report pairs.

The proof works throughout $p_\Delta\le p\le0.16011$. On this interval it also proves [the exact minimum and the optimal common bias](../Rati/Condensation/ParityBinaryValue.lean). The upper endpoint is a limit of the verified estimates. The proof makes no claim of a change in behavior there.

A separate [high-noise proof](#the-high-noise-converse) gives the same formula on $0.3\le p<1/2$. The exact value over **all** common binary encoders remains open on $0.16011<p<0.3$. The onset of strict improvement over fair coins and the unique peak are settled over the whole range.

## Condition on the reports

For a shared record $L$, use [the two-reader reduction](../Rati/Condensation/TwoReader.lean) to write the least possible score with that record as
$$
M=\max\{A,B,J\},\quad
A=H(L\mid X),\quad B=H(L\mid Y),\quad J=I(X;Y)+A+B-H(L).
$$
The raw private records attain this score. Keep the conditional distribution of $L$ in every cell of the report table. [ParityBinaryLaw](../Rati/Condensation/ParityBinaryLaw.lean) and [ParityBinaryLift](../Rati/Condensation/ParityBinaryLift.lean) show that this preserves all three costs. Revealing a hidden seed to a reader could change the alphabet and destroy the common binary restriction.

Every strict saving gives a label of probability at least $\exp(-h(p))$. [Concentration](../Rati/Condensation/ParityRiseRange.lean) then gives a label $z$ of probability at least $0.69$. Call $z$ silence and let $m=\Pr(L\ne z)$. The proof also applies to a tie having such a frequent label. This condition matters because the ordinary gate ties at the crossing without one.

For reports $i,j$ write $P_{ij}=\Pr(X=i,Y=j)$, $R_{ij}=P_{ij}/(P_iP_j)$ and $d_{ij}=\Pr(L\ne z\mid i,j)$. Here $R$ is $2(1-p)$ on equal bits and $2p$ otherwise. Put $\phi(u)=-u\log u$ and $s_i=\Pr(L=z\mid X=i)$, with $s'_j$ defined on columns. The [exact decomposition](../Rati/Condensation/ParityBinaryReserve.lean) is
$$
J=I(X;Y)+\mathbb E\phi(s_X)+\mathbb E\phi(s'_Y)
    -\phi(1-m)-\mathbb E[d_{XY}\log R_{XY}]+D.
$$

The remainder $D$ is nonnegative. To see what it measures, fix a nonsilent label $\ell$ and put
$$
w_{ij}=\Pr(X=i,Y=j,L=\ell),\qquad
v_{ij}=\frac{\Pr(X=i,L=\ell)\Pr(Y=j,L=\ell)}{\Pr(L=\ell)} .
$$
An unused label contributes zero. For the others [sum over the cells](../Rati/Condensation/ParityBinaryDefect.lean)
$$
v_{ij}-w_{ij}+w_{ij}\log(P_{ij}/v_{ij}).
$$
Splitting the logarithm at $w_{ij}$ gives the relative entropy term against the product law plus $P_{ij}\phi(w_{ij}/P_{ij})$. Both are nonnegative with the usual zero conventions. This keeps track of two sources of cost, dependence given a label and randomness inside a cell.

## Find the two marked lines

Call a row or column marked if the conditional probability of a nonsilent label is at least $1/2$. The first step uses the slightly higher cutoff $0.538$. At this cutoff [37 rectangles](../Rati/Condensation/ParityBinaryScope.lean) force nonempty marked sets on both axes, one of mass below $0.11$ and both of mass below $0.39$. These bounds follow by applying linear combinations of the three budget inequalities to the two marked masses.

Let $x$ be half the smaller atom of the common coin. Each report on a given bit has mass $x$ or $1/2-x$. The first bounds imply $x\le0.11$. Lowering the cutoff to $1/2$ still cannot mark a line of mass at least $0.39$, since a newly marked line would contribute at least $0.39\cdot0.6$ nats by itself. Consequently [each marked set](../Rati/Condensation/ParityBinaryShape.lean) consists of one or both occurrences of the smaller atom.

[Sixteen cases over 112 intervals](../Rati/Condensation/ParityBinaryCases.lean) combine with the label estimates to reduce this to **one row and one column on the same bit**, each of mass $0.06<x<0.07$. The conditional silence probability on either is at most $0.06$ and $m\le0.155$. The common atom matters here. A marked mass is either $x$ or $2x$, so the [lower bound after accounting for overlap](../Rati/Condensation/ParityBinaryCheck.lean) is a concave quadratic in a single variable. Checking both endpoints suffices.

## What happens in the intersection?

Set $q=2x$ and $c=(1-p)q$. Conditional on either marked line, the other one occurs with probability $c$. Under the ordered rule one line has a constant label and the other has entropy $h(c)$. A stochastic encoder could try to split the collision between them.

The [collision inequality](../Rati/Condensation/ParityBinaryCorner.lean) shows that **at least one** marked line, with label distribution $u$, satisfies
$$
x\delta h(c)\le x\delta H(u)+D
$$
for the multiplier $\delta$ used below.

* If all atoms of $u$ are at most $1-c$, then $H(u)\ge h(c)$.
* If both lines concentrate on the same nonsilent label, its product law puts too much mass in the intersection. The relative entropy term pays the difference.
* If they concentrate on different labels, at least one of those labels has the smaller share of the intersection. The entropy inside that cell pays for its line's possible shortfall.

This is why the proof keeps $D$. Discarding it at the start would allow a randomized split to escape the comparison.

## Return to the ordered tests

Let $J_p(q,q)$ denote the ordered joint cost at equal marks and $s_p(q)=(h(pq)+h((1-p)q))/2$ the larger singleton. The [weighted comparison](../Rati/Condensation/ParityBinaryCompare.lean) gives
$$
J_p(q,q)+\delta s_p(q)\le J+\delta\max(A,B)\le(1+\delta)M.
$$
It uses a tangent at the ordered silence probability $1-2x+2(1-p)x^2$. The [line inequalities](../Rati/Condensation/ParityBinaryExact.lean) are exact at the full ordered lines. The collision estimate supplies the missing singleton cost.

Write $\beta$ for the [optimal ordered bias](../Rati/Condensation/ParityDiagonalBias.lean) and $V_\Delta$ for the ordered minimum including the gate. Take $\delta=1/5$ from $0.12$ to $\beta$ and $\delta=1/4$ from $\beta$ to $0.14$. At $\beta$ the weighted cost is exactly $(1+\delta)V_\Delta$. The [chord calculation](../Rati/Condensation/ParityBinaryChord.lean) bounds the cost at $q$ below by
$$
(1+\delta)\left(V_\Delta+\frac{|q-\beta|}{64}\right).
$$
The key detail is that the cost with two independent trial marks is concave in each argument separately. Interpolate both marks with the same weights $\lambda,1-\lambda$. The mixed costs have identical coefficient $\lambda(1-\lambda)$, so only their **sum** needs a lower bound. This lets [rational endpoint checks](../Rati/Condensation/ParityBinaryEnds.lean) prove the estimate all the way to the exact real root.

Putting the two inequalities together gives $V_\Delta+|q-\beta|/64\le M$. The ordered rule attains $V_\Delta$ and hence $C_2=V_\Delta$ here. A strict saving above the tie forces a frequent label at any minimizer, so the minimizing bias is unique up to exchanging the two coin faces. At the tie the gate is still available to every bias.

## The high-noise converse

For $0.3\le p<1/2$, the [optimal ordered bias](PARITY_ONSET.md#one-inverse-for-a-common-binary-law) $\beta$ gives the exact common binary optimum
$
C_2(p)=F(u),\quad u=\beta/2,\quad
F(y)=\tfrac12\{h(2py)+h(2(1-p)y)\}.
$
A fixed common binary mask law attains this value if and only if one face has probability $\beta$. This includes **every** finite extension, any shared alphabet and arbitrary decodable private records. See [`binary_value_high` and `binary_optimal_high_iff`](../Rati/Condensation/ParityBinaryHigh.lean). This is a restricted minimum, strictly greater than the value with [separately chosen masks](PARITY_EQUALITY.md#the-event-test).

Here is why two equal marks reappear. Suppose all three costs are at most $F(u)$. The joint cost of equal ordered marks is exactly $F(u)$ and $0<u\le1/58$. Choose a most frequent label as silence. Mark each row and column where the probability of a different label is at least one half. Let $x\le y$ be the unconditional probabilities of marked rows and columns, reversing the readers if needed.

1. **Few lines can be marked.** The two majority decisions estimate the same binary event. A chord under binary entropy bounds each decision error. The two decisions therefore rarely disagree. The [width bound](../Rati/Condensation/ParityBinaryWidth.lean) gives $x+y\le0.14$.
2. **An oversized mark leaves little room for mistakes.** Write $e$ for the probability of silence on an unmarked row and marked column. Write $R\ge0$ for the [joint cost left over](../Rati/Condensation/ParityBinaryReserve.lean) after accounting for silence. [The flag bounds](../Rati/Condensation/ParityBinaryObservation.lean) now work directly with the probability of silence in each cell, including stochastic channels. The [two successive estimates](../Rati/Condensation/ParityBinaryRadius.lean) give $x+y\le0.05$ and, for $y>u$,
   $
   x>0,\qquad 0.44e+R\le\frac{2(1.12)}{12}(y-u).
   $
3. **Only the lighter face can be marked.** If both bits of that face are marked on the larger side, the mark is independent of parity. The [entropy cost](../Rati/Condensation/ParityBinaryFlat.lean) then forces $0.9(y-u)\le1.6e$, contradicting the bound above. Otherwise each side has a single marked line and the common law forces $x=y$. Paying for the [intersection](../Rati/Condensation/ParityBinarySingle.lean) on one of the two sides requires $0.2(y-u)\le0.32e+R$, again impossible. The sides can be exchanged in this case because the two widths are equal.
4. **Both widths are forced.** With $x,y\le u$, the [joint lower bound](../Rati/Condensation/ParityBinaryHidden.lean) is at least the ordered joint cost at rates $2x,2y$. That cost decreases strictly in each rate here. Hence $x=y=u$ and the joint budget is tight. The [equality argument](../Rati/Condensation/ParityBinaryFit.lean) also rules out marking both bits of a face at equality, so the required atom has mass $2u$.

The argument uses inequalities uniform up to independence. The endpoint $0.3$ is where the current estimates start to apply.

## Consequences and verification

* [ParityBinaryOnset](../Rati/Condensation/ParityBinaryOnset.lean) proves the fixed-law criterion and the bound $|q-q_\Delta|<168(p-p_\Delta)$ for some atom of any saving bias through $0.16011$. [ParityBinaryDrift](../Rati/Condensation/ParityBinaryDrift.lean) bounds the movement of $\beta$ and $V_\Delta$.
* [ParityBinaryPeak](../Rati/Condensation/ParityBinaryPeak.lean) proves the unique peak over **all** noises. Above the crossing the ordered minimum decreases strictly. This upper bound suffices even where equality with $C_2$ is open.
* Run `lake build examples.CondensationAudit` to check the examples and their axiom dependencies. The [rectangle search](../tools/parity_scope.py) and [interval search](../tools/parity_shapes.py) are optional. Running each script with NumPy and SciPy compares its proposals with the imported Lean file. Lean verifies the rational inequalities and logarithm bounds independently.
