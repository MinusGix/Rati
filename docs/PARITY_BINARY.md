# The common binary minimum

Give each reader a fair bit and an independent draw from the same biased coin. The two fair bits disagree with probability $0<p<1/2$. The coin bias can depend on $p$. Write $C_2(p)$ for the minimum worst excess over these laws, all finite extensions and all exact encoders. Use nats throughout, and let $h$ denote binary entropy.

**One equation gives the minimum at every noise.** Let $S_q$ report the first mark, the second mark if the first is absent, or silence. Each reader marks bit one on a coin event of probability $q$. With the first reader denoted by $X$, write
$$
s_p(q)=H(S_q\mid Y)=\tfrac12[h(pq)+h((1-p)q)],\qquad
J_p(q,q)=I(X;Y)+H(S_q\mid X)+s_p(q)-H(S_q).
$$
Find the unique $\beta\in[0,1]$ satisfying
$$
s_p(\beta)=\min\{h(p)/2,J_p(\beta,\beta)\}.
$$
Then **$C_2(p)=s_p(\beta)$**. The [root theorem](../Rati/Condensation/ParityDiagonalBias.lean) supplies uniqueness and the sign for bisection. [ParityBinaryMinimum](../Rati/Condensation/ParityBinaryMinimum.lean) proves the formula for arbitrary records. Below the crossing use the agreement gate. At the crossing both the gate and the ordered rule work. Strictly above it the ordered rule attains the minimum and every optimal coin has an atom of mass $\beta$. The joint cost then ties the larger singleton, equivalently $I(S_\beta;X)=I(X;Y)$.

The same proof gives the value for any bound on the number of outcomes of a common law, sampled independently by the two readers.

| Permitted outcomes | Minimum |
|---|---|
| One | $b(p)=\min\{h(p)/2,\log 2-h(p)\}$ |
| Two | $s_p(\beta)$ |
| Three or more | [Unrestricted value](PARITY_PINNING.md) with two separately chosen mark probabilities |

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

The [ordered-test calculation](PARITY_ONSET.md#one-inverse-for-a-common-binary-law) gives a unique zero $p_\Delta$ of the information difference. To find the onset alone it suffices to exclude a strict saving there and use [persistence of savings](../Rati/Condensation/ParityBinaryThreshold.lean). The [local proof](#find-the-two-marked-lines) gives a quantitative stability bound through $p=0.16011$.

The full converse uses [a tangent at the proposed width](#the-tangent-at-the-proposed-width) for $p_\Delta\le p\le0.3$ and [a uniform estimate near independence](#the-high-noise-converse) for $0.3\le p<1/2$. The overlap and the endpoint $0.3$ reflect the proofs. The same formula applies across them.

## Condition on the reports

For a shared record $L$, use [the two-reader reduction](../Rati/Condensation/TwoReader.lean) to write the least possible score with that record as
$$
M=\max\{A,B,J\},\quad
A=H(L\mid X),\quad B=H(L\mid Y),\quad J=I(X;Y)+A+B-H(L).
$$
The raw private records attain this score. Keep the conditional distribution of $L$ in every cell of the report table. [ParityBinaryLaw](../Rati/Condensation/ParityBinaryLaw.lean) and [ParityBinaryLift](../Rati/Condensation/ParityBinaryLift.lean) show that this preserves all three costs. Revealing a hidden seed to a reader could change the alphabet and destroy the common binary restriction.

A strict saving gives a label of probability at least $\exp(-h(p))$. At the crossing the gate can tie without having such a label. For a candidate meeting the diagonal budget with such a label, [the surprise bound](../Rati/Condensation/ParityBinaryFrequent.lean) and [concentration](../Rati/Condensation/ParityRiseRange.lean) give a label $z$ of probability at least $0.69$ throughout $p_\Delta\le p\le0.3$. Call $z$ silence and let $m=\Pr(L\ne z)$.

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

First consider the local proof on $[p_\Delta,0.16011]$. Call a row or column marked if the conditional probability of a nonsilent label is at least $1/2$. The first step uses the slightly higher cutoff $0.538$. At this cutoff [37 rectangles](../Rati/Condensation/ParityBinaryScope.lean) force nonempty marked sets on both axes, one of mass below $0.11$ and both of mass below $0.39$. These bounds follow by applying linear combinations of the three budget inequalities to the two marked masses.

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

## The tangent at the proposed width

On $[p_\Delta,0.3]$, the [location theorem](../Rati/Condensation/ParityBinaryLocation.lean) leaves just two possibilities. Both readers mark one report, or both mark the light coin face regardless of the bit. In either case the total marked probability on each side is the same $x\in[0.011,0.08]$. The [certificates](../Rati/Condensation/ParityBinaryCoverage.lean) use 18 noise intervals and 792 cells. A trial at each endpoint bounds the budget throughout the interval. The checks apply to real probabilities between endpoints, including every possible common bias.

**Complete the marked lines.** Form the rectangle that is silent precisely when neither report is marked. Its nonsilent probability $m_0$ lies between $2x-2(1-p)x^2$ and $2x$. Its [joint contribution](../Rati/Condensation/ParityBinaryIdeal.lean) is at least $G(x)=J_p(2x,2x)$ even for marks on opposite bits. Write $F(x)=s_p(2x)$, $u=\beta/2$. The pin gives $F(u)=G(u)=C$ where $C$ denotes the proposed diagonal value.

**Choose the price at $x$.** For a single mark on each side use
$$
\delta=-G'(x)/F'(x)>0.
$$
The [joint curvature lemma](../Rati/Condensation/ParityBinaryCurvature.lean) gives concavity of $G$ up to $1/8$. Entropy gives strict concavity of $F$. Thus $G+\delta F$ has its maximum at $x$. The [tangent inequality](../Rati/Condensation/ParityBinaryTangent.lean) gives
$$
G(x)+\delta F(x)\ \ge\ G(u)+\delta F(u)=(1+\delta)C,
$$
strictly unless $x=u$. This step works without enclosing $u$ or deciding which side of it $x$ lies on.

**Compare with the actual label.** Use the slope $K=1+\log(1-m_0)$ for silence. For singleton price $r$ write $P_r(t)=\phi(1-t)+r h(t)$. A line meeting the opposite marks with probability $t$ has [credit](../Rati/Condensation/ParityBinaryAllowance.lean) $P_r(t)/t-K-\log R$ at density ratio $R$. This choice gives an [exact identity](../Rati/Condensation/ParityBinaryRectangle.lean) on the completed rectangle. For an unmarked line the price comes from the [secant](../Rati/Condensation/ParityBinarySecant.lean) of $P_r$ from the largest possible $t$ to $1/2$. Concavity makes the same secant work for all smaller $t$.

Write $i,j$ for the marked row and column. Keep a small margin in the [collision bound](../Rati/Condensation/ParityBinaryCollision.lean) and charge one reader. The [resulting comparison](../Rati/Condensation/ParityBinarySingleCost.lean) is
$$
G(x)+\delta F(x)+D/101+
\underbrace{K(m-m_0)-\phi(1-m)+\phi(1-m_0)}_{\ge 0}
+\frac{x}{20}(s_i+s'_j)\le J+\delta M .
$$
At $M\le C$ equality is forced throughout. Both lines are complete, $m=m_0$, $D=0$, $J=C$ and $x=u$. Since the report law is positive, [the entire silent set is determined](../Rati/Condensation/ParityBinaryTight.lean).

**Exclude the light face.** If both bits are marked on each side, unmarked reports alone contribute $W(x)=(1-x)h(x)$ per reader. At the pin, $W(u)>C$. Split the price equally using $-G'(x)/(2W'(x))$ per reader. The same tangent argument now gives a [strict contradiction](../Rati/Condensation/ParityBinaryFlatCost.lean). For both patterns the remaining [scalar tests](../Rati/Condensation/ParityBinaryTerms.lean) are [checked in Lean](../Rati/Condensation/ParityBinaryStationary.lean) by alternating bisections of noise and width. The resulting 47 rectangles include all boundaries.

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
* [ParityBinaryPeak](../Rati/Condensation/ParityBinaryPeak.lean) proves the unique peak over **all** noises. Above the crossing the ordered minimum decreases strictly. [ParityBinaryMinimum](../Rati/Condensation/ParityBinaryMinimum.lean) transfers the entire curve to $C_2$.
* Run `lake build examples.CondensationAudit` to check the examples and their axiom dependencies. The [rectangle search](../tools/parity_scope.py), [interval search](../tools/parity_shapes.py) and [noise interval search](../tools/parity_charts.py) are optional. Running each script with NumPy and SciPy compares its proposals with the imported Lean file. Lean verifies the rational inequalities and logarithm bounds independently.
