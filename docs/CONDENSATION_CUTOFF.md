# What a public message must reveal

Give two people different reports $X$ and $Y$ of the same finite state $Z$. Join two possible states when **either** reader gets the same report in both. Write $J$ for the connected component of the state.

The graph answers two questions about the [limiting price](CONDENSATION_GENERAL.md) $R$.

* **Which facts can a public observer learn exactly at that price?** A deterministic fact $f(Z)$ is available precisely when it is constant on each component. Equivalently, either reader could have computed it alone.
* **How much conditional independence can be preserved?** If the reports are independent given $J$, publishing the component word works at zero price for the entire word. Otherwise, at price approaching $R$, independence can hold on every set of up to $k$ positions exactly when $k/n\to0$.

These are theorems about arbitrary finite two-reader sources. The states are the support of the law. A state may contain information absent from both reports. All prices below are in nats.

## Support and information are different

For instance, give the three rows below any strictly positive probabilities.

| State | First reader | Second reader |
|---|---|---|
| $a$ | 0 | 0 |
| $b$ | 0 | 1 |
| $c$ | 1 | 1 |

The first reader links $a$ to $b$ and the second links $b$ to $c$. The graph is connected. The missing pair $(1,0)$ precludes independence, so $R>0$. At that price, no nonconstant deterministic fact about a sampled row can be made public. Yet some public experiments can change the odds of the rows. Indeed a constant forecast has positive residual information and zero side costs, so it fails the tie required at a minimum.

The stronger statement concerns the randomized forecast $Q$ used in the [one-draw test](CONDENSATION_GENERAL.md#the-test-uses-just-one-draw). At **every** minimum of $P_Z(Q)$ and for every realized label $q$,

$$
\{z:\Pr(Q=q\mid Z=z)>0\}=\text{one whole component}.
$$

The label tells you the component and never rules out another state within it. Likelihoods within the component can differ. A stochastic readout of $Q$ can merge supports, so each output of an attainable channel has a union of components as its support. This necessary condition alone does not decide attainability. For deterministic readouts it gives the complete test.

Here is why the support statement holds.

1. Appending $J$ to $Q$ leaves both side costs unchanged and reduces the joint cost by $H(J\mid Q)$. At any minimum all three costs must tie. Thus $H(J\mid Q)=0$. [`optimal_reads`](../Rati/Condensation/OptimalComponent.lean) works for every fact that both readers can compute.
2. Suppose $q$ is possible at $a$ and impossible at $b$ although the first reader cannot tell the states apart. [Allow that label](../Rati/Condensation/LabelOpening.lean) at $b$ with small probability $t$. The first side gains at least $\mu(b)t\log(1/t)$ up to a loss linear in $t$. The other costs can rise by at most a constant times $t$. At $R>0$, the [quantitative tie](../Rati/Condensation/OptimalSupport.lean) forbids such a large gain relative to the extra price. At $R=0$, equality of conditional entropies already forces identical label laws along each edge.
3. [Follow a path](../Rati/Condensation/OptimalComponent.lean) to fill out the component. [`common_iff` and `readers_iff`](../Rati/Condensation/ExactCommon.lean) then recover the original common part from the large-block experiment problem.

## The order of inspection

Take an iid word of length $n$. The observer sees one public message $S$. Ask only that for every set of at most $k$ indices, conditional on $S$ the selected **states** are independent. Their conditional laws may vary with both the message and the index. This allows a much wider class of codes than a prescribed [exact view](CONDENSATION_GENERAL.md).

If $R>0$, for every $\tau>0$ there exists $c>0$ depending only on the source, reports and $\tau$ such that
$$
2\le k\le n,\quad k\ge\tau n
\quad\Longrightarrow\quad
\operatorname{objective}(S)\ge n(R+c).
$$
The same bound with a possibly smaller $c$ holds with arbitrary finite independent private masks, even chosen afresh for every length. More generally, if each report is refined while their mutual information stays the same, the excess above $nR$ for the **same message** retains at least the fraction
$$
\frac{R}{R+H(X\mid Y)+H(Y\mid X)}.
$$
See [`fraction_price`](../Rati/Condensation/FractionPrice.lean) and [`word_message_gap` and `fraction_refined`](../Rati/Condensation/FractionRefinement.lean).

For any sequence eventually satisfying $1\le k(n)\le n$, the [order theorems](../Rati/Condensation/ExactOrder.lean) give both directions.

* **Independence alone** is possible with total price $nR+o(n)$ iff the source permits perfect condensation or $k(n)/n\to0$. In the perfect case [`perfect_product`](../Rati/Condensation/PerfectCommon.lean) gives the full component word at price exactly zero.
* **A prescribed exact view $K$ on an imperfect source** is possible at that price iff some minimizing $Q$ simulates $K$ **and** $k(n)/n\to0$. The equivalence includes independent private masks. The forward direction about which $K$ are attainable for more general refinements also assumes their joint reports give no additional state information beyond the original reports.

The price condition means that for every $\varepsilon>0$ all sufficiently long words admit a code of cost at most $n(R+\varepsilon)$. Each code works simultaneously for every preselected tuple. No approximation of the specified tuple laws is allowed. For a **prescribed label on a perfect source**, [a fixed positive fraction](CONDENSATION_LABELS.md) is possible exactly when the label and the component simulate each other, with one exception. A constant component requires a constant label. In every positive case the total cost decays at least exponentially.

## What a loss of information costs

There are two ways to price a label $T$.

* Its **direct price** is $P_Z(T)$, the cost of taking $T$ itself as the one-draw forecast. [`directPrice`](../Rati/Condensation/DirectPrice.lean) computes it from the joint table.
* Its **minimum price** is the least $P_Z(Q)$ over all forecasts that can simulate $T$. This optimizes over what the code can use internally.

Set $M=R+I(X;Y)$. Every minimizing forecast carries exactly $M$ nats about $Z$. For a label available at the limit $R$, put $d=M-I(Z;T)$. The [information bounds](../Rati/Condensation/InformationPin.lean) give
$$
0\le P_Z(T)-R\le d,\qquad
R\,d\le\big(H(X\mid Y)+H(Y\mid X)\big)\big(P_Z(T)-R\big).
$$
In particular, $T$ itself is a minimizing forecast exactly when $d=0$. This equivalence includes perfect sources. The direct price is unchanged by replacing a channel with a decision-equivalent one.

For an imperfect source, fix any $\varepsilon>0$. If $d\ge\varepsilon$, every exact view through $2\le k\le n$ costs at least
$$
nR+c\,k\log(en/k)
$$
for some $c>0$ depending only on the source, the reports and $\varepsilon$. [`loss_gap_on`](../Rati/Condensation/InformationGap.lean) is uniform in the target, its alphabet and the two independent masks. [`direct_gap`](../Rati/Condensation/DirectGap.lean) gives the same order under a fixed positive gap in direct price. The lower bound also applies to targets outside the attainable set. It makes no claim of a matching upper bound for every source.

## How the graph forces a price gap

There are two ways a public record could appear cheap. The past might contain a large amount of useful information missing from a single-position view. Or single-position views might already be nearly optimal. The proof handles both.

Write $\Delta=\operatorname{objective}(S)-nR$ and
$$
D=\sum_i H(Z_i\mid S)-H(Z^n\mid S).
$$
Here $D$ measures the dependence left in the word after seeing $S$. In particular, it sees dependence that no individual pair of positions can detect.

**First control the past.** Imagine predicting $Z_i$ using $S$ and all earlier states. Each reader can reproduce most of that prediction from $S$ and just their own earlier reports. For example, [`history_loss`](../Rati/Condensation/HistoryPrice.lean) gives
$$
R\sum_i I(Z_i;Z_{<i}\mid S,X_{<i})\le H(Y\mid X)\,\Delta.
$$
If past states change many predictions substantially, threshold the changes in probability of a single state. [Select some answers](../Rati/Condensation/HistoryRecord.lean) to form a record $T$ which still witnesses the changes. Each reader can predict those answers well. A [bound on extra shared information](../Rati/Condensation/SupplementPrice.lean) makes $H(T\mid S)$ at most a constant times $\Delta$ at any fixed accuracy. But [conditional independence through order $k$](../Rati/Condensation/MomentSupplement.lean) makes it expensive for such a record to move many marginal probabilities. For every $\eta>0$, [`dependence_low`](../Rati/Condensation/MarginalHistory.lean) gives some $b>0$ with
$$
\Delta < b\,k\log(en/k) \quad\Longrightarrow\quad D\le\eta n
\qquad(2\le k\le n).
$$

**Then control the largest likelihood ratio.** Let $I$ be an independent uniform index and $Q=(S,I)$ the forecast of $Z_I$. Its one-position price is at most $R+(\Delta+D)/n$. For a posterior $q$ define
$$
g(q)=\log\max_z\frac{q(z)}{\mu(z)}
      -\sum_{z:q(z)>0}q(z)\log\frac{q(z)}{\mu(z)}.
$$
The maximum exceeds the average unless the likelihood ratio is constant on the support. By the component theorem, at a minimum equality for every label would leave the forecast informative only about $J$. That would make both side costs zero, impossible when $R>0$. [Compactness](../Rati/Condensation/PosteriorStability.lean) makes the [positive lower bound on the average of $g$](../Rati/Condensation/PeakStability.lean) uniform near the minimum, even with no bound on the message alphabet.

Finally, in any $k-1$ positions choose states simultaneously maximizing their individual likelihood ratios. Conditional independence leaves the posterior of every other position unchanged by that choice. [Averaging over subsets](../Rati/Condensation/PeakSelection.lean) yields
$$
(k-1)\,\mathbb E\,g(\Pr(Z_I=\cdot\mid S,I))
\le H(S\mid Z^n)+D\le\Delta+D.
$$
For $k\ge\tau n$ the left side stays a positive fraction of $n$. The first step lets us make the right side smaller than that fraction if $\Delta/n$ is sufficiently small. This proves the gap.

For every imperfect source, the [square-root theorem](CONDENSATION_ROOT_GENERAL.md) gives matching finite bounds on fully informative minimizers from triples onward. For [noisy parity](CONDENSATION_ORDER.md) more is known, including [matching finite price bounds](CONDENSATION_PRICES.md) which distinguish a lossless forecast from every fixed loss of information. The cutoff above does not require that classification.
