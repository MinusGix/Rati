# What changes if we agree on the weights first?

Two labs are designing an [archive](CONDENSATION_DESIGN.md). They care about the separate costs of serving each lab and the cost of serving the pair. Suppose they can agree on how often each of these bills will count, even though they know nothing yet about the source.

**For any fixed weighting, ignorance of the law costs at most logarithmically many nats in total.** This holds uniformly over source laws, including laws that change with the sample length. The file also keeps the full statistical experiment and serves the requested instrument on a randomly marked record.

If the labs choose their weights **after** storage, [the regret theorem](CONDENSATION_REGRET.md) gives the exact rate at zero tolerance and a support test for when this costs nothing per sample.

## One price for each weighting

Write $Z$ for the source letter with law $P$, $X_0,X_1$ for the reports, $X_A$ for the tuple of reports in coalition $A$, and $w$ for a probability distribution on the three nonempty coalitions. Given an instrument $K$ and a tolerance $t\ge 0$, let $Q$ range over all finite signals from which a randomized reader can simulate $K$ within total variation $t$ on each possible state. Define

$$
C_A(P,Q) = I(Z;Q)+\sum_{j\in A} H(X_j\mid Q)-H(X_A),
\qquad W_w(P)=\min_Q\sum_A w_A C_A(P,Q).
$$

This is a weighted average of the *excesses*. The common information is charged once. In the joint bill the private costs add, while the credit for the original pair uses its joint entropy. [A finite table suffices](../Rati/Condensation/BudgetMinimum.lean) to attain the minimum. In fact the same compact search works for any continuous, coordinatewise increasing objective.

At a known law the [minimax price](CONDENSATION_MINIMAX.md) satisfies

$$
m_K(P,t)=\min_Q\max_A C_A(P,Q)=\max_w W_w(P).
$$

The maximizing weights exist. [`worst_weighted` and `weighted_converse`](../Rati/Condensation/CoalitionWords.lean) give this identity and its operational consequence. Every code serving the instrument and decoding both words pays at least $nW_w(P)$ on average under $w$, even with arbitrary private files, a randomized encoder and knowledge of $P$.

## What the universal file pays

Fix a visible alphabet of size $N$, the two reports, the instrument with $d$ outputs, $t,w$ and $n\ge 1$. [`weighted_archive`](../Rati/Condensation/WeightedArchive.lean) chooses one deterministic file and a single marked-record reader. The source law, the choice of hidden refinements with the same reports and target rows, and the eventual decision problem can all come later. The guarantees for the two original labs, the statistician and the auditor are [the same as before](CONDENSATION_DESIGN.md#what-the-users-get).

For the weighted file bill $V_{n,w}$ and the visible histogram $T$ the [sharper estimate](../Rati/Condensation/WeightedEstimate.lean) is

$$
0\le V_{n,w}-nW_w(P)\le
H(T)+Nb\log(n+1)+1+\log\log(1+b^n)+\log(3+Nd),
\qquad b=Nd+2.
$$

The right side is at most $(N(Nd+3)+1)\log(n+1)+1+2\log(Nd+3)$. These upper bounds are independent of the smallest positive probability and the size of the hidden alphabet. They concern entropy, with no claim of efficient computation.

## Why the fitting error disappears

1. **Keep the three budgets separate.** Pick a feasible vector $a(R)$ at each empirical law $R$. One [table](../Rati/Condensation/DesignTable.lean) realizes all three bounds together. In particular one can pick the vector minimizing $w\cdot a(R)$.
2. **Pay for the key exactly.** For a shared file that identifies $T$, the excess of coalition $A$ with raw private reports equals the average excess computed inside the classes plus $H(T\mid X_A^n)$. The [identity](../Rati/Condensation/HistogramMixture.lean) works for any finite key and any law. Before subtracting the original report entropies, combining the classes adds exactly $H(T)$.
3. **Subtract the original entropies at the end.** Put $U_w(P)=W_w(P)+\sum_A w_A H_P(X_A)$. Fix an optimal signal for the true source. Carry its conditional probabilities to another law $R$ supported on the same letters or a subset. The same simulator still works. The common information and private conditional entropies admit [linear upper bounds](../Rati/Condensation/BudgetTransport.lean) in $R$ with equality at $P$. Thus $U_w$ has a [supporting affine upper bound](../Rati/Condensation/GrossDesign.lean) there, and $\mathbb E U_w(\widehat P)\le U_w(P)$. The original word entropies are exactly $nH_P(X_A)$. Subtracting them leaves only the histogram and publication costs.

## How much is it worth knowing the source?

Suppose a tag $J$ selects a source $P_J$ and then $Z$ is drawn from that source. Write $P$ for the resulting mixture. A sharper statement about the gross optimum holds even if different components have different supports.

$$
0\le U_w(P)-\mathbb E_J U_w(P_J)\le I(J;Z).
$$

Equivalently, **both $U_w$ and $H-U_w$ are concave** on the closed simplex. Here $H(P)=H_P(Z)$. The lower bound follows by using the same conditional signal on each component. For the upper bound, sample a tag conditional on the letter, then use a component-optimal signal. Include the tag with that signal. Its common information cost increases by $I(J;Z)$, while each private cost is exactly the corresponding component average. The component readers can differ. Their decisions can be combined because the tag is available, and their rowwise loss bounds survive the mixture. See [`mixed_budgets`](../Rati/Condensation/SourceMixture.lean) and [`gross_jensen`](../Rati/Condensation/GrossMixture.lean).

The same tag also tells us something about the original reports. Put $L=\sum_A w_A I(J;X_A)$. Returning to excesses gives

$$
-L\le W_w(P)-\mathbb E_J W_w(P_J)\le I(J;Z)-L .
$$

The signs matter. A tag can make compression easier while also reducing the baseline against which we measure the saving.

### What this says about the empirical optimum

Take the tag to be a sample of $n$ iid letters and draw $Z$ uniformly from its positions. The mixture is the true law $P$, each component is an empirical law $\widehat P$, and $nI(J;Z)\le N-1$. The last step is the [empirical entropy estimate](../Rati/Condensation/ReportEntropy.lean). It bounds relative entropy by the chi-squared discrepancy and uses the [exact second moment](../Rati/Condensation/EmpiricalRate.lean). For the price after subtracting the credits, [`weighted_bias`](../Rati/Condensation/PriceBias.lean) proves

$$
\left|n\,\mathbb E W_w(\widehat P)-nW_w(P)\right|\le N-1.
$$

Even the maximum satisfies a one-sided estimate. Choose maximizing weights at the true law and use them as a lower bound at every empirical law. [`empirical_floor` and `rate_floor`](../Rati/Condensation/PriceBias.lean) give

$$
n m_K(P,t)-(N-1)\le n\,\mathbb E m_K(\widehat P,t).
$$

This includes the unrestricted price when the tolerance is one. These are statements about **bias**. The absolute value surrounds the difference of two expectations. A typical sample can fluctuate more.

At zero tolerance the [disclosure identity](CONDENSATION_DISCLOSURE.md) separates each weighted price into two terms. One is the weighted conditional information of the requested output. The other is an ordinary weighted condensation price for the two reports with that output attached.

## The order of choices matters

For each $P$ some $w(P)$ achieves the worst-bill price. The archive above is chosen **after** $w$ and **before** $P$. Substituting $w(P)$ would let the encoder depend on the unknown law. Also, an optimizer of a weighted average need not keep every bill below that average.

The [general archive](CONDENSATION_DESIGN.md#where-the-square-root-enters) controls all three bills against the worst-bill benchmark. Its uniform upper bound has a square-root term. The [unrestricted case](CONDENSATION_UNIFORM.md) admits a uniform $o(\sqrt n)$ improvement using agreement of the first-order scores. The fixed-weight comparison alone supplies no square-root lower bound.
