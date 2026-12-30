# Which distinctions must a logical inductor remember?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [C1. What forces a distinction?](LOGICAL_INDUCTION_FRONTIERS.md#c1-what-forces-a-distinction) · [Context learner](../Rati/Condensation/ContextLearning.lean)

Two claims pay on opposite outcomes of a coin. If the outcomes always remain possible together, a market can price both at one half and forget which claim was requested. If either outcome can become certain forever, the market must remember. **Which mergers work together when the possible evidence paths are restricted?**

## One balance test per terminal support

Let $H$ be a finite set of hypotheses. Inputs $x$ and future queries $z$ can range over arbitrary types. Payoffs $v_w(x,z)$ and prices are rational. Fix any family of decreasing evidence streams $W_0\supseteq W_1\supseteq\cdots$ in $H$. A record $r(x)$ must work across the entire family. Each stream may have its own market. Every day, inputs with the same record must get equal prices for the same query.

Safety uses [every schedule](../Rati/LogicalInduction/Market.lean) of finite signed rational portfolios, without a time or size bound. Exploitation means cumulative profit is bounded below and unbounded above over all pairs of dates $n$ and worlds $w\in W_n$.

[`supports_iff`](../Rati/Bridge/RestrictedContext.lean) gives an exact test. For every nonempty terminal support $S=\bigcap_n W_n$, find strictly positive rational weights $\mu_S$ on $S$ such that

$$
\sum_{w\in S}\mu_S(w)\big(v_w(x,z)-v_w(y,z)\big)=0
\qquad\text{whenever }r(x)=r(y).
$$

One vector must work for **all** pairs and queries on that support. It can change between supports. Empty terminal supports impose no constraint. If every singleton is a possible endpoint, `separates_iff` recovers the [original pointwise test](../Rati/Bridge/ContextMarket.lean).

* **Necessity.** [Rational Stiemke separation](../Rati/Math/RationalStiemke.lean) reduces even infinitely many equations to at most $|S|$ tests. If balancing fails, a signed combination of at most $|S|$ spreads pays nonnegatively throughout $S$ and strictly positively somewhere. It costs zero under every market reading the record. Repeat it daily. Finitely many hypotheses imply eventual stabilization, so the transient losses are bounded. This argument needs only constant portfolios and assumes nothing about how prices were chosen.
* **Sufficiency.** For each possible endpoint use its weighted mean whenever that support is observed. Post zero on other supports. Eventually the quotes are fixed and the [weighted capital bound](../Rati/LogicalInduction/FinitePosterior.lean) protects against every schedule. The [tail comparison and simultaneous selection](../Rati/Bridge/RestrictedContextMarket.lean) prove `causal_iff`. One rule seeing only today's plausible set, the record and the query suffices. It never has to detect the last elimination.

## Minimum size and a coarsest record can differ

[Four Boolean events](../examples/RestrictedContext.lean) on five permanently plausible worlds illustrate the obstruction.

$$
A=\{0,1\},\quad B=\{2,3\},\quad C=\{0,2\},\quad D=\{1,3,4\}.
$$

Any three can share a price. But merging $A$ with $C$ and $B$ with $D$ gives the free portfolio $C+D-A-B$, paying one on world 4 alone. Two memory states suffice. No feasible record makes every individually feasible merger.

[`coarsest_iff_pairwise`](../Rati/Bridge/RestrictedContextOrder.lean) characterizes when a coarsest record exists. Every two feasible **records** must have a common feasible coarsening. This suffices even for infinite input types. A failed attempt to combine all mergers would already fail on finitely many, which can be combined two records at a time.

## Can the representation change over time?

Fix a sequence of records shared across streams. Allow the price gap for each pair and query to tend to zero on dates when that pair shares a record. [`dynamic_iff`](../Rati/Bridge/RestrictedContextDynamic.lean) identifies exactly the static test to apply. Merge all pairs that coincide arbitrarily late and take the equivalence closure. Alternating the two partitions isolating $A$ and $B$ above fails this test even though each alone is optimal.

The key [`separates` lemma](../Rati/Bridge/RestrictedContextLimits.lean) combines Cauchy basket prices with non-dogmatism. A basket nonnegative on every survivor and positive on at least one survivor must eventually have a price bounded away from zero. In a failed finite subsystem some fixed comparison must therefore stay apart on all sufficiently late dates. The comparison and margin can depend on the market.

Varying the code cannot reduce finite memory capacity. Representatives of distinct recurrent classes must eventually receive distinct codes on any finite sample. With finitely many inputs, exact daily factorization is possible too. [Infinitely many inputs](../examples/RestrictedContextBounds.lean) permit a fresh erroneous merger every day that no fixed pair repeats indefinitely.

## What does one prior cost?

[`conditioning_iff`](../Rati/Bridge/RestrictedContextPrior.lean) assumes the observed supports, including transients, are closed under nonempty intersections. Group hypotheses by membership in those supports. A common strictly positive prior works exactly when every observed group balances separately. Intersecting and subtracting supports isolates each group. Adding the group weights supplies a prior. Along one chain this tests each eliminated cohort as well as the survivors.

[Three worlds](../examples/RestrictedContextPrior.lean) separate this requirement from causal pricing. Merge the event $\{0\}$ with its complement. On $\{0,1\}$ use equal weights. On $\{0,1,2\}$ double world 0's weight. One prior would require $\mu_0=\mu_1=\mu_1+\mu_2$, contradicting positivity. For arbitrary support families `prior_finite_test` instead pools equations across supports.

## What can be learned?

For action sequences, [`factors_iff`](../Rati/Bridge/RestrictedContextLearning.lean) transforms each output into its vector of weighted sums over possible endpoints. The original context learner can preserve those vectors. Assume $m>0$ representatives cover every original future payoff behavior. By `labels_iff`, a $k$-state record exists exactly when the representatives admit one labeling with $k$ available labels and positive weights per endpoint balancing every equal-label pair on words of length **below** $\min(m,k)$. Refinement adds a row distinction per new probe until the table is stable. A [unary threshold machine](../examples/RestrictedContextBounds.lean) needs the full depth.

For finite action alphabets this gives finite systems once the cover, endpoints and hypothetical outputs are supplied. The causal existence proof neither discovers this information from a trajectory nor computes the balancing vectors.

## How many claims must be observed together?

On $h\ge1$ permanently plausible worlds let payoffs be Boolean. A teacher reports the exact joint law of every panel of at most $d$ claims under one unknown, strictly positive rational distribution. Each panel uses a single world for all answers. The weights that balance a record can differ from the teacher's weights.

Write $D(h)$ for the least $d$ determining **every proposed record's feasibility**. [Duplicating rows](../Rati/Bridge/RestrictedContextObservationExact.lean) shows that exactly $h$ worlds and at most $h$ worlds give the same problem. [The order theorem](../Rati/Bridge/RestrictedContextObservationOrder.lean) gives

$$
\max(1,\lfloor\log_2 h\rfloor)\le D(h)\le\max(1,\lceil\log_2 h\rceil).
$$

For $m\ge2$ the [parity construction](../Rati/Bridge/RestrictedContextObservationLower.lean) makes the upper bound exact throughout

$$
2^{m-1}+\max(1,\lfloor\log_2(m-1)\rfloor)\le h\le2^m.
$$

**Why the endpoint works.** If two teachers agree through order $d$ but differ on a longer panel, [split on a column](../Rati/Bridge/RestrictedContextObservation.lean) where both slices still differ. Each slice agrees through order $d-1$. Induction forces at least $2^d$ rows on each side. At equality every varying column is true on exactly half the rows. Otherwise one slice would have identical laws and could be subtracted without spending a query. The other slice would still need all $2^d$ rows. Thus [uniform weights](../Rati/Bridge/RestrictedContextObservationUpper.lean) balance every merger of varying columns. Strict positivity forces a constant column to merge only with the same constant. If all panel laws agree, the teachers share the same payoff profiles, so any obstruction transfers.

**Why nine worlds need four observations.** Use all eight assignments of four bits of one parity, plus one extra row. [Uniform teachers](../Rati/Bridge/RestrictedContextObservationPanels.lean) of opposite parity agree through order three. Each column reads at most one bit. [Flip a missing bit](../Rati/Bridge/RestrictedContextObservationCube.lean) to exchange parity classes while preserving the panel.

Write $E$ for the extra row and $X_i$ for the event that bit $i$ is true in the parity block. A single record requires $X_1,X_2,X_3,E$ to have equal weight $p$, matches $X_4$ with $X_1\cup E$, and matches $X_4\cup E$ with its complement. The four bit weights sum to $5p$, exactly the mass forced on the parity block. Odd rows have at least one true bit and some have three, which contradicts positivity. [For even parity](../Rati/Bridge/RestrictedContextObservationShift.lean), give $E$ weight one and every even assignment $1/8$. Add $5/2$ at zero and $1/2$ on each pair containing bit four. In general, [successive extra rows](../Rati/Bridge/RestrictedContextObservationWeights.lean) double in weight by matching each with an ordinary bit and all earlier extras.

**Open problem.** Is $D(17)$ four or five? By [finite reduction](../Rati/Bridge/RestrictedContextObservationFinite.lean), four fail exactly if two Boolean matrices pass three rational linear tests. The teachers must agree through order four, 16 or 17 rows must balance in one matrix, and a signed combination of spreads must certify failure on 17 rows in the other. [At most 17 column pairs](../Rati/Bridge/RestrictedContextObservationTables.lean) suffice. This is an identifiability result. It gives no sample complexity guarantee for noisy observations.
