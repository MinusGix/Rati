# Condensation and learned concepts

**When do two observers have to discover the same distinction?** Suppose two instruments each return two bits. Across eight equally likely trials their possible reports are

| Left report | Possible right reports | Shared answer |
|---|---|---|
| 00 | 00, 11 | even |
| 01 | 01, 10 | odd |
| 10 | 01, 10 | odd |
| 11 | 00, 11 | even |

Pick any single bit on the left and any single bit on the right. All four outcomes occur equally often. Yet either instrument can tell us, with certainty, whether the two bits on the other instrument agree. Both can compute parity. **Everything they can independently recover in common is a function of that one bit.**

A market can learn to price new claims involving this rule. A controller can use it to detect an error. Neither fact tells us whether parity names the physical property we care about, how expensive it was to discover, or whether it will survive a change to the wiring. Those questions motivate this project.

The [Lean example](../examples/Condensation.lean) proves the component characterization for these eight contexts. Run `lake build examples/Condensation.lean` from the Rati root. The [library](../Rati/Condensation.lean) builds with `lake build Rati.Condensation`.

For the central results in one worked example, see [What must a concept preserve?](CONDENSATION_SYNTHESIS.md). [What survives compression?](CONDENSATION_FRONTIERS.md) maps the wider set of results and open questions.

[One observation, three memory budgets](CONDENSATION_RECORDS.md) asks how many labels to keep when the recipient chooses the task later. It connects learnable concepts to decision memory and inference from an agent's behavior.

## What is established

| Question | Status |
|---|---|
| Which facts can several readers learn from noisy reports? | **Checked** [finite bounds, the limiting graph and a two-reader action example](CONDENSATION_LEARNABLE.md) |
| What can every view recover separately? | **Checked** in [CommonPart](../Rati/Condensation/CommonPart.lean), including changes to the observation menu and support |
| When can these records be consistently recombined? | **Checked** in [Support](../Rati/Condensation/Support.lean) for a specified support condition |
| Which tasks and scores can use this information? | **Checked** in [Decision](../Rati/Condensation/Decision.lean) for exact records |
| Is there a physical interpretation of the graph? | **Checked** in [Energy](../Rati/Condensation/Energy.lean) and [Resampling](../Rati/Condensation/Resampling.lean) for exact recovery and optimal squared loss |
| What survives a small perturbation? | **Checked** for [noisy parity](#noisy-parity-with-the-masks-intact), including the sharp spectral gap and the discontinuity of the canonical score |
| Can arbitrarily large extensions approach perfection without reaching it? | **No.** [A bounded minimum](CONDENSATION_MINIMUM.md) exists. For two readers at most two extra worlds suffice |
| Can a stochastic concept beat the best deterministic one? | **Checked** for [noisy parity with fair binary masks](NOISY_PARITY.md). Any genuine randomization of a contributing slot costs strictly more than the minimum |
| Can independent private masks change that minimum? | **Yes**, exactly above the [threshold near $0.158956$](PARITY_THRESHOLD.md). Lean checks the [unrestricted converse](PARITY_SOLUTION.md) |
| Once the code is fixed, can we learn a new noise rate from its labels? | [Two test settings order all one-pair optima](PARITY_FROZEN.md). A threshold rule on the gates beats every rule on 43 times as many ordered records in worst-case regret |
| Which distinctions can we forget? | [Equal forecasts](CONDENSATION_FORECASTS.md) characterize the coarsest reports preserving total correlation. Perfection is invariant for any finite family |
| Can the bits and noise be recovered from counts? | [Exact recognition and a robust covariance fit](PARITY_RECOVERY.md) work without supplied bit labels. [Finite-sample bounds](PARITY_SAMPLING.md) cover noisy counts and a [sequential test](PARITY_SAMPLING.md#checking-an-unbounded-stream) controls all checks on one stream |
| How close do $k$ fair bits per reader get? | [Compute the two cutoffs](PARITY_SEARCH.md) within $2^{-k}$ nats of the unrestricted minimum, with both prices in a certified interval |
| What does reusing one law at every noise cost? | [Exactly 0.89712517… bits per reader](PARITY_COMMON_MASK.md) for arbitrarily small error, with a finite rational test for every smaller cap |
| Can rational masks attain the unrestricted minimum? | [For rational noise](PARITY_RATIONAL.md) they attain it exactly through the crossing. Above it they approach it with a strict gap for every finite supply |
| How much local detail does the optimum need? | [Three reports per reader](CONDENSATION_PRIVATE.md) above the crossing. The minimum is nine worlds, even for arbitrary refinements preserving the bits and their mutual information |
| Which mask laws help immediately above the crossing? | [Two fixed events](PARITY_ONSET.md) give an exact test. Identical binary laws leave a whole interval without savings |
| Which noise level is hardest? | The [unique peak](PARITY_PEAK.md) is at the threshold, where both constructions attain the minimum. [Compute its location and value to any precision](PARITY_PEAK.md#arbitrary-precision) |
| What is the new minimum? | [Pinning by equal pairwise information](PARITY_PINNING.md) gives the score for all $0<p<1/2$. [All optimizers](PARITY_EQUALITY.md) are gates or ordered flags |
| Can a smaller mask simulate a larger one? | [The event probabilities decide](PARITY_SIGNALS.md). Three message labels suffice, with [a sharp example](PARITY_SIGNALS.md#a-sharp-three-label-example) |
| Which communication patterns help? | [Nine optima and their hardest noises](PARITY_MODELS.md), [one sender and the entropy dual](PARITY_DIALOGUE.md#one-message-and-the-entropy-dual) |
| Which tied replies protect later decisions? | [Every optimal answer and its prediction errors](PARITY_REPLIES.md), [worst loss for an unknown task](LEARNING_COMPARISON.md) |
| Which reader needs a private coin? | [One active mask and two copies of one binary law](PARITY_PUBLIC_MASKS.md), [a shared prediction can cost more](PARITY_PUBLIC_MASKS.md#one-guess-or-two) |
| What changes with one reply? | [The exact budget region, two forecasts at one price](PARITY_DIALOGUE.md) and [why two messages suffice with free laws](PARITY_DIALOGUE.md#why-two-messages-suffice), [a fixed law needing three](PARITY_DIALOGUE.md#a-fixed-law-that-needs-exactly-three-messages) |
| What can two senders do separately? | [One threshold at $0.08911933\ldots$](PARITY_PARALLEL.md), a full budget region and an exact [test for fixed masks](PARITY_PARALLEL.md#holding-the-laws-fixed) |
| When can two copies of the same biased coin help? | [Exactly above $0.16010956\ldots$](PARITY_BINARY.md). One scalar equation gives the exact best score for every $0<p<1/2$ |
| How well does an optimal shared record predict parity? | [Optimal one-pair errors](CONDENSATION_FRONTIERS.md#an-operational-separation) differ by over 31 percentage points on the same source. [Long-word errors](CONDENSATION_BLOCKS.md#what-can-be-predicted-from-the-message-alone) range from $p$ to $1/2$ in the limit |
| Can one encoder handle tasks chosen later? | [One fair bit suffices](CONDENSATION_DECISIONS.md) to calculate the best limiting performance for any finite additive test on noisy parity |
| How many tests certify all later decisions? | [One prediction at the least limiting cost and two tasks for arbitrary records](CONDENSATION_TRANSFER.md), [the general action count](LEARNING_DECISION_TESTS.md) |
| When is a constant shared record optimal? | [Sharp onset for long words](CONDENSATION_SILENCE.md) with finite tests for any mask laws. |
| How soon does grouping help? | [Two pairs](CONDENSATION_TWO.md) strictly improve both prediction and cost at every interior noise. |
| Can one table work at every noise? | [Yes](PARITY_ARCHIVE.md#one-table-for-every-noise). One deterministic table per length attains the limiting price uniformly, predicts both words and preserves every test of the noise exactly. |
| How much does a better forecast cost? | [The prediction curve](CONDENSATION_PREDICTION.md) gives the exact long-word excess and a closed-form price rule, with a strict gap at every finite length for positive error budgets |
| Can a word supply an independent copy on every inspected tuple? | [One successful pair](CONDENSATION_COPY.md) suffices for a positive inspection fraction for any finite shared law. For bits, an [integer polynomial test](CONDENSATION_BITS.md) classifies all biases and decides when one rule works at several biases. |
| Can we test a single order on a finite alphabet? | [Integer polynomials with vanishing Taylor terms](CONDENSATION_JETS.md) characterize signed scores. For mixed sources, signs at the compatible probability vectors give actual events from order two on. |
| Can one finite cutoff tell us about higher orders? | On a mixed source, [one cutoff of at least two forces unbounded finite cutoffs](CONDENSATION_JETS.md#from-a-pair-to-the-entire-sequence). Each attainable positive cutoff occurs densely among tag biases. |
| Which laws can be supplied repeatedly? | [A ring, a number field and a finite list of real embeddings](CONDENSATION_SAMPLING.md) test all finite tags on the same source. One repeatable nonconstant bit makes them dense, even when an exact fair bit is impossible. |
| How long a seed is necessary? | [Exact local sampling](CONDENSATION_RATE.md) takes $\Theta(r\log(en/r))$ letters for every repeatable nonconstant tag on **any finite source**, for $2\le r\le n$. [The finite-alphabet theorem](CONDENSATION_FRACTION.md) makes unbounded free orders equivalent to a positive fraction for every fixed finite experiment, even [without a fair coin](CONDENSATION_CONSENSUS.md). |
| Can a label stop at any prescribed positive order? | [Yes, on one cube-root source](CONDENSATION_ORDERS.md). A test on conjugates decides which [channel rows](CONDENSATION_ROWS.md) work through all fixed orders on any common bit. |
| When does a fresh label cost exactly zero? | [Uniform and biased shared words](CONDENSATION_ZERO.md) separate literal zero from exponentially small cost, even with independent private masks. |
| Can a sample tell us the exact inspection order? | [Learning the order](CONDENSATION_LEARNING.md) depends on whether an ordinary draw is promised. A [single classification theorem](LEARNING_CLASSIFICATION.md) also explains why [the mask decision](PARITY_SAMPLING.md#deciding-at-every-fixed-population) is pointwise learnable. |
| Can a finite table decide this for an unbounded number of inspections? | [The rational classification](CONDENSATION_RATIONAL.md) proves unbounded orders are equivalent to a positive fraction. `Weights.priceClass` also tests for exponential cost and for a positive excess per letter. |
| Which observations can a public message realize on any finite source? | [One forecast test](CONDENSATION_GENERAL.md) decides exact views on all small groups. [The original graph](CONDENSATION_CUTOFF.md) determines all available deterministic facts and the exception to the sublinear cutoff. [A chain rule](CONDENSATION_PROJECTION.md) prices information hidden by both reports. |
| Does encoding many pairs together help? | [The limit is strictly cheaper](CONDENSATION_BLOCKS.md) at every imperfect finite pair, even with arbitrary independent masks at any fixed length |
| How much can masks save as the reports approach independence? | [Sharp savings near independence](PARITY_HIGH_NOISE.md) gives a two-sided estimate with an explicit pair of identical binary masks |
| What does symmetry cost? | [Symmetry and bundles](PARITY_SYMMETRY.md) gives the Lean optimum for a symmetric bit, a general bound for joint errors and exact small examples |
| When do concepts form larger groups? | [Coarse graining](PARITY_SCALE.md) gives an exact reduction for coherent groups, five-bit optima and a large-word bound without prescribed groups |
| When does another level matter? | [Critical prices and fixed points](PARITY_CRITICAL.md) derives the leading switch price, a priority rule on rare inputs and a continuum decision problem for sparse disagreements |
| Can optimal concepts be fixed points? | [Continuum phases](PARITY_CONTINUUM.md) gives an exact sparse parity decision, bounds successive changes with intensity and shows what retaining a table of alternative decisions preserves |
| Can a dense phase survive? | [Dense splits](PARITY_DENSE.md) proves re-entry for coherent cells and derives necessary mixing and coverage properties for unrestricted competitors |
| Can the same parts cover many inputs? | [Candidate coverage](PARITY_COVERAGE.md) gives the sharp limiting hit rate and proves that a dense winner needs groups of six mutually reusable parts |
| Are six-way groups enough? | [Six-way reuse](PARITY_REUSE.md) constructs the groups, proves eventual return for all selectors of this family and gives a stronger unrestricted coverage test |
| Can smaller fragments predict large concepts? | [Inverse coverage](PARITY_INVERSE.md) derives a half-overlap test, its square-root window and a price-dependent reuse bound |
| What does repeated refinement cost? | [Recursive coverage](PARITY_RECURSION.md) forces a logarithmic hierarchy of recombinations and separates hidden-level information from endpoint dependence |
| Can independent hierarchies share a cause? | [Latent cuts](PARITY_LATENT.md) gives simultaneous decoding on three unions and proves re-entry for conditional product explanations of sublinear information cost |
| Does persistent suppression force a shared local record? | [Local reconstruction](PARITY_RECONSTRUCTION.md) constructs joint organization with vanishing local correlations on the unique parity solutions and proves re-entry for a fixed family of parity tests |
| How much competition between decompositions is necessary? | [Multiplicity](PARITY_MULTIPLICITY.md) forces five simultaneous hits and gives a capped count for testing whether rare clouds explain the collisions |
| Can scores bound decision regret? | **Checked** in [Transfer](../Rati/Condensation/Transfer.lean) for bounded action values on the source bundle |
| What drives approximate correspondence? | **Checked** in [Approximate](../Rati/Condensation/Approximate.lean) for an abstract monotone submodular function with explicit leaf bounds |
| What could an inductor learn from a concept? | **Checked** in [Market](../Rati/Condensation/Market.lean) for a supplied family of relations and an admitted trader |
| Does a perfect model exist on any finite extension? | **Checked** in [Canonical](../Rati/Condensation/Canonical.lean). One total score on the canonical model decides existence. |
| Can we run the test without logarithms? | **Checked** in [Local](../Rati/Condensation/Local.lean) and [Check](../Rati/Condensation/Check.lean), with exact rational witnesses |
| Can we compare two imperfect finite models? | **Checked** in [Correspondence](../Rati/Condensation/Correspondence.lean) and [Coupling](../Rati/Condensation/Coupling.lean), including separate probability spaces |

The mathematical starting point is Sam Eisenstat's [*Condensation: A Theory of Concepts*](https://openreview.net/pdf?id=HwKFJ3odui). Section and equation numbers below refer to that manuscript. The [follow-up on varieties of objectivity](https://www.alignmentforum.org/posts/89GJeixwhFHLWxNbX/research-directions-in-condensation-varieties-of-objectivity) emphasizes a central difficulty. We need conditions that admit interesting examples while still forcing meaningful correspondence.

For the central research questions, jump to [the canonical existence test](#canonical-existence-for-perfect-condensation), [the physical picture](#3-a-physical-picture-of-shared-information), [score bounds](#can-the-scores-themselves-certify-approximate-agreement), [value translation](#does-translation-preserve-the-goal), [logical induction](#6-what-would-it-mean-to-learn-a-mathematical-concept) or [LocaleLean](#8-from-finite-events-to-localelean).

## 1. What the paper buys us

Fix observed variables $X_i$ indexed by a finite set $I$. A model supplies a variable $Y_B$ for each nonempty $B\subseteq I$. Think of $B$ as the list of observations to which that variable contributes. Constant slots cost nothing. The variables may live on an extension of the observation space. A handful of coin flips can give evidence about a bias without determining it.

Keep three tuples distinct.

| Tuple | Which slots it contains | Why it matters |
|---|---|---|
| $Y_{\cap A}$ | $B$ meeting $A$ | Enough to reconstruct the entire observation block $X_A$ |
| $Y_{\supseteq A}$ | $B$ containing $A$ | The bundle available in common across $A$ under perfect condensation |
| $Y_{\supsetneq B}$ | Strict supersets of $B$ | What more widely available slots have already explained |

The model must reconstruct $X_i$ from the slots containing $i$, almost surely. The simple score charges the sum of the entropies of all contributing slots. The conditioned score charges only the information left after accounting for larger contribution sets. Proposition 5.2 gives

$$
\sum_{B\cap A\ne\varnothing} H(Y_B)
\;\ge\; \chi_Y(A)
= \sum_{B\cap A\ne\varnothing} H(Y_B\mid Y_{\supsetneq B})
\;\ge\; H(Y_{\cap A}) \;\ge\; H(X_A).
$$

Putting the entire observation tuple in one global slot achieves equality for $A=I$. For a single sensor it may charge the cost of explaining every other sensor. **Perfect condensation requires equality of the conditioned score with $H(X_A)$ for every block.** The choice of which sensors count as separate is doing mathematical work.

Theorem 5.10 identifies two requirements. Each contributing slot must be recoverable from each observation it serves. Incomparable slots must be conditionally independent given the appropriate larger slots, in the precise ordered Markov sense of Definition 5.8. Proposition 5.9 expresses this globally. Two upward-closed families of slots must be independent given their intersection.

Theorem 5.15 and Corollary 5.16 then identify the information in corresponding bundles up to mutual recoverability. A private slot can be recoded using a shared slot already available to its reader. We have no reason to expect the private coordinates alone to coincide. Section 6 replaces exact recovery by a directional entropy bound. Reversing its direction requires checking the other model's error terms.

### Repairs required for a faithful formalization

* **Lemma 5.5, page 20.** Take independent fair bits $U,V$, observations $U,V$, and the only nonconstant slot $Y_{\{1,2\}}=(U,V)$. Equality of the joint entropies for the full block does not give recovery from either singleton. In the reverse direction, take constant observations, a constant shared slot and an unused random private bit. The shared slot is recoverable but joint equality fails. Quantify the equality over all blocks on one side and recoverability over all incidences on the other. In the forward proof, singleton equalities suffice. In the reverse proof, choose a contributing observation separately for each slot meeting the block.
* **Definitions 5.11–5.12, pages 25–26.** Require the two maps to the original space to agree almost surely after pullback, $\pi_1\rho_1=\pi_2\rho_2$. The list in 5.12 omits this condition. Two independent copies of the same perfectly represented fair bit have the right marginals but cannot decode each other. Lemma 5.13 constructs the intended commuting coupling. In finite code, sample the base world once and draw from the two conditional fibres. Zero-mass fibres need no choices on the support.
* **Bookkeeping.** Process strict supersets first in the chain rule, including in the reverse implication on page 24. Use finite, nonempty binary trees in §6. Keep repeated occurrences when charging costs. For Corollary 6.10 start with $1\le k\le |A|$. The finite project deliberately leaves countably infinite supports and finite-entropy convergence arguments for later.

## 2. A canonical construction from the observation table

**Checked.** Work on the set $E$ of possible contexts. For a discrete probability law take the positive-mass support. Write $f\preceq g$ when $g(x)=g(y)$ implies $f(x)=f(y)$. This is Lean's `Function.FactorsThrough f g`. No arbitrary values on unreachable codes enter this test.

Join two contexts when **some** selected reader sees the same observation in both. Follow paths, allowing a different reader at each step. Let $K_A(x)$ be the resulting component of $x$. The theorem `universal` states

$$
f\preceq K_A \quad\Longleftrightarrow\quad
\forall i\in A,\ f\preceq X_i.
$$

A common function is constant along each edge, hence along paths. Conversely each individual view determines the component. This construction works even if the observations are dependent or no perfect condensation exists. With no readers the condition is vacuous, so $K_\varnothing$ distinguishes all contexts. We use nonempty sets for latent correspondence.

For the opening example, holding the left mask fixed and then the right mask fixed connects any two worlds of the same parity in at most two steps. No edge changes parity. This proof identifies the entire shared partition, beyond finding a useful feature.

This is the deterministic common part familiar from Gács–Körner common information. The [ILIAD notes, §4.2.3](https://iliad-intensive.org/downloads/condensation/condensation-nosol.pdf) discuss the distinction between a recoverable common part and a variable that screens off dependence. In [Rati's common knowledge development](../Rati/LogicalInduction/EpistemicAgreement.lean), accessibility under either observer followed by reachability gives the same graph for two observation partitions. Events that are unions of components are exactly the events whose truth is constant through all such paths. [`Knowledge.knowledge_iff`](../Rati/Condensation/CommonKnowledge.lean) checks the equivalence directly against Rati's fixed-point definition of common knowledge. The same file shows that a statistic is readable from both observations exactly when its realized value is common knowledge at every world. For a finite positive common prior, `posterior_part` proves that if every reader can recover a particular reader's posterior, it equals the posterior given the component. This applies to any number of selected readers.

### What must a conditioning variable reveal?

[Lemma 5.14](https://www.sameisenstat.net/doc/condensation.pdf#page=27) is checked on finite positive supports as [`Law.Independent.common`](../Rati/Condensation/Independence.lean). Suppose $Y_1$ and $Y_2$ are conditionally independent given $C$. If each of $(C,Y_1)$ and $(C,Y_2)$ determines $S$, then $C$ alone determines $S$. Use those pairs as the two views in `Law.Independent`, since the raw observations need not reveal $C$. For any two worlds with the same $C$, `Independent.splice` supplies a world with the first world's left view and the second world's right view. Reading $S$ in that world forces the two answers to agree.

In the [example](../examples/Condensation.lean), `parity_of_independent` shows that $C$ must reveal parity even if it uses extra randomness. This rules out conditioning on the left mask alone for every positive weighting of the eight worlds. The implication goes one way. Knowing parity need not remove dependence between the masks, as the `coupledMasks` table illustrates. The paper's countably infinite case remains outside this proof.

### When does a proposed bundle have to equal the common part?

**Checked.** In [Support](../Rati/Condensation/Support.lean), `Shared` takes a candidate $C_A$, readable from every view in $A$, with each singleton sufficient to reconstruct its own observation. It asks for a particular recombination property. For nonempty $A$, if two contexts agree on $C_{A\cup\{i\}}$, there must be a possible context combining the first one's $X_i$ and the second one's $C_A$.

By induction, every common function factors through $C_A$. Consequently $C_A$ and $K_A$ have identical cells. Two such systems necessarily translate into one another. This proof uses only the possibility of a splice. Conditional independence would also constrain its probability.

The stronger payoff is `exists_shared_iff`. Test splicing directly on the graph components. If it fails, **no choice of latent alphabets** can satisfy these support requirements. If it succeeds, the components themselves supply a system. For a finite table one can group equal readings, union the contexts within each group, and check for missing combinations in each overlap cell. This is a support test. The probability test below also checks the weights.

Three possible reports $00,01,11$ show the obstruction. The worlds $11$ and $00$ are connected through $01$, but splicing the first coordinate of $11$ with the second of $00$ requires $10$. The example proves `missing_corner`. Adding that corner repairs the support. Assigning unequal probabilities to the four corners can still violate independence.

### Canonical existence for perfect condensation

**Checked.** [Canonical](../Rati/Condensation/Canonical.lean) proves `canonical_iff`. In this section all probability spaces are finite and presented on their positive support. The quantifier in `HasPerfect` permits arbitrarily many copies of a base world with arbitrary positive real weights pushing forward to its original weight. Each slot can have its own label type. Only finitely many values are realized.

For each nonempty $B$, put the canonical component $K_B$ itself in slot $B$. This deliberately repeats information. Strict-superset conditioning removes the repetition.

1. Singleton components recover the observations, so this is an admissible model on the original support.
2. In any perfect model the ordered Markov condition permits the support splices above. In a positive conditional fibre, a left reading and a right reading of positive conditional probability have a jointly possible realization. Apply this to the singleton cone and the cone above $A$. Thus $Y_{\supseteq B}$ and $K_B$ are equivalent on the extended support. Pulling back along a surjection of supports preserves the base components, since each observation path lifts and duplicates of a world are linked for nonempty $B$.
3. The joint tuple of $K_D$ for $D\supsetneq B$ therefore carries exactly $Y_{\supsetneq B}$. Each strict superset occurs in its own cone and all members of those cones are strict supersets. By the chain rule, $H(K_B\mid K_{\supsetneq B})=H(Y_B\mid Y_{\supsetneq B})$.
4. The canonical model consequently matches every conditioned score of any perfect model. **A perfect model exists iff the canonical model is perfect.** The reverse implication supplies its own witness.

There are three ways to use the result.

* **For a proposed model**, check that the incident slots decode their observation. Then `Decodes.perfect_iff_checks` reduces perfection to equality at every singleton and at the full set. The singleton tests force readability. The full test forces the ordered Markov condition.
* **For existence**, `exists_iff_score` requires just $\chi_K(I)=H(X_I)$. The canonical slots already pass the readability and decoding requirements. This simplification would be false for an arbitrary candidate. For instance, one slot containing all observations can pass the full test while failing a singleton test.
* **For exact computation**, `exists_iff_local` replaces the logarithms with one family of conditional independence tests for each nonempty $B$. One need never enumerate candidate latent models or all pairs of upward-closed families.

The reduction is specific to the conditioned score. Duplicating information into smaller slots can change the simple score.

**Which features of the table matter?** [Coupling](../Rati/Condensation/Coupling.lean) proves two invariance results.

* `Law.Push.hasPerfect_iff` allows each row to be split into copies whose masses sum to the old mass. The readers can also change alphabets, provided that two new rows have the same reading exactly when their original rows did.
* `Law.hasPerfect_iff_of_joint` shows that two tables with the same joint observation law give the same answer. The proof projects both tables onto their common set of realized observation tuples. No map between their hidden worlds is needed.

This gives a safe preprocessing step. Group rows with identical full reports and add their weights. Preserving only the separate reader marginals would be insufficient, as the doubled-diagonal example below shows.

### Why one global equality works

[Entropy](../Rati/Condensation/Entropy.lean) defines entropy by averaging the negative log of the mass of each realized label. This lets us use dependent tuples without enumerating their ambient alphabets. `Law.entropy_map` identifies it with the existing Rati entropy of the pushforward when the alphabet is finite. On a positive support, forgetting information preserves entropy exactly when the retained record can recover what was forgotten.

[Independence](../Rati/Condensation/Independence.lean) proves submodularity with its equality case. Given two views that determine a common label, compare their joint law to independent resampling in each fibre of the label. The Gibbs inequality is summed over the **product** of the realized alphabets. Summing only over observed pairs would miss absent corners with positive resampling probability. [Profile](../Rati/Condensation/Profile.lean) packages the result as a Shannon `Rank`.

For an upward-closed family, subtract the joint entropy from its conditioned cost. [Families](../Rati/Condensation/Families.lean) proves that adding a slot after its strict supersets increases this defect by exactly one conditional mutual information. Thus a zero total defect forces every such dependence gap to vanish. [Perfect](../Rati/Condensation/Perfect.lean) uses this argument for the score bounds, corrected Lemma 5.5, Theorem 5.10(B) and the support-splicing consequence. [Local](../Rati/Condensation/Local.lean) bounds the gap at any step by the gap obtained using every possible earlier slot. That maximal choice gives the smaller executable test.

### Running and interpreting the checker

For each nonempty $B$, let $U$ be the slots containing $B$, $V$ the slots that are **not subsets** of $B$, and $T=U\cap V$ the strict supersets of $B$. Use $U(x),V(x),T(x)$ for the corresponding tuples of component labels at row $x$. For every pair of rows $x,y$ with $T(x)=T(y)$ check

$$
m[U=U(x), V=V(y)]\,m[T=T(x)]
= m[U=U(x)]\,m[V=V(y)].
$$

Here $m$ sums the raw weights of matching rows. Normalization cancels. The slots incomparable with $B$ appear on the right-hand view together with the conditioning slots. Dependence within a fibre is precisely what can defeat perfection after every support test passes.

[Components](../Rati/Condensation/Components.lean) computes a component by expanding neighbours at most as many times as there are rows. `component_eq` verifies the resulting labels. [Check](../Rati/Condensation/Check.lean) takes a nonempty finite row type with decidable equality, decidable observation equality, and strictly positive rational weights. Omit zero-weight rows before computing components, since they could create spurious paths. Repeated observation tuples are allowed. With `open Rati.Condensation`, the following expressions use the definitions in the [example](../examples/Condensation.lean).

```lean
#eval diagonal.products coins {false} (false, false) (false, false)
#eval diagonal.failures coins
#check Weights.failures_empty_iff
```

The result `t.failures obs` lists all violating triples $(B,x,y)$. The theorem `Weights.failures_empty_iff` says the list is empty exactly when `HasPerfect obs t.law` holds. On success the component labels themselves supply the model. On failure, `t.products obs B x y` gives the two unequal rational numbers.

| Input to the example | Result | Explanation |
|---|---|---|
| All four bit pairs, equal weights | Pass | Independent private bits |
| Same pairs, diagonal weight 2 and off-diagonal weight 1 | Fail | For row $00$ and the first singleton, $2\cdot6\ne3\cdot3$ |
| Three pairs $00,01,11$ | Fail | `no_model` proves impossibility for every positive choice of the three masses |
| Eight parity rows, equal weights | Pass | Private masks are independent within each parity class |
| Same parity rows, doubled weight on equal masks | Fail | The common bit is unchanged, but private masks now carry residual dependence |

Run `lake env lean examples/Condensation.lean` after building the library. The reference checker prioritizes a transparent certificate. It examines up to $(2^{|I|}-1)|E|^2$ row-pair tests and recomputes components inside them. It is intended for small tables. Cached component IDs and grouped contingency counts would make a faster implementation.

## 3. A physical picture of shared information

Give each pair of confusable contexts a conductance $w_{xy}>0$ and other pairs zero conductance. Put a real voltage $f(x)$ on each context. Define the unnormalized energy

$$
\mathcal E(f)=\sum_{x,y}w_{xy}(f(x)-f(y))^2.
$$

**Checked.** [Energy](../Rati/Condensation/Energy.lean) proves $\mathcal E(f)=0$ exactly when $f$ factors through $K_A$. With symmetric conductances the sum counts each undirected edge twice. Think of each component as a conductor at a single potential. The space of zero-energy signals remembers precisely what all readers can distinguish. The theorem also bounds each edge's squared disagreement by $\mathcal E(f)/w_{xy}$ when its weight is positive.

**Checked for resampling.** Give the worlds a law $\mu$ of full support and sample a reader $i$ with positive weights $\alpha_i$ summing to one. Keep its reading fixed and resample a context from the corresponding conditional law. [Resampling](../Rati/Condensation/Resampling.lean) proves symmetry, the row sums $\mu(x)$ and the exact support of the stationary flow

$$
w_{xy}=\sum_{i:X_i(x)=X_i(y)}
\alpha_i\frac{\mu(x)\mu(y)}{\Pr[X_i=X_i(x)]}.
$$

Write $m_i(a)=\mathbb E[f\mid X_i=a]$. For any tables $g_i$ predicting a scalar world value, `least_squares` gives the following decomposition after averaging over the readers.

$$
\sum_i\alpha_i\mathbb E[(f-g_i(X_i))^2]
=\frac12\mathcal E(f)+\sum_i\alpha_i\mathbb E[(m_i(X_i)-g_i(X_i))^2].
$$

Thus half the energy is **exactly the best average squared translation error**. The functions $m_i$ attain it. The Lean statements `conductance_energy` and `conductance_lower` give the two directions. `conductance_zero` recovers the exact theory. Energy depends on the reader weights and the experiment, so a small average can hide a badly served reader.

### Noisy parity with the masks intact

**Checked.** Go back to the two instruments in the opening table. Draw a fair parity $B$, flip it independently with probability $0<p<1/2$ to get $C$, and mask each with a fresh independent fair bit. The reports are $(U,U\oplus B)$ and $(V,V\oplus C)$. [NoisyParity](../Rati/Condensation/NoisyParity.lean) specifies the equivalent law directly on pairs of two-bit reports. Each of the eight agreeing pairs has mass $(1-p)/8$. Each of the eight disagreeing pairs has mass $p/8$.

Every pair of worlds is now joined through the world with the first one's left report and the second one's right report. Only constants are readable by both. `no_perfect` proves that the ordered Markov test at the two all-zero reports alone would require $(1-p)/8=(1/4)^2$. The noiseless eight-world example is a separate positive support. Substituting zero in a graph that retains the eight impossible rows would give the wrong common part.

### A discontinuity in the canonical construction

Let $h(p)=-(1-p)\log(1-p)-p\log p$ in nats. Put $B$ in the shared slot and keep each full report in its private slot. The observations can be reconstructed exactly. The left reader already knows $B$. For the right reader the additional information needed is precisely $h(p)$. The shared slot is charged only once in the full score.

[ParityModel](../Rati/Condensation/ParityModel.lean) computes the following excesses $\Delta(A)=\chi(A)-H(X_A)$.

| Model on the perturbed table | Left | Right | Both |
|---|---:|---:|---:|
| Keep the original shared parity | $0$ | $h(p)$ | $0$ |
| Use the canonical components | $0$ | $0$ | $\log 2-h(p)$ |

The second row pays the mutual information between the two reports, because its shared slot has collapsed. `vanishing_noise` proves that along **every** family of positive flip rates approaching zero, the first model's only excess tends to zero and the canonical total excess tends to one bit. The canonical theorem solves exact existence. Its witness can be a poor choice for approximate condensation.

This also exposes a choice of objective. With $p=0.01$ the two nonzero entries are about $0.0560$ and $0.6371$ nats. For a larger flip rate with $h(p)>\log(2)/2$, the ranking reverses under maximum block excess. Both candidates can lose.

The [minimax analysis](NOISY_PARITY.md) gives the best worst-block excess $\min\{h(p)/2,\log 2-h(p)\}$. [`Noise.minimum`](../Rati/Condensation/ParityConverse.lean) proves it over every finite probability-preserving extension with exact decoding. Up to renaming, the only optimal shared records are AND or OR below the crossover, a constant above it, and all three at equality. The [crossover](../Rati/Condensation/ParityEstimates.lean) lies strictly between $0.17395$ and $0.17396$. At $p=0.046$ a fair random tie beats both earlier constructions and still loses to AND and OR, as checked in the [examples](../examples/Condensation.lean).

**Changing the private masks can lower the optimum.** A [strict improvement](PARITY_THRESHOLD.md) is possible exactly when $p>p_\star$, where $p_\star\approx 0.158956$. At $p=0.16$, let one mask mark a value out of eight and the other one out of seven. Announce the first reader whose parity is one and whose mask is marked, or announce neither. Lean proves that this beats the fair binary minimum. At and below $p_\star$ every pair of finite independent masks has minimum $h(p)/2$. [The Lean proof](PARITY_SOLUTION.md) includes arbitrary finite extensions and every decodable set of private and shared records. [Independent private masks](PARITY_MASKS.md) gives simpler one-bit examples and general bounds.

**Optimizing both marks.** Give the two singleton blocks the same budget. Make each mark as likely as that budget permits, starting with the first reader. When the resulting message shares as much information with each report as the reports share with each other, all three costs agree. At $p=0.16$ the score is $0.217820093$ nats. The [pinning formula](PARITY_PINNING.md) gives the unrestricted minimum for all $0<p<1/2$. The [equality cases](PARITY_EQUALITY.md) are the two-label agreement gate below the crossing, ordered flags with exactly three labels above it, and both at the crossing. A [single trial pair](PARITY_PINNING.md#two-bounds-from-one-trial) gives both bounds without first finding the threshold. Allowing [arbitrary Boolean tests of each local report](PARITY_PINNING.md#which-bit-should-the-readers-flag) leaves the best priority value unchanged at and above the crossing.

**Sending the two messages separately.** Require the shared partition to retain one message from each local report. The same information root now competes with disclosing a whole bit. [The converse and equality cases](PARITY_PARALLEL.md) apply to all finite message alphabets. Uniform masks of size nine can help where ten cannot. The [entire region](PARITY_PARALLEL.md#minimum-randomness-for-a-whole-budget-region) for 255 uniform outcomes can be reproduced with eight weighted outcomes per sender.

**Reading only the shared record.** At the crossing [two exact optima on one source](../Rati/Condensation/ParityRiskSolution.lean) predict either parity very differently. A gate has error $p_\star/2$, below 8%. Even the best prediction from the ordered flags has error above 39.1%. The [decision formulas](CONDENSATION_FRONTIERS.md#an-operational-separation) apply to all optimizers.

**One pair versus many.** [The many-pair theorem](CONDENSATION_BLOCKS.md) proves that optimal private masks and large block lengths play different roles. For a finite pair, the limiting excess vanishes exactly when the one-pair model can be perfect. Otherwise it is positive, every finite length costs strictly more per pair, and [long enough unmasked words](../Rati/Condensation/BlockGap.lean) beat every independent private mask choice at any fixed length. Every auxiliary minimizing the limiting cost shares the same mutual information with each report as the reports share with each other. For noisy parity this gives a [binary formula](CONDENSATION_BLOCKS.md#the-binary-formula) with a [unique peak](CONDENSATION_BLOCKS.md#the-maximum-moves) near $0.138461$. At asymptotically optimal cost, one hidden fair flip per word can [erase individual bit predictions](CONDENSATION_BLOCKS.md#what-can-be-predicted-from-the-message-alone).

**Computing the minimum.** Return the joint cost after filling both singleton budgets and cap it at the old minimum. The unique fixed point gives the answer. The [interval update](PARITY_BUDGET.md) gains at least three bits per midpoint query, and every upper endpoint is an attainable cost. At 20 percent noise the [rounded eight-decimal marks](PARITY_BUDGET.md#example-at-20-percent-noise) capture at least 99.9999% of the possible saving.

**Finite private randomness.** At a supplied rational noise and mask size $N$, [two signs per round](PARITY_SEARCH.md) suffice to compute integer cutoffs and enclose both the achieved cost and the unrestricted optimum within $1/N$ nats. [One common law](PARITY_SEARCH.md#choose-one-mask-before-learning-the-noise) with entropy below 0.897126 bits per reader suffices for all noises at that resolution. The [sharp common budget](PARITY_COMMON_MASK.md) follows from an approximate converse uniform over both alphabet sizes. Even with two different laws, pointwise price convergence at the rational noises above the transition forces uniform convergence everywhere.

**The peak and the inverse problem.** The [hardest noise](PARITY_PEAK.md) is $p_\star$, with a worst excess of $0.218967049483$ nats. Lean proves the maximum and strict inequality everywhere else. For a trial noise and two mark probabilities up to $1/2$, the [four-cost formula](PARITY_PEAK.md#four-costs-pin-down-the-peak) encloses the peak and bounds the error in the noise itself. On the priority branch both optimal mark probabilities decrease continuously to zero. Once one mask law is fixed, only finitely many noise levels above the crossing admit an optimal partner. For a uniform eight-point law there are exactly two, one for each position in the priority order.

**Near independence.** Write $I=\log 2-h(p)$ and $L=\log(1/I)$. As $p\to1/2$, the best masks save $2I^2/(L+\log L+1+o(1))$ over the constant cost $I$. [The high-noise proof](PARITY_HIGH_NOISE.md) gives the same expansion for an explicit pair of identical binary masks. At $p=0.49$ they already capture more than $99.89\%$ of the best possible saving. Exact optimality with identical laws [requires three atoms](PARITY_EXACT_FLAGS.md#which-mask-laws-can-attain-the-minimum) for every $p>p_\star$. The estimates near independence use no numerical search.

**Fixed laws.** Every fixed pair of finite mask laws eventually stops helping. With uniform masks of common size $N$, the [least size permitting any saving](PARITY_SIZE.md) is $(L+\log L+1+o(1))/(2I)$. The product of that size and the largest saving over all laws is asymptotic to $I$. For $p\ge31/64$ Lean narrows the answer to two consecutive integers and proves that every larger size helps. At $p=0.499$ the minimum is exactly $4{,}238{,}195$, one value below the least one-sided size. A veto on collisions achieves it.

### The slowest mode and the original concept

For the equal mixture of the two reader walks, put $L=(-1)^B$, $R=(-1)^C$ and $P$ equal to the one-step conditional averaging operator. [ParitySpectrum](../Rati/Condensation/ParitySpectrum.lean) proves

$$
\mathcal E(L)=4p(1-p),\qquad
P(L+R)=(1-p)(L+R),\qquad
\inf_{\mathbb E f=0,\ \mathbb E[f^2]>0}
\frac{\mathcal E(f)}{2\mathbb E[f^2]}=p.
$$

`gap_lower` proves the inequality for **every** centered function on the sixteen worlds. `centered` and `gap_attained` provide the nonzero equality case. The proof uses the uniform product component of mass $2p$ in the joint law. For two centered report functions $l,r$ it gives $\mathbb E[(l-r)^2]\ge 2p\,\mathbb E[l^2+r^2]$. Take the predictors of $f$ from the two reports and complete the square using $(2(1-p)f-l-r)^2$. This rules out improvements from complicated functions of the private masks.

The minimizing signal $L+R$ is zero on every disagreement. It cannot distinguish the two possible original parities there. A controller rewarded for restoring $B$ still needs to decide which instrument to trust. The [value calculation](#approximate-transport-and-exploitation-of-rare-errors) gives a striking coincidence for this experiment. The optimal probability of a restoration mistake using the right report equals the spectral gap. The two results have separate proofs. No general equality of these quantities is assumed.

**Longer range.** On a spatial circuit, compare a walk that resamples all unseen bits with a walk built from physically local changes. Disconnected regions can reflect a conservation law, a restriction on interventions or an impoverished move set. Measure the change in components and relaxation times when a wire is cut or a probe becomes available. The resampling walk above describes uncertainty. It acquires a dynamical interpretation only after proving that the proposed moves model the hardware.

## 4. Approximation and a route from scores to correspondence

### The minimum error exists

For a fixed finite law, failure of the canonical test gives a positive lower bound on the worst additive score excess, uniform over all finite extensions and decodable records. With $m$ positive worlds and $n\ge1$ readers, a minimum exists on at most $m+2^n-2$ worlds. Alternatively the encoder may use an independent hidden seed with at most $2^n-1$ values. The minimum varies continuously with the joint report probabilities, including when a row vanishes.

The [finite minimum proof](CONDENSATION_MINIMUM.md) explains the two bounds. For example, at any fixed positive weights on $00,01,11$ the missing corner forces a positive minimum and five worlds suffice. The [mask application](PARITY_ONSET.md) uses compactness to distinguish immediate improvement from exact optimality.

### Comparing models with a witness tree

Let $S$ be a target, such as $Y_{\supseteq A}$. For a collection $F$ of names of variables in a second model, write $h(F)=H(Z_F)$, extending the name set to include the target. Define

$$
r(F)=h(F\cup \{S\})-h(F),\qquad
g(F,G)=h(F)+h(G)-h(F\cup G)-h(F\cap G).
$$

For Shannon entropy these are the remaining uncertainty in $S$ and the dependence between the two collections given their overlap. An overlap here is a literal intersection of sets of variable names. Two different names may carry identical information.

**Checked abstractly.** The key step in [Approximate](../Rati/Condensation/Approximate.lean) is

$$
r(F\cap G)\le r(F)+r(G)+g(F,G).
$$

`Rank.merge` uses only monotonicity and submodularity on a lattice. On a distributive lattice, `Rank.slack` identifies the slack as $r(F\cup G)+g(F\cup\{S\},G\cup\{S\})$. These two nonnegative terms tell us where the estimate can be loose.

For every witness block $B$, label a leaf by the slots touching $B$. Intersect at each fork. `Tree.polar` shows the survivors are exactly those slots meeting every witness block. `Tree.bound` charges a reconstruction error at every leaf and a dependence gap at every fork.

**Checked for finite Shannon entropy.** In [Correspondence](../Rati/Condensation/Correspondence.lean), `Decodes.tree_bound` and `Tree.root_touch` give the finite form of (6.14) for any target $S$ on the same support and any nonempty binary witness tree. Reconstruction and `Law.given_le` give the leaf bound $H(S\mid Z_{\cap B})\le H(S\mid X_B)$. The proof counts each occurrence of a repeated leaf.

For models on different extensions, [Coupling](../Rati/Condensation/Coupling.lean) proves that a common support always exists. Given extensions with laws $\nu,\rho$ projecting to $\mu$, `Law.couple` assigns mass $\nu(x)\rho(y)/\mu(e)$ to each pair projecting to the same $e$. Summing over either fibre gives the required marginal. For **any** coupling respecting the projections, `Law.Coupling.same_cells` proves Corollary 5.16 for perfect models. The corresponding bundles induce the same partition even when their label types differ.

For $A=\{1,2,3\}$, the three singleton witnesses leave only slots covering all three indices. The three pair witnesses leave slots covering at least two. A pair may measure $S$ much more reliably. Its conclusion permits a larger set of explanatory slots. Compare both the surviving slots and whether the bound beats $H(S)$. With sparse models, several different witness menus can leave the same nonconstant slots. Searching for the cheapest one is a finite optimization problem.

### Can the scores themselves certify approximate agreement?

**Checked algebra.** On upward-closed collections $F$ of $Z$ slots let

$$
q(F)=\sum_{B\in F}H(Z_B\mid Z_{\supsetneq B}),\qquad d(F)=q(F)-H(Z_F).
$$

The score $q$ is modular because it adds fixed weights. Hence

$$
g(F,G)=d(F\cup G)+d(F\cap G)-d(F)-d(G).
$$

Subtract $d$ from the residual at each node. When we add the inequalities across the tree, each internal correction cancels. If $D$ bounds the defect of every union encountered at a fork, `Tree.adjusted` gives, for $m$ leaves with labels $F_j$ and error bounds $e_j$,

$$
r(F_{\rm root})\le
\sum_{j=1}^m e_j+(m-1)D+d(F_{\rm root})-\sum_{j=1}^m d(F_j).
$$

The Lean statement assumes modularity on the whole lattice. For Shannon entropy extend the sum of weights to arbitrary name sets, giving the target name weight zero. Only the labels and unions in the actual tree need the probabilistic defect bound.

**Checked score bound.** Write $\Delta_Y(B)=\chi_Y(B)-H(X_B)$, and similarly for $Z$. Suppose both models reconstruct the observations. They need not be perfect or satisfy the ordered Markov condition. For every nonempty $A$, `score_correspondence` on a shared space and `Law.Coupling.compare` on any commuting coupling give

$$
\boxed{
H(Y_{\supseteq A}\mid Z_{\supseteq A})
\le \sum_{i\in A}\Delta_Y(\{i\})+(|A|-1)\Delta_Z(I).
}
$$

* Use one leaf per $i\in A$. The leaf error is at most $H(Y_{\ni i}\mid X_i)=H(Y_{\ni i})-H(X_i)\le\Delta_Y(\{i\})$, since $X_i$ is recoverable from its incident slots.
* The defect is nonnegative and monotone **on upward-closed collections**. Start with the smaller family and add the remaining slots in strict-superset-first order. The score increment conditions on the strict supersets. The joint entropy increment conditions on every earlier slot, so cannot be larger.
* Since $d(F\cap G)\le d(F)$ and $d(G)\ge 0$, the gap identity gives $g(F,G)\le d(F\cup G)\le d(\text{all slots})\le\Delta_Z(I)$. This is the direct argument in `Rank.gap_le_global` and `Decodes.gap_le`. The proof of `Decodes.collect` uses it once per merge, $|A|-1$ times. It does not require the finer corrections in `Tree.adjusted`.

Only the left side depends on how the two models are coupled. The scores on the right are computed separately in their original spaces. Exchanging the models gives the reverse bound. If the right side vanishes, `Law.given_zero_iff` turns zero residual uncertainty into exact recovery on the support.

This estimate has a practical virtue. It asks each model for a short list of scores and pays no dependence on the number of possible slots in the displayed error factor. The scores themselves may still be expensive to compute. Compare it with the original tree estimate on sparse examples. The latter can be much tighter when a global defect comes from unrelated slots. A useful first stress test is to inject redundant information into a disconnected group of sensors.

## 5. Concepts, interventions and values

[Pattern physics](PATTERN_PHYSICS.md) treats a context as something held fixed across alternative interventions. Take $X_i(e)=\mathrm{run}(i,e)$ in [Experiment](../Rati/Physics/Experiment.lean). This puts two distinct constructions on the same table.

| Record | When do two contexts agree? | What does the record allow? |
|---|---|---|
| Full response | Every allowed intervention gives the same result in the two contexts | Predict any of the responses |
| Common part | A chain joins the contexts, each step preserving some response | Recover the same fact from whichever one of the views is available |
| Decision memory | The chosen encoding puts them in the same cell | One acceptable action throughout each cell after the later query and observation |

Adding interventions makes full response more informative. Requiring one record to be readable under every intervention can make the common part less informative. A reset operation with constant output collapses that common part immediately. The reset may be highly relevant to control. Choose the interventions available for prediction and the views required to share a concept separately.

**Checked invariance test.** `preserves_iff` says that all old common functions survive a new menu exactly when every new edge stays inside an old component. Test both directions for equivalence. Invertible recodings and duplicate readers preserve the partition. Refining each reading preserves old distinctions, and can reveal more. Splitting a two-bit reading into independently required one-bit readers can destroy parity even though pooling the pieces would recover it. These statements concern the common part. Adding a duplicate can change a score, a noise model or the cost of observation.

### Does translation preserve the goal?

**Checked.** `translate_iff` gives an exact test for a world score $u$. It has a decoder at every selected interface iff $u$ is constant on every component. `transport` takes a decoder on one representation and a proof of recoverability from another, and constructs the transported score on the other representation. Only realized codes constrain the extension. Use a vector $u(e)=(u_a(e))_a$ to transport action values together.

For the parity table, a reward for matching the parity translates. A reward for recovering the left mask fails. In [relative calibration](RELATIVE_CALIBRATION.md), two label conventions can give identical predictions for every sensor experiment and opposite restoration requirements. A correct dictionary of observable concepts still needs a grounding assumption to identify the physical goal.

[Decision memory](DECISION_MEMORY.md) goes one step further. `common_record` says that the component record works for a task precisely when **one and the same** working record can be recovered separately from all selected views. Different readers could instead find different acceptable actions. Ties make that weaker possibility important. And a common action may exist even if no exact utility table translates. A canonical maximal shared record need not be the smallest useful memory.

### Approximate transport and exploitation of rare errors

**Checked in nats.** For a concept $S$ and a receiving record $Z$, keep $Z$ fixed and redraw the world. Let $D$ be the probability that the two worlds disagree on $S$. [Translation](../Rati/Condensation/Translation.lean) and [Transfer](../Rati/Condensation/Transfer.lean) prove the following chain, where $e_*$ is the smallest decoding error.

$$
\frac{D}{2}\le e_*\le D=
1-\mathbb E[\Pr(S=S(x)\mid Z=Z(x))]
\le 1-e^{-H(S\mid Z)}.
$$

For the first inequality, two draws with different labels cannot both agree with the same deterministic decoder. For the second, choose a most probable label in each fibre. This succeeds at least as often as drawing a label from the posterior. The final step uses the tangent inequality for the exponential at the mean log posterior. Only realized labels need enumeration.

There is also an energy test. Write $\mathcal E_Z$ for the ordered-pair energy from resampling with $Z$ fixed. If distinct labels have squared separation at least $m>0$ under an encoding $v$ and the whole range has width at most $W$, then

$$
mD\le\mathcal E_Z(v\circ S)\le W^2D.
$$

The two inequalities can be used separately. A nearly constant rescaling would trivially have low energy. The separation assumption stops that from being evidence for accurate label recovery. `transfer_of_energy` yields a decoder with error at most $\mathcal E_Z/m$.

**From model scores to decisions.** Use the bound $\varepsilon$ from [§4](#can-the-scores-themselves-certify-approximate-agreement) with $S=Y_{\supseteq A}$ and $Z=Z_{\supseteq A}$. `Law.Coupling.transfer` simultaneously bounds $\mathcal E_Z(v\circ S)$ by $W^2(1-e^{-\varepsilon})$ and supplies a single decoder with the following guarantee. For any action values $u(S,a)$ whose spread across actions at a fixed label is at most $R$, optimize at the decoded label. The expected regret against the policy optimizing at the true label is at most

$$
R(1-e^{-\varepsilon}).
$$

The decoder is chosen before the action set or payoff table. On a correct decode both policies select the same action. On a mistake the regret is at most $R$. The lemma works for any fixed policy, so an optimizing policy must be supplied for the oracle interpretation. It assumes the target grounds the relevant payoffs. Recovering a label cannot by itself establish that assumption.

**The one-percent test.** [ParityValue](../Rati/Condensation/ParityValue.lean) proves that decoding by XOR of the right report has error exactly $p$, optimal among all decoders of the two raw bits. Its regret is at most $Rp$. Unit reward for restoring the original parity attains this bound. The right-reader resampling disagreement is $2p(1-p)$ and the conditional entropy is $h(p)$. At $p=0.01$ the optimal error is $1\%$, the disagreement bound is $1.98\%$ and the entropy bound is about $5.45\%$. The [example](../examples/Condensation.lean) checks the exact rational predictions and applies the score guarantee.

**Distribution shift.** If the deployment law on the same support has pointwise mass at most $c$ times the reference mass, `regret_le` multiplies the reference error guarantee by $cR$. The trivial upper bound is $R$. Without coverage an optimizer could concentrate on precisely the rare disagreement worlds. `flipped_failure` proves the usual parity decoder loses the full unit on each such world. Compare [ontology mismatch](../Rati/Irrationality/OntologyAndDrift.lean), [world utility](WORLD_UTILITY.md) and [value extension](VALUE_EXTENSION.md).

For [bargaining](BARGAINING_PHILOSOPHY.md), ask whether utilities, feasible alternatives and credible deviations all translate. Two models could agree on the outcome of a proposed deal yet disagree on its stability because only one represents a deviation. For delegation, price the communication needed to resolve each remaining disagreement.

## 6. What would it mean to learn a mathematical concept?

**Working hypothesis.** A useful mathematical concept is a representation that amortizes inference across a family of problems. The strongest evidence for learning it is transfer to new questions before their individual proofs arrive. Agreement on prices is an observable consequence of some kinds of transfer. Identifying the algorithm that produced the prices needs additional evidence.

The configuration space matters. In one fully specified standard model, every closed arithmetic claim already has a fixed truth value. Taking entropy under a point mass would erase the phenomenon of learning. Three experiments use different sources of variation.

| Ensemble | What varies | Candidate concept |
|---|---|---|
| Plausible valuations on day $n$ | Truth assignments still consistent with the deductions supplied to the trader | A common consequence of several blocks of claims |
| A distribution of fresh instances | Graphs, permutations, expressions, programs or proof obligations | A reusable invariant or rule that predicts several queries |
| Repeated training histories | Presentation order, budgets, available lemmas and random seeds | A representation stable across learners and useful on held-out tasks |

A market's vector of current prices need not give a coherent joint distribution on assignments. Even perfectly coherent one-claim marginals generally leave the coupling undetermined. For an entropy experiment supply a world law, elicit joint claims, or report a range over compatible laws. The graph construction needs only possible worlds.

### A changing graph as deductions arrive

Initially allow all sixteen pairs of two-bit reports. Each left report coexists with each right report, and the common part is constant. A proof that the two parities agree leaves exactly the eight contexts in the opening table. The component partition splits, revealing a common bit even while neither particular parity value is settled. A later proof that the parity is even leaves one component again.

In [Market](../Rati/Condensation/Market.lean), `persists` proves that with fixed views, every earlier shared fact is still readable on the smaller support. Deleting worlds can split cells or erase them. It cannot join surviving worlds from different cells. Entropy need not be monotone. A shrinking support can first reveal a useful distinction and later settle it.

### Higher structure lives in transformations too

Consider a permutation presented by a list of transpositions to one reader and by its disjoint cycles to another. One reader can evaluate sign from the parity of the length of the list. The other can use $(-1)^{n-\#\text{cycles}}$, counting fixed points. Both full descriptions also identify the permutation. The maximal common part is therefore too fine to single out sign.

Change the task. Request the effect on orientation of arbitrary future compositions. The equivalence

$$
\sigma\sim\tau \quad\Longleftrightarrow\quad
\forall \rho,\ \operatorname{sgn}(\rho\sigma)=\operatorname{sgn}(\rho\tau)
$$

has exactly the two sign classes for $n\ge2$. Use the identity continuation for necessity and multiplicativity for sufficiency. One bit also updates under composition. The combination rule lets a reasoner predict arbitrarily many composite queries without learning an independent answer for each product.

This is the higher structure I would look for in a logical inductor. A static bit is useful. A law for transforming that bit across substitution, composition or a change of presentation is what makes it reusable. Compare [streaming memory](STREAM_MEMORY.md) for the difference between a sufficient record and a record that can be updated. Generalize the sign experiment to congruences of expression trees under allowed contexts, then ask which such congruences can be computed within the trader's budget.

**Checked miniature.** In the [example](../examples/Condensation.lean), a word records successive flips of orientation. A device stores a state after the prefix. Later it must predict the final orientation after any *nonempty* continuation, with no other access to the prefix. `compose` proves that parity updates by XOR. `continuations` identifies precisely the two equivalence classes, and `state_encodes_parity` shows that **every** correct device admits a parity decoder on its reachable states. Asking about the one-step continuation that flips the result suffices to extract it. A one-bit implementation attains the bound. A longer transcript also satisfies it, so the result forces a recoverable distinction without dictating a particular memory layout.

### Which records can price every future composition?

[Logical learning](LOGICAL_LEARNING.md) gives two checked answers. In the binary model, comparisons determine a span of transformations. A single label trains the starting bit, giving the exact minimax error on unseen vectors. More generally, for finitely many hypotheses, a record supports a market safe against all traders under every shrinking hypothesis stream exactly when it preserves every continuation's payoff vector. A finite probe table learns the minimal record under an explicit coverage assumption. [The experiment](../examples/context_learning.py) uses short counterexamples to discover missing distinctions and tests the resulting table on all 8,192 words of length 13.

### A checked market prediction

Suppose a trader supplies a finite portfolio $p_n$ for the query on day $n$. Its payoff in every currently plausible world is within $\delta_n$ of zero. For example, buy one parity claim and sell a different claim that expresses the same invariant. The two claims can change each day.

**Checked.** `learns_relation` assumes a surviving world, Rati's non-exploitation criterion and admission of the specific trader for a positive tolerance $\varepsilon$. Eventually

$$
|\langle p_n,P_n\rangle|<\delta_n+\varepsilon.
$$

The trader takes the profitable side whenever the discrepancy reaches the threshold. It never loses in currently plausible worlds, and each trade earns at least $\varepsilon$ in a surviving world. `causal` checks that it uses no future prices. `learns_from_cells` shows that if the residual payoff is readable in each view, checking a representative per component suffices to certify its bound. The theorem requires uniform validity at trade time. It does not convert a small expected entropy error into a safe trade.

For parity, include a claim for XOR in each language, or supply an appropriate basis of joint events. A linear portfolio of the raw bit claims and cash alone cannot express XOR on all four inputs. Likewise, to price a product of signs one generally needs joint claims. Multiplying marginal prices would silently assume independence.

The strategy uses a threshold, and the theorem explicitly assumes admission. Causality alone supplies neither an efficient implementation nor membership in the continuous strategy classes in [Complete](../Rati/LogicalInduction/Complete.lean). The result places a constraint on behavior. A price process can be generated by a reusable rule or by an enormous lookup table with identical outputs.

### A falsifiable learning experiment

1. Generate fresh permutations at increasing sizes. Present the two encodings with fresh symbol names. Hold out entire sizes and compositions. Choose a proof schedule that reveals the relation between encodings before settling each instance.
2. Compare a memorizer, a trader that computes signs from scratch, and a trader that stores and composes signs. Charge the cost of finding the rule, parsing the encodings, updating the record and submitting the trade. Fix the same deadline for all three.
3. Record price discrepancies between equivalent claims, errors on new products, trading profit, memory states and work before the individual proofs arrive. Use [timely learning](../Rati/LogicalInduction/Timely.lean) when a relation becomes provable only after trade time.
4. Relabel the syntax, delay the composition lemma, and replace the sign table by a random balanced predicate with the same one-instance frequencies. If the advantage survives destruction of the composition law, it may come from leakage or a different shortcut. If it survives renaming and disappears on the random control, look for a costed proof of the separation.

For the market experiment, a stronger conclusion would quantify over implementations. Fix a memory and time budget, then prove that every successful transducer has a state from which the invariant can be decoded on reachable histories. This would turn a claim about behavior into a representation theorem under explicit resource assumptions. The orientation proof gives a template once the permitted queries and access to history are explicit. Approximate prediction, stochastic memory and changing proof budgets are separate questions.

## 7. Which concepts are good for which agents?

Separate the existence question from selection among approximations. For two views with full Cartesian support the common part is constant. Perfect condensation in this case is equivalent to independence. Independence imposes vanishing two-by-two minors on the joint probability table, so with at least two values per view a generic small perturbation of the weights breaks perfection while leaving the support graph unchanged. Conversely, generating a shared code and independent private readings that preserve the code produces a whole family of perfect examples. Any frequency claim needs an ensemble.

A first survey should vary the following knobs independently.

| Change | Hold fixed | Measure |
|---|---|---|
| Add rare off-diagonal reports | Sensor alphabets and common source | Component mergers, energy, posterior error |
| Change weights on a fixed support | All possible reports | Ordered Markov defects and score gaps |
| Split, duplicate or group sensors | Pooled observation information | Common part, useful witness menus, cost of inspecting a block |
| Vary the cost of a wrong action | Joint law and available memories | Which approximation minimizes regret |
| Move the decoder or shorten its deadline | Truth table | Which shared records can physically arrive in time |

For small rational laws, enumerate support patterns, compute canonical cells, test splices and conditional independence, then compare score bounds with actual decoding losses. Report failures as minimal tables. A support test alone cannot tell us how often the probabilities work.

For an embedded agent, separately price building a dictionary, carrying its state, maintaining it when conventions drift, and evaluating it under the actual workload. A concept that saves a thousand future proofs may justify a high discovery cost. An equally predictive concept requiring distant signals may miss every decision. Reuse [investment](INVESTMENT.md), [deadlines](DEADLINE.md), [physical traces](PHYSICAL_TRACES.md) and [convention drift](CONVENTION_DRIFT.md). Keep the law, task, access rules and budget explicit before aggregating any costs. Otherwise a claim about a good representation can silently become a claim about the researcher's choice of weights.

## 8. From finite events to LocaleLean

The finite construction has an event-level description. The events readable from a view are unions of its fibres. An event belongs to every selected view's event algebra exactly when its indicator is constant along every edge. Therefore

$$
\sigma(K_A)=\bigcap_{i\in A}\sigma(X_i)
$$

with all subsets of the observation alphabets measurable. [`events_part`](../Rati/Condensation/CommonEvents.lean) proves this equality of Lean `MeasurableSpace` objects for a finite menu of observations. The set of worlds can be infinite.

**Restrict before intersecting.** For a finite probability space take the inclusion $e$ of the positive support. [`supported_events`](../Rati/Condensation/CommonEvents.lean) computes the intersection of the individually restricted event algebras. `restrict_intersection_iff` shows that pulling back the intersection instead works exactly when any two retained worlds connected in the full graph are still connected using retained worlds alone.

The [example](../examples/Condensation.lean) has three possible pairs of reports, $(0,0),(0,1),(1,1)$. The middle pair connects the other two. Remove it and both readers can now distinguish the endpoints. If the middle pair has zero mass, taking the common part on all three worlds before dropping null distinctions loses this event. On a general probability space the remaining problem is to compare the images **in the same quotient modulo null events**.

A second step would represent each finite observation by a clopen partition of a common σ-frame. Identify its events via inverse image. Intersect the images of these maps in the ambient frame, and test whether the resulting substructure has the desired universal property. This approach starts with observable distinctions and their valuation, leaving any underlying points optional.

Three tests for the sibling LocaleLean project would be useful.

1. Reproduce the parity example using clopen cylinders of the fair-coin Cantor valuation. Compare the probabilities of the even and odd events before and after passage to the random quotient.
2. Transport a rational payoff constant on common cells via the existing simple integral pullback and random quotient theorems in `LocaleLean/Integration/Pullback.lean` and `RandomQuotient.lean`. Check the fittedness, finiteness and measure-preservation hypotheses at each use.
3. Give two observation maps that differ only on a null distinction. Determine precisely which quotient construction restores equality. Then ask which intersections commute with transport.

General common subalgebras may lack a convenient generating random variable. Opens need not have complements. Conditional independence, disintegration and entropy beyond finite partitions require additional development. Keep the two repositories independent while proving the common finite statement. There is no need for a Lean toolchain migration to explore this.

## 9. Formalization order and source policy

[Noisy parity](NOISY_PARITY.md) separates the exact and approximate optimization problems. Its optimum depends on the symmetry one asks the concept to preserve. The low-noise optimizers treat readers symmetrically but favor one parity on disagreement. [Symmetry and bundles](PARITY_SYMMETRY.md) computes the price of imposing both symmetries on a bit. The [four-bit phase diagram](PARITY_PHASE.md) shows how the best grouping changes when a downstream decision can tolerate one mistake.

| Status | Deliverable | Acceptance test |
|---|---|---|
| Checked | Shared events and common knowledge | [Event algebras](../Rati/Condensation/CommonEvents.lean) commute with restriction exactly under the path condition. [Common knowledge and posterior agreement](../Rati/Condensation/CommonKnowledge.lean) use the same components |
| Checked | Components and finite probability | Compute the common part, derive the Shannon inequalities and characterize equality |
| Checked | Literal zero and limiting price on rational input tables | [Decide free orders](../Rati/Condensation/CheckFree.lean), [classify the price](../Rati/Condensation/CheckPrice.lean) and [bound it uniformly over private masks](../Rati/Condensation/PriceBounds.lean) |
| Checked | Perfect models and canonical existence | Prove the reduction for finite extensions and give exact failure witnesses for rational tables |
| Checked | [Minimum error over all finite models](CONDENSATION_MINIMUM.md) | Bound the support and independent seed, attain the minimum and prove continuity through changes of support |
| Checked | Couplings and approximate correspondence | Prove the general tree estimate and the directional bound from singleton and total scores |
| Checked | Perturbations and value transport | Compute the sharp gap, score excesses and optimal restoration error on noisy parity |
| Checked | Optimization with fair binary masks | [ParityConverse](../Rati/Condensation/ParityConverse.lean) proves the minimum and all equality cases with arbitrary shared and private labels |
| Checked | Effect of independent private masks | [ParityLowNoise](../Rati/Condensation/ParityLowNoise.lean) proves the low-noise minimum. [ParityImprovement](../Rati/Condensation/ParityImprovement.lean) gives strict improvements above the threshold. [ParitySolution](../Rati/Condensation/ParitySolution.lean) proves that two biased bits always suffice for the optimum |
| Checked | [Sharp threshold for unrestricted masks](PARITY_THRESHOLD.md) | [ParitySolution](../Rati/Condensation/ParitySolution.lean) proves `helps_iff`. [ParityCrossingLaw](../Rati/Condensation/ParityCrossingLaw.lean) tests the two strict regimes by comparing three costs with the gate |
| Checked | [Fixed masks at the crossing](PARITY_ONSET.md) | [ParityOnset](../Rati/Condensation/ParityOnset.lean) gives the exact event test for immediate saving. [ParityPlateau](../Rati/Condensation/ParityPlateau.lean) excludes all common binary biases on one interval |
| Checked | [Fixed masks and later decisions](PARITY_SIGNALS.md) | [ParityParallelSpectrum](../Rati/Condensation/ParityParallelSpectrum.lean) reduces all budgets to four event probabilities. [ParityParallelSimulate](../Rati/Condensation/ParityParallelSimulate.lean) gives simultaneous replacement, [ParityParallelUniversal](../Rati/Condensation/ParityParallelUniversal.lean) the sharp test and [ParityParallelErasureExample](../Rati/Condensation/ParityParallelErasureExample.lean) strict loss with binary messages |
| Checked | [Public conversations](PARITY_DIALOGUE.md) | [Price at every depth](../Rati/Condensation/ParityInteractivePrices.lean), [single-message records](../Rati/Condensation/ParityInteractiveOneRecords.lean), [all optimal transcripts with a reply](../Rati/Condensation/ParityInteractiveRecords.lean), [prescribed-law exception](../Rati/Condensation/ParityInteractiveThirdMinimum.lean) and [comparison with other models](../Rati/Condensation/ParityModels.lean) |
| Checked | [Which answer to give](PARITY_REPLIES.md) | [Optimal records](../Rati/Condensation/ParityInteractiveCopiesRecords.lean), [counts](../Rati/Condensation/ParityInteractiveCopiesCount.lean), [prediction](../Rati/Condensation/ParityInteractiveCopiesPrediction.lean), [simulation order](../Rati/Condensation/ParityInteractiveCopiesBlackwell.lean), [unknown](../Rati/Condensation/ParityInteractiveCopiesMinimax.lean) and [specified](../Rati/Condensation/ParityInteractiveCopiesPriorMinimax.lean) prior regret. |
| Checked | [Separate messages](PARITY_PARALLEL.md) | [ParityParallelEnvelope](../Rati/Condensation/ParityParallelEnvelope.lean) gives the region, [ParityParallelRecords](../Rati/Condensation/ParityParallelRecords.lean) the optimal records and [ParityParallelRange](../Rati/Condensation/ParityParallelRange.lean) the fixed-law interval. [ParityParallelReproduce](../Rati/Condensation/ParityParallelReproduce.lean) minimizes support and mask entropy for uniform grids |
| Checked | [Common binary masks](PARITY_BINARY.md) | [ParityBinarySolution](../Rati/Condensation/ParityBinarySolution.lean) identifies the onset for all shared records. [ParitySymmetric](../Rati/Condensation/ParitySymmetric.lean) gives the value from a single symmetric information equation. [ParityBinaryTies](../Rati/Condensation/ParityBinaryTies.lean) and [ParityBinaryRisk](../Rati/Condensation/ParityBinaryRisk.lean) classify all records and individual forecasts on arbitrary finite extensions |
| Checked | [Arbitrary private refinements](CONDENSATION_PRIVATE.md) | [Independent simulation](../Rati/Condensation/PrivateMasks.lean) and [cost bound](../Rati/Condensation/PrivateRecords.lean) for finite families. [Nine-world minimum](../Rati/Condensation/ParityTernaryMinimum.lean), [uniqueness](../Rati/Condensation/ParityTernaryRigid.lean) and [prediction separation](../Rati/Condensation/ParityRefinedSplit.lean) for the bit pair |
| Checked | Prediction from the shared label | [ParityRiskSolution](../Rati/Condensation/ParityRiskSolution.lean) classifies all Bayes errors. [ParityRiskBudget](../Rati/Condensation/ParityRiskBudget.lean) bounds the price of keeping the gate and fixes both encoders across a whole interval |
| Checked | [Private cost and test region](CONDENSATION_FORECASTS.md) | [Coarsest forecasts](../Rati/Condensation/PredictiveReports.lean), [two-sided bounds](../Rati/Condensation/PrivateBounds.lean), [finite support](../Rati/Condensation/MaskFrontier.lean), [uniform stability](../Rati/Condensation/MaskUniform.lean) and [mask streams](../Rati/Condensation/MaskCoins.lean) |
| Checked | [Finite mask search](PARITY_SEARCH.md) | [Real residual test](../Rati/Condensation/ParitySearchResidual.lean), [price and record guarantee](../Rati/Condensation/ParitySearch.lean), [six fair bits](../Rati/Condensation/ParitySearchExample.lean), [reusable laws](../Rati/Condensation/ParitySearchWindow.lean) |
| Checked | [Reusable masks](PARITY_COMMON_MASK.md) | [Approximate converse](../Rati/Condensation/ParityEventStability.lean), [finite tests](../Rati/Condensation/ParityFiniteTests.lean), [optimal weights](../Rati/Condensation/ParityWindowOptimal.lean), [least common budget](../Rati/Condensation/ParityCommonBudget.lean) |
| Checked | [Rational noise and masks](PARITY_RATIONAL.md) | [Prime exponent obstruction](../Rati/Condensation/ParityIrrational.lean), [exact rational-table criterion](../Rati/Condensation/ParityRational.lean) and [unattained infimum](../Rati/Condensation/ParityCoins.lean) |
| Checked | [Learning the two bits](PARITY_RECOVERY.md) | [Recognition](../Rati/Condensation/ParityCheck.lean), [rank-one covariance](../Rati/Condensation/ParityCovariance.lean), [robust recovery](../Rati/Condensation/ParityEstimator.lean) and [rational row scan](../Rati/Condensation/ParityScan.lean) |
| Checked | [Uniform and pointwise classification](LEARNING_CLASSIFICATION.md) | [Closure criterion](../Rati/Learning/UniformClassification.lean), [countable closed lists](../Rati/Learning/PointwiseClassification.lean), [local rates](../Rati/Learning/LocalAccuracy.lean), [report-only decision](../Rati/Condensation/ParityLearnability.lean) and [promised orders](../Rati/Condensation/MenuBoundary.lean) |
| Checked | [Learning and stopping on one stream](LEARNING_STOPPING.md) | [Eventual list recovery](../Rati/Learning/StreamRecovery.lean), [safe stopping](../Rati/Learning/SafeStopping.lean), [zero error](../Rati/Learning/ZeroErrorStopping.lean), [parity crossing](../Rati/Condensation/ParityStopping.lean) and [dense menus](../Rati/Condensation/MenuStopping.lean) |
| Checked | [Sampling and the mask transition](PARITY_SAMPLING.md) | [Executable test](../Rati/Condensation/ParitySampling.lean), [abstention](../Rati/Condensation/ParityAbstention.lean), [recovery rates](../Rati/Condensation/ParityFast.lean) and [matching orders](LEARNING_COORDINATES.md) |
| Checked | Many independent pairs | [Block limit](../Rati/Condensation/BlockLimit.lean), [pinning](../Rati/Condensation/BlockPinning.lean), [strict finite gap](../Rati/Condensation/StrictBlock.lean) and [uniform mask bound](../Rati/Condensation/BlockGap.lean) |
| Checked | [When silence ends](CONDENSATION_SILENCE.md) | [Finite criterion](../Rati/Condensation/SilenceCriterion.lean), [uniform threshold](../Rati/Condensation/ParityWordRare.lean) and [exact examples](../Rati/Condensation/ParityWordExample.lean) |
| Checked | [Two pairs](CONDENSATION_TWO.md) | [Explicit improvements at every noise](../Rati/Condensation/ParityDoubleSolution.lean) |
| Checked | [Prediction cost](CONDENSATION_PREDICTION.md) | [Exact curve](../Rati/Condensation/ParityDistortion.lean), [finite converse](../Rati/Condensation/ParityDistortionWords.lean), [mask transfer and entropy](../Rati/Condensation/ParityDistortionRefinement.lean), [price rule](../Rati/Condensation/ParityDistortionRule.lean) |
| Checked | [Decision and storage minimax](CONDENSATION_MINIMAX.md) | [A separating task](../Rati/Condensation/DecisionSaddle.lean) and [one price for all lengths](../Rati/Condensation/CoalitionWords.lean) |
| Checked | [One archive for an unknown law and an actual observation](CONDENSATION_DESIGN.md) | [A common simulator across laws](../Rati/Condensation/UniversalExperiment.lean) and [a uniform fitting bound](../Rati/Condensation/EmpiricalDesign.lean) |
| Checked | [Removing a finite decision constraint](CONDENSATION_DISCLOSURE.md) | [An exact translation of all three budgets](../Rati/Condensation/Disclosure.lean) and [a test for whether a richer forecast helps](../Rati/Condensation/DisclosureDirect.lean) |
| Checked | [When fitting the optimum costs square-root order](CONDENSATION_CRITERION.md) | [A criterion on every support](../Rati/Condensation/DesignCriterion.lean) and [a family with zero storage penalty](../Rati/Condensation/FittingSeparation.lean) |
| Checked | [Choosing the weights after storage](CONDENSATION_REGRET.md) | [Sharp regret at exact simulation](../Rati/Condensation/RegretArchive.lean) and [when one file serves every weighting](../Rati/Condensation/AllWeights.lean) |
| Checked | [The cost of agreeing on the weights](CONDENSATION_WEIGHTS.md) | [A uniform logarithmic allowance](../Rati/Condensation/WeightedArchive.lean) and [an exact key cost](../Rati/Condensation/HistogramMixture.lean) |
| Checked | [Can the source force a square-root penalty?](CONDENSATION_UNIFORM.md) | [Uniform little-o overhead](../Rati/Condensation/UniformArchive.lean) and [the first-order score of the optimum](../Rati/Condensation/RateScore.lean) |
| Checked | [Universal archives](CONDENSATION_UNIVERSAL.md) | [A quadratic estimate](../Rati/Condensation/RateTangent.lean) and [logarithmic overhead at every fixed law](../Rati/Condensation/LogarithmicArchive.lean) |
| Checked | [Additive decisions](CONDENSATION_DECISIONS.md) | [Finite decision region](../Rati/Condensation/BlockDecision.lean), [uniform bounds](../Rati/Condensation/DecisionStability.lean), [universal parity code](../Rati/Condensation/ParityUniversal.lean) and [joint error classification](../Rati/Condensation/ParityDecisionSignals.lean) |
| Checked | Long noisy parity words | [Rate and all optimal auxiliaries](../Rati/Condensation/ParityBlockRate.lean), [peak](../Rati/Condensation/ParityBlockPeak.lean), [prediction bound](../Rati/Condensation/ParityDecoderBound.lean) and [attainable errors](../Rati/Condensation/ParityWordDecision.lean) |
| Checked | Priority optimum | [ParityPinning](../Rati/Condensation/ParityPinning.lean) proves the unique crossing, the score formula and the optimal biases |
| Checked | [Computing the optimum](PARITY_BUDGET.md) | [ParityReturnSearch](../Rati/Condensation/ParityReturnSearch.lean) proves the interval and saving bounds. [ParityReturnCertificate](../Rati/Condensation/ParityReturnCertificate.lean) checks the rounded binary laws |
| Checked | [Peak and inverse marks](PARITY_PEAK.md) | [ParityPeak](../Rati/Condensation/ParityPeak.lean) locates the unique peak of the formula. [ParityPinCurve](../Rati/Condensation/ParityPinCurve.lean) proves continuity and strict ordering of the two inverse rates |
| Checked | [Optimal partners for one fixed law](PARITY_PEAK.md#can-one-fixed-mask-ever-be-optimal) | [ParityPartner](../Rati/Condensation/ParityPartner.lean) gives the size-seven cutoff and both matches for a uniform eight-point law using `Masks.middleFlags` |
| Checked | [Local flags on arbitrary masks](PARITY_PINNING.md#which-bit-should-the-readers-flag) | [ParityLocalRule](../Rati/Condensation/ParityLocalRule.lean) proves the minimum at every noise level with the parity-only option and classifies optimal flag rates at a pin |
| Checked | [Unrestricted value for all $0<p<1/2$](PARITY_PINNING.md) | [ParitySolution](../Rati/Condensation/ParitySolution.lean) verifies the [full converse](PARITY_SOLUTION.md). [ParityEnvelope](../Rati/Condensation/ParityEnvelope.lean) gives exact max-min and min-max formulas |
| Checked | [Low-noise equality](PARITY_EQUALITY.md#why-the-gate-is-forced) | [ParityAllTies](../Rati/Condensation/ParityAllTies.lean) proves that only agreement gates attain the minimum when $h(p)\le(\log 2)/2$ |
| Checked | [Every optimizer, including ties at the crossing](PARITY_EQUALITY.md) | [ParityEquality](../Rati/Condensation/ParityEquality.lean) reduces the claim to `MiddleFlags`. [ParitySolution](../Rati/Condensation/ParitySolution.lean) proves the label condition and `Masks.fullSolution` |
| Checked | [Unrestricted value for $3/10\le p<1/2$](PARITY_EXACT_FLAGS.md) | [ParityExactFlags](../Rati/Condensation/ParityExactFlags.lean) proves the lower bound for arbitrary masks, extensions and slots, with a strict penalty for errors in the flags |
| Checked | [All high-noise ties](PARITY_EXACT_FLAGS.md#all-ties) | [ParityFlagSlots](../Rati/Condensation/ParityFlagSlots.lean) classifies every contributing slot. [ParityFlagMasks](../Rati/Condensation/ParityFlagMasks.lean) gives the event test and [ParityCommonMask](../Rati/Condensation/ParityCommonMask.lean) proves the minimum common alphabet size |
| Checked | [High-noise savings and stability](PARITY_HIGH_NOISE.md) | [ParityHighNoise](../Rati/Condensation/ParityHighNoise.lean) bounds the full optimum and the error of a union of two flags. [ParitySavingsLimit](../Rati/Condensation/ParitySavingsLimit.lean) proves the logarithmic expansion |
| Checked | [Fixed masks and the least useful uniform size](PARITY_SIZE.md) | [ParityFixedMasks](../Rati/Condensation/ParityFixedMasks.lean) proves a two-sided atom test. [ParityUniformCut](../Rati/Condensation/ParityUniformCut.lean) proves the two-integer window. [ParityUniformExamples](../Rati/Condensation/ParityUniformExamples.lean) verifies seven exact minima |
| Checked | Symmetric binary kernels | [ParityPrice](../Rati/Condensation/ParityPrice.lean) proves the optima with and without mask priority |
| Partial Lean proof | Shared errors and value constraints | [Bundle](../Rati/Condensation/Bundle.lean) bounds joint costs. The [four-bit certificate](PARITY_PHASE.md) and two-bit optimizer remain outside Lean |
| Partial Lean proof | Coarse graining | [Scale](../Rati/Condensation/Scale.lean) checks the information bound and state update. [Overlap](../Rati/Condensation/Overlap.lean) checks the graph inequality. Formalize the independent marks and large-word argument |
| Partial Lean proof | Critical prices | [Critical](../Rati/Condensation/Critical.lean) checks transform fixed points, the sparse entropy bound and the first-hit inequality. The stability and optimal selection arguments remain on paper |
| Partial Lean proof | Continuum phases | [Continuum](../Rati/Condensation/Continuum.lean) checks the parity recurrence, block statistics and scalar phase bounds. The Poisson reductions and the existence argument for limiting tables remain on paper |
| Partial Lean proof | Dense phase | [Dense](../Rati/Condensation/Dense.lean) checks the marked triangle inequality and scalar information bounds. The Poisson estimates and application to re-entry remain on paper |
| Partial Lean proof | Candidate coverage | [Coverage](../Rati/Condensation/Coverage.lean) proves the scalar list bounds and weighted clique recursion. The Poisson reduction remains on paper |
| Partial Lean proof | Six-way reuse | [Reuse](../Rati/Condensation/Reuse.lean) checks the finite rank bounds and scalar estimates. The graph limit and arbitrary ranking argument remain on paper |
| Partial Lean proof | Inverse coverage | [Inverse](../Rati/Condensation/Inverse.lean) checks finite response bounds and Gaussian pooling. The continuum reduction and overlap limit remain on paper |
| Partial Lean proof | Recursive coverage | [Recursion](../Rati/Condensation/Recursion.lean) proves the core, decoder and contraction lemmas. The concentration and entropy arguments remain on paper |
| Partial Lean proof | Latent cuts | [Point separation](../Rati/Condensation/PointSeparation.lean) formalizes the measurable section argument and [Latent](../Rati/Condensation/Latent.lean) checks the triangle, rank and information estimates. The continuum application remains on paper |
| Partial Lean proof | Local reconstruction | [Reconstruction](../Rati/Condensation/Reconstruction.lean) checks the parity reduction, kernel test, monotone coupling and scalar bounds. The Fourier and continuum arguments remain on paper |
| Partial Lean proof | Competing decompositions | [Multiplicity](../Rati/Condensation/Multiplicity.lean) proves finite kernel, four-cycle and rank inequalities. The Poisson lift, coupling and limiting example remain on paper |
| Open | Sharper and faster tests | Specialize the corrected estimate in `Tree.adjusted` to Shannon entropy and verify a grouped implementation of the rational test |
| Open | Concept reuse and measurable quotients | Test held-out compositions and extend the support argument to clopens and general random quotients |

**Current dependencies.** The new files use Rati and its existing mathlib pin only. [Rati's channel development](../Rati/Learning/Information.lean) already contains entropy in nats, KL divergence, conditional entropy and data processing. The pinned mathlib supplies tools including [negative $x\log x$](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/SpecialFunctions/Log/NegMulLog.lean), independence and measure theory. Check those APIs first.

A particularly relevant upstream candidate is [Tau Ceti's LabelEntropy at the inspected revision](https://github.com/TauCetiProject/TauCeti/blob/b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70/TauCeti/InformationTheory/LabelEntropy.lean). Compare `labelEntropy_restrict_mono` and `labelEntropy_restrict_union_add_inter_le` with `Rank`. [ShannonEntropyContinuity](https://github.com/TauCetiProject/TauCeti/blob/b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70/TauCeti/InformationTheory/ShannonEntropyContinuity.lean) is relevant to perturbing finite laws. These are source leads. Compatibility with the Rati pin and with its `ProbDist` representation remains untested.

For other projects, inspect a pinned source snapshot as text. Select only the needed declarations, trace imports and transitive dependencies, preserve authorship and license notices, and record the repository, commit, file and adaptations. Review elaborators, tactics, macros, build hooks, external calls and executable commands before any compilation. Prefer a small local proof over importing a project for one lemma. Check the resulting declarations with `#print axioms` as well as the normal build. An axiom audit addresses proof assumptions. It cannot establish that code executed during elaboration was safe.

## What would change our minds?

If the canonical test rejects almost every realistic configuration, use it as a diagnostic and put more weight on approximation. If the best entropy bounds stay above the target entropy, vary the witness blocks and measure the gaps before adding stronger assumptions. If low-energy modes improve agreement but fail under the interventions that matter, change the experiment used to generate the graph. If an apparent mathematical concept gives no advantage on held-out compositions after charging for its discovery, we have found a description of the answers and still need an account of learning.

The central experiment is to follow one distinction through the whole process. Can several observers recover it, can a physical device maintain it, can a trader exploit its consequences on fresh questions, and does transporting it preserve the decisions we care about?
