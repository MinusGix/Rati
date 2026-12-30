# Can different evidence laws share a reader?

A reader chooses what to ask about another market, then publishes prices using the answers so far. In the [reconstruction problem](LOGICAL_RECONSTRUCTION.md) we chose the reader knowing how the possible worlds would shrink. What if the reader has to work across many such laws?

**Every countable collection of individually decodable signed box streams admits one reader. No countable menu of readers covers all individually decodable streams.** The order of the choices matters. We can tailor a reader to any list of cases, but a preselected list of readers can miss even a constant evidence law with simple interval structure.

Throughout, claims are indexed by the natural numbers, prices lie in an Archimedean ordered field, and safety tests all trading schedules. A reader must work for every safe target and every compatible transcript on the actual law. It receives no name for that law.

## One partition for many laws

Suppose each law is static, with a nonempty family $S$ of allowed finite supports. A [common grouping](../Rati/LogicalInduction/UniversalGroupCoarsen.lean) is one partition into finite cells such that

$$\forall S\quad\exists K_S<\infty\quad\forall F\in S,\quad F\text{ meets at most }K_S\text{ cells}.$$

The cells must be the same across laws. The bound may depend on the law. [`shared_iff` and `advice_iff`](../Rati/LogicalInduction/UniversalGroupFamily.lean) make the following three conditions equivalent.

1. A common grouping exists.
2. One fixed scan with positive error tolerances and one causal decoder work on every law, including on moving targets.
3. For each law, someone who knows it can select a learner from a fixed nonempty countable menu before the target is chosen. The learner only has to succeed on constant targets and may read a finite prefix of the exact prices for each row.

The proof extracts a common partition from a learner's need to control revisions [across the laws it handles](../Rati/LogicalInduction/UniversalGroupAdvice.lean). To combine countably many partitions, extend the next interval past every cell of the first $k+1$ partitions that meets the current prefix. For partition $i$ the new overlap bound is at most $i+2K_S$. Apart from the initial exceptions, a cell can cross just one new boundary.

As a consequence [`misses_interval`](../Rati/LogicalInduction/UniversalGroupFamily.lean) gives a **single** partition into finite intervals defeating any proposed countable list of local learners. A world may activate only one interval. Each learner can fail on a different constant target in that law.

## If the grouping is being revealed

Consider labels $b(0),b(1),\ldots$. At time $i$ a world may activate a finite set of claims. Its active claims below $i$ must all have the same label. Its remaining claims are unrestricted.

* If the evidence ever freezes, the unseen tail admits every finite support. [No decoder works](../Rati/LogicalInduction/UniversalGroupRevealWorlds.lean).
* If labels keep arriving, a support is persistent exactly when all its members have the same label. A decoder exists exactly when every label occurs finitely often.
* Even with that promise, [no single local learner](../Rati/LogicalInduction/UniversalGroupReveal.lean) works for all labelings. This holds even if each day's output can depend on arbitrary finite prefixes of **both** the labels and an exact constant target, with lookahead far beyond the day.

For the last assertion assign a label to each coordinate using just its index and its price magnitude. For sufficiently small prices tending to zero the resulting classes are finite and the target is safe. Substituting the labels into a proposed learner would give a local learner on the unrestricted family of coded targets, contradicting the necessity of grouping.

For [countably many moving laws](../Rati/LogicalInduction/UniversalGroupWindows.lean) we can arrange to wait for the relevant finite evidence windows to settle. The wait need only suffice eventually on the actual law, since finitely many early errors are harmless here. No common bound on the settlement date of a fixed window is required.

## Two size thresholds

Write $f\le^*g$ for $f(n)\le g(n)$ at all sufficiently large $n$. The [cardinality theorems](../Rati/LogicalInduction/UniversalGroupCardinals.lean) compare arbitrary index sets $I$ to families of functions $\mathbb N\to\mathbb N$.

| Question | Exact condition | Threshold |
| --- | --- | --- |
| Does every $I$-indexed collection of individually decodable signed box streams admit a shared reader? | Every family $(f_i)_{i\in I}$ has a single eventual upper bound. | $|I|<\mathfrak b$, the bounding number |
| Can an $I$-indexed menu of readers cover every individually decodable signed box stream? | Some family $(g_i)_{i\in I}$ eventually dominates every function, with the index allowed to depend on the function. | $|I|\ge\mathfrak d$, the dominating number |

Here is what connects these familiar set-theoretic quantities to prices.

* [Upper bounds](../Rati/LogicalInduction/UniversalGroupRates.lean). Each decodable law has a function $f$ such that **every** $g\ge^*f$ yields a working reader by one fixed construction. Put $c_0=1$ and $c_{k+1}=c_k+1+\max_{j<c_k} g(j)$. Give claim $j$ release round $c_{k+1}$ for the first $k$ with $j<c_k$. Grouping the dates this way preserves overlap while allowing enough time for evidence to settle.
* [Lower bounds](../Rati/LogicalInduction/UniversalGroupSpan.lean). Encode a function $f$ by a partition into finite intervals so each span from $n$ through $\max(n,f(n))$ meets at most two intervals. Allow the subsets of a single interval. Every such law is individually decodable. A reader has a common grouping on all these laws that it handles. From $n$, go far enough to encounter more than $n$ cells of this grouping. Eventually $n$ exceeds twice the overlap bound for the law, so $f(n)$ must fall short of this endpoint. This gives one eventual upper bound for all the functions that reader handles.

The Lean results `shared_size_iff` and `menu_size_iff` use the quantifiers in the middle column directly. They need no assumption identifying either number with the continuum. The constructions may use noncomputable rates. [Computable publication](LOGICAL_EFFECTIVE.md) presents a different obstruction.

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Learning across histories](LOGICAL_BRANCHING.md) · [Cardinality and existence](LOGICAL_CARDINALITY.md)
