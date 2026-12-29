# Can a learner choose a safe market?

Return to the [research tree](LOGICAL_INDUCTION_TREE.md) · [Finite witnesses](LOGICAL_COMPACTNESS.md) · [Trader classes](LOGICAL_TRADER_CLASSES.md)

Suppose an input describes the critics of a learner. Every input admits some answer. Can we at least ask the learner for the first price, letting an oracle choose the rest?

**Even this can fail.** The same continuous trading programs have both of the following properties.

* With prices restricted to 0 and 1, every input has a safe market. No Borel rule can choose a price for claim 0 on date 0 that always extends to one.
* With every rational in the unit interval available, each day's **entire price vector** can be chosen from finitely many input bits. A single finite grid per cell suffices across all inputs once the family is known.

These statements hold for a countable family with a one-unit loss limit. They also hold for a single trader without that limit. The two examples have **identical safe binary markets**, path by path. See [`Language.first_quote`](../Rati/LogicalInduction/CompactExistenceContinuous.lean) together with [`Described.rational_path`](../Rati/LogicalInduction/CompactExistenceLanguage.lean).

## What is varying?

The stream is fixed throughout the classification. Claim $n$ is a bit. On date $n$ all earlier claims have settled true, and the current and future claims are open. A trader exploits a path when its cumulative profit over all live dates and worlds has a lower bound but no upper bound. A market is safe for a family when none of its members exploits it.

An input $u$ is an infinite bit sequence. A price path $P$ is a rational table indexed by date and claim. A menu $D$ gives an independent set of permitted prices at each cell. Assume it admits at least one path. The object of study is

$$
E_D(T)=\{u:\exists P\in D,\ \forall i,\ T_i(u)\text{ does not exploit }P\}.
$$

The [definitions](../Rati/LogicalInduction/CompactExistenceMarket.lean) separate three restrictions.

* **Locality** means that each order at each input is determined by finitely many input bits and exact rational prices. Where a trader looks can depend on the values it sees.
* **Causality** forbids reading a later price. All realizations in the classification satisfy it. The upper bounds even allow future reads.
* **Funding** in the constructions means a one-unit floor on every price path. The finite-family upper bound needs only some lower bound at each permitted input and path. It can depend on both.

The external bits describe a problem. They have no release calendar here. A finite-read selector may inspect different bits on different days. The statements do not give an online learner access to labels withheld by a separate forecasting protocol.

## A complete table for finite reads

Count the cells with at least two choices, $M$, and the cells with infinitely many choices, $W\subseteq M$. Count cells across the whole table. Even infinitely many free cells on the same date suffice.

| Permitted menus | One funded trader | One trader with unrestricted losses | Countably many funded traders |
| --- | --- | --- | --- |
| $M$ finite, $W$ empty | $F_\sigma$ | `Single` | $\Pi^0_3$ |
| $M$ finite, $W$ nonempty | $F_\sigma$ | $\Sigma^0_3$ | $\Sigma^0_4$ |
| $M$ infinite, $W$ finite | $F_\sigma$ | analytic | analytic |
| $W$ infinite | analytic | analytic | analytic |

Each entry is an equality of classes of possible **sets of inputs**. A nonempty finite team with a floor has the same upper and lower bounds as one funded trader. A countably infinite family without a floor has the same entries as the countable funded column.

* Closed means that failure has a finite prefix witness. $F_\sigma$ means a countable union of closed sets. `Single` means a union of an $F_\sigma$ set with the complement of another $F_\sigma$ set. See the [fixed-path derivation](LOGICAL_TRADER_CLASSES.md).
* $\Pi^0_3$ means a countable intersection of $F_\sigma$ sets. $\Sigma^0_3$ is its dual. $\Sigma^0_4$ means a countable union of $\Pi^0_3$ sets.
* Borel sets are generated from closed sets by complements and countable unions. An analytic set is a projection of a closed condition with a sequence of natural numbers as witness. Lean [defines these classes](../Rati/LogicalInduction/CompactExistence.lean), proves the [closure properties](../Rati/LogicalInduction/CompactExistenceBorel.lean) and [diagonalizes](../Rati/LogicalInduction/CompactExistenceDiagonal.lean) against an analytic description of the complement of the branch problem.

**Reading the first two rows.** If only finitely many cells have any choice, there are [at most countably many paths](../Rati/LogicalInduction/CompactExistencePaths.lean). Searching over a finite set keeps each of the [fixed-path classes](../Rati/LogicalInduction/CompactExistenceFixed.lean) unchanged. One infinite menu lets a trader wait until that cell is quoted, then [select a natural-number index](../Rati/LogicalInduction/CompactExistenceIndex.lean). Exactly one countable union is gained. The [separating examples](../Rati/LogicalInduction/CompactExistenceThreshold.lean) include a $\Sigma^0_3$ set outside $\Pi^0_3$ and a $\Sigma^0_4$ set outside $\Sigma^0_3$.

**Reading the first column.** On a finite grid, safety for finitely many traders with pathwise floors is equivalent to some common integer ceiling on all their profit marks. At each fixed ceiling the set of inputs admitting a witness is [closed](../Rati/LogicalInduction/CompactExistenceFinite.lean). Finitely many infinite menus can be [fixed first](../Rati/LogicalInduction/CompactExistenceCover.lean) in countably many ways. The remaining countable union stays $F_\sigma$.

**Reading the analytic entries.** For fixed prices the entire check is [Borel](../Rati/LogicalInduction/CompactExistenceUpper.lean), even for countably many traders. Coding all prices by one sequence of natural numbers gives the [analytic upper bound](../Rati/LogicalInduction/CompactExistenceMarket.lean). The next construction proves that the bound is sharp.

## How a quote carries a witness

For an arbitrary analytic set, [take a tree](../Rati/LogicalInduction/CompactExistenceTree.lean) whose test on a proposed node of length $m$ reads only the first $m$ parameter bits. The input belongs exactly when some sequence $a$ passes every prefix test. The market supplies $a$.

1. **Infinitely many infinite menus.** In the full rational unit interval, encode $a_j$ as $1/(a_j+1)$. A trader reads denominators and [tests each level repeatedly](../Rati/LogicalInduction/CompactExistenceRational.lean). A failed level activates the funded [pulse](../Rati/LogicalInduction/CompactPulse.lean) infinitely often. All tests passing leaves it idle.
2. **Infinitely many binary choices.** Store a natural number by the first mark in a row. A separate [watcher](../Rati/LogicalInduction/CompactExistenceBinary.lean) for each level stays active until the required marks have appeared and its test has passed. A missing mark is detectable only in the limit.
3. **One unrestricted trader.** [Advance a cursor](../Rati/LogicalInduction/CompactExistenceProgress.lean) whenever the current level passes. On every advance, force a [possible loss](../Rati/LogicalInduction/CompactExistenceRisk.lean) larger than the date. Infinitely many advances destroy the lower bound, so the trader cannot exploit. If the cursor stops, an ordinary pulse runs forever after a finite prefix and exploits. This use of the loss clause explains why the single-trader result changes when capital is bounded.

For scattered cells choose an [encoding per cell](../Rati/LogicalInduction/CompactExistenceChannel.lean). Delay simulated date $n$ to $n$ plus the latest date among the first $n$ required cells. This [clock](../Rati/LogicalInduction/CompactExistenceClock.lean) is strictly increasing. All tests use earlier quotes and the pulse places its order on the fresh claim of the actual day. See [`funded_wide`, `countable_many` and `risk_many`](../Rati/LogicalInduction/CompactExistenceMenus.lean).

A useful explicit input is a bit table assigning one answer to each finite list of naturals. The safe-market question becomes exactly whether some sequence has all its prefixes accepted. Every analytic set reduces to this one by a finite-read map. Its complement cannot itself be the existence problem of **any** countable local family on any fixed menu, by [`no_dual`](../Rati/LogicalInduction/CompactExistenceThreshold.lean).

## One quote can be impossible

A [solver](../Rati/LogicalInduction/CompactExistenceSolver.lean) is a total rule giving an entire path. It owes a safe answer on the solvable inputs only. A [quote rule](../Rati/LogicalInduction/CompactExistenceCell.lean) owes just one prescribed coordinate of **some** safe answer. The other coordinates may be completed by arbitrary choice. Observability requires each rational value to have a Borel preimage.

There are three equivalent thresholds within each column of the table.

| Guarantee for all families in the column | Exact condition |
| --- | --- |
| Every existence region is Borel | Stay out of the analytic rows of that column |
| Every family has a Borel solver | Same |
| Whenever all inputs are solvable, each fixed cell has an extendible Borel quote | Same |

The easy negative argument checks a solver's proposed path. [Borel pullback](../Rati/LogicalInduction/CompactExistenceObservable.lean) would make the existence region Borel. That argument says nothing on an everywhere-solvable problem.

**The sharper obstruction.** Compare two trees. In one direction the second tree has to answer every legal move of the first. A proposed relation between nodes works when it contains the roots and preserves this condition after each response. The union of working relations still works. If the roots are missing, the complement of the largest relation, read backwards, works in the other direction. Thus [some direction always works](../Rati/LogicalInduction/CompactExistenceComparison.lean). An infinite branch transfers in a working direction.

The [test of a proposed relation](../Rati/LogicalInduction/CompactExistenceSimulation.lean) is Borel, so the two sets of inputs where a direction works form an analytic cover. Suppose a Borel rule chooses a working direction. Encode that rule and its complement as the two trees and evaluate at their own joint code. Exactly one tree has a branch. The rule has just chosen to transfer that branch to the other tree. [This contradiction](../Rati/LogicalInduction/CompactExistenceChoice.lean) needs no ordinal ranks.

Put the choice of direction at the [first symbol of a single witness](../Rati/LogicalInduction/CompactExistenceTotal.lean). Zero means the first direction and a nonzero symbol means the other. The first mark in the binary encoding, or the first denominator in the rational encoding, reveals that distinction. Every input is solvable. No Borel rule can always choose even this symbol. [`funded_hard`, `risk_hard` and `countable_hard`](../Rati/LogicalInduction/CompactExistenceHard.lean) locate the same obstruction on arbitrary menus. A computable rule using finite oracle queries on each run would in particular be Borel.

**The positive proof.** With countably many possible paths, use [the first successful index](../Rati/LogicalInduction/CompactExistencePick.lean). For finite funded families, first select a ceiling and values of the finitely many exceptional cells. Then choose one quote at a time. A prefix is acceptable exactly when [the same ceiling is feasible with those cells fixed](../Rati/LogicalInduction/CompactExistenceCap.lean). The solution set under the ceiling is closed, so [the infinite path works](../Rati/LogicalInduction/CompactExistenceSelection.lean). Picking a different ceiling at every step would lose this argument. The [uniform theorems](../Rati/LogicalInduction/CompactExistenceUniform.lean) give the exact converses. These selections are mathematical existence proofs. A Borel test can require more than any finite computation.

## The same programs with more prices

Now restrict the syntax. Each day the input supplies a finite list of orders in the original [`ExprStrategy` language](../Rati/LogicalInduction/Features.lean). The list itself is determined by finite input observations. Price dependence is continuous. No uniform runtime bound or effective program generator is assumed.

The [rational construction](../Rati/LogicalInduction/CompactUniform.lean) goes further. With an arbitrary claim type, finite payoff projections and unit payoffs, a countable family of **adaptive** policies may inspect the whole strict past. At any fixed history, each daily expression list must be locally determined by the external input. Only finitely many dates and policy indices enter today's clearing check. Equal lists give the same set of passing vectors by [replay](../Rati/LogicalInduction/AdaptiveReplay.lean). Choose the same vector whenever that set is the same. Induction gives a finite input observation for each whole row. The construction uses classical choice.

[Graded selection](../Rati/LogicalInduction/CompactUniformGraded.lean) removes the finite projection assumption for this existence result. Unit-bounded rational payoffs suffice, and the permitted prices can be dense separately in each cell. The adaptive construction trades in tagged claims at a chosen precision, then decodes earlier rows at their original precisions. Compare [constraints on prices](LOGICAL_PRICE_MENUS.md), [linked rows](LOGICAL_TWO_SIDED.md) and [computable choice](LOGICAL_COMPUTABLE_SEARCH.md).

On a fixed binary menu, [interpolation](../Rati/LogicalInduction/CompactExistenceCompile.lean) and [the capital adjustment](../Rati/LogicalInduction/CompactProfileReserve.lean) preserve every order of the relevant traders. One can also compile on **any fixed finite menu per cell**, allowing arbitrarily fine grids with no common mesh.

* Compactness turns finite reads into a common finite set of cells at each date. Causality removes future cells. [Lagrange interpolation](../Rati/LogicalInduction/CompactInterpolation.lean) on their permitted values expresses the desired order on the fresh claim. The [formula itself](../Rati/LogicalInduction/CompactExistenceGrid.lean) has finite input dependence.
* The interpolation may take very large values elsewhere. Write $b$ for cumulative profit before the current fresh order, $x$ for the interpolated quantity and $p$ for its price. Multiply $x$ by
  $$
  \min\!\left(1,\frac{2(1+b)}{\max(1,2x(p-1),2xp)}\right).
  $$
  Both possible settlements leave wealth at least $-1$. The pulse always has $b\ge-1/2$ and both endpoints already meet the loss limit. Its multiplier is exactly one. Lean checks the [inequalities](../Rati/LogicalInduction/CompactExistenceCash.lean) and [the recursive expression for the adjusted balance](../Rati/LogicalInduction/CompactExistenceShield.lean).
* Thus [all safe grid paths are preserved](../Rati/LogicalInduction/CompactExistenceGridLift.lean), including all possible completions of any one quote. With infinitely many cells offering at least two choices, [the analytic search and hard choice results survive](../Rati/LogicalInduction/CompactExistenceGrids.lean) even in the continuous language. A single funded trader stays at $F_\sigma$.

## Who chooses precision first?

For every countable, locally described family of continuous programs, [`choose_grid`](../Rati/LogicalInduction/CompactExistenceRange.lean) supplies a **single** finite menu per cell that works for every input. Indeed, finite reading on a compact bit space gives only finitely many possible entire price vectors on each date.

Reverse the quantifiers. Fix countably many catalogued grids, allowing their sizes to grow arbitrarily fast. [One funded expression sequence](../Rati/LogicalInduction/CompactCatalogueBound.lean) exploits every market whose fresh diagonal eventually stays in any of them, regardless of all other quotes. Each [component](../Rati/LogicalInduction/CompactCatalogue.lean) starts on its own date. Pool them with weights $2^{-i-1}$. Only finitely many components have started on any date, so the [expression is finite](../Rati/LogicalInduction/CompactCataloguePool.lean) and [one winner suffices](../Rati/LogicalInduction/CompactCatalogueWins.lean). Repeating each grid with arbitrarily late starts covers any finite initial exceptions.

In particular, for any countable list of proposed bounds on rational price codes, the trader can force a safe market to exceed each bound infinitely often. That trader may encode the entire list as advice. This statement does not give a single computable trader defeating all computable markets in the continuous language. For a different result with **discontinuous** primitive recursive orders see [the diagonal detector](LOGICAL_TRADER_CLASSES.md#what-requires-computation).
