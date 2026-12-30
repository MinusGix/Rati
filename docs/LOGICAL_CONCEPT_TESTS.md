# Which concepts can a trader use?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Price access](LOGICAL_PRICE_ACCESS.md) · [Price game](LOGICAL_PRICE_GAME.md) · [Naming a claim](LOGICAL_NAMING.md) · [Portfolio dictionaries](LOGICAL_DICTIONARY.md)

Suppose a market must always quote a price different from the known payoff of ½. It can get as close as it likes. Consider two questions.

* Is the price strictly above ½?
* Is the price strictly below ½?

Either question alone can be answered safely. Use prices approaching ½ from the side where the answer is *no*. The same answer holds at the limit. Together the two questions detect every deviation. The trader can buy $1/(1/2-p)$ shares for $p\ne1/2$ and trade zero at equality, earning one unit at each permitted price with no downside. The [checked example](../examples/LogicalConcepts.lean) restricts even the permitted prices to the unit interval.

This argument needs a precise account of how answering a question changes the admissible trading rules. Otherwise a trader with arbitrary access to the price could already perform the equality test.

## The observation model

A [language of reports](../Rati/LogicalInduction/CompactGameReports.lean) is a family $R_i$ of questions about today's rational price row $p$. At each input, finitely many exact entries determine any one answer. The question set and the answer set can be uncountable. A yes or no test, an exact coordinate, and a finite record extracted from the row all qualify.

The ordinary numerical observations are always available. To specify a neighborhood of $p$,

1. choose finitely many reports and require the same answers as at $p$,
2. choose finitely many price coordinates and require each to be within a positive tolerance of its value at $p$.

The **completion** $\overline A^R$ of a menu $A$ consists of rational rows $p$ whose every such neighborhood meets $A$. Equivalently, each finite list of true report answers and strict comparisons between prices of cash-plus-portfolio positions must hold simultaneously at some allowed row. The [equivalence](../Rati/LogicalInduction/CompactGameNeighborhood.lean) does not require completeness of the rationals or a common bound on prices.

### What an order may do

Fix a date and all earlier prices. Write $L(r)$ for the finite portfolio submitted at a candidate price $r$, and $p(q)$ for the cash value of portfolio $q$ at $p$. Require, at **each** row $p$ including those outside the menu,

$$
|p(L(r))-r(L(r))|\ \longrightarrow\ 0
\qquad\text{as }r\text{ approaches }p\text{ in these neighborhoods.}
$$

The [Lean condition](../Rati/LogicalInduction/CompactGameView.lean) tests this along every ultrafilter approaching $p$. It compares the **same order** at two prices. A bounded jump in the number of shares of a fixed claim is allowed. A position of size $1/(1/2-r)$ fails at ½ if the language admits approaches with $r\ne1/2$. With both sign tests, any approach to ½ eventually has price exactly ½, so that position is admitted. Every continuous expression order in the project passes, for every choice of reports.

This is a restriction on the cash effect of orders. It does not model a machine with a fixed query allowance or a prescribed running time. A trader can react arbitrarily to the past. For a comparison of finite reads with computation see [computable search](LOGICAL_COMPUTABLE_SEARCH.md).

The distinction is strict even without reports. In [the ticket market](LOGICAL_SUBLANGUAGES.md#does-the-order-of-play-matter) expression orders can always be cleared approximately, while one trader meeting this cost condition can defeat every price history.

## The exact market test

For a countable claim language, [`Reports.joint_iff`](../Rati/LogicalInduction/CompactGameObserved.lean) gives

$$
\begin{aligned}
&\text{Every countable family of causal traders satisfying the cash condition}\\
&\text{can be protected on one market with rows in }D_n\\[2pt]
&\qquad\iff\quad
\text{the price game is viable with rows in }\overline{D_n}^{R}.
\end{aligned}
$$

Use [the general game](LOGICAL_PRICE_GAME.md#play-one-turn), including the nonemptiness and single-date upside tests. A single fixed positive stake on some tail must admit a defense. A finite-horizon reduction needs a separate argument, available on closed grids. The actual prices must still lie in the **original** menus.

* **Positive direction.** [Replay](LOGICAL_PRICE_ACCESS.md#why-an-imaginary-price-can-work) the traders' actual orders against a market in the completion, matching the costs of the first $n+1$ traders to within $2^{-(n+1)}$ on date $n$. The cash condition supplies simultaneous matching. This direction also works on uncountable claim languages. The selector uses finite reads of a description that specifies today's response function at each fixed past.
* **Negative direction.** One funded causal trader defeats all permitted markets. Its order uses finitely many exact entries of the history at each input. On a countable claim language, [finite records](../Rati/LogicalInduction/CompactReadsCover.lean) reduce the family of affordable moves and exclusion certificates to a countable cover. Choose the [first available move](../Rati/LogicalInduction/CompactGameFirst.lean). On an approach to any row the guard valid there eventually holds. Only the finitely many guards up to that one can then be selected. This gives [control of the cash discrepancy](../Rati/LogicalInduction/CompactGameGuards.lean) through every branch of the strategy.

With [no reports](../Rati/LogicalInduction/CompactGameEndpoints.lean) the completion is ordinary rational coordinatewise closure. Reporting each quote exactly gives closure under finite agreement. For known payoffs the no-report test agrees with [adaptive expression policies](LOGICAL_PRICE_ACCESS.md#three-tests-with-complete-information-about-the-truth). The general theorem concerns the larger class defined by the displayed cash condition.

## When one language makes another redundant

Say $R$ determines $B$ if at each row and for each question of $B$, some finite set of $R$ answers and some positive precision on finitely many prices force the answer. The precision and the questions may vary with the input. Then the following are equivalent, with countable claims for the last two implications back to determination.

1. $R$ determines $B$.
2. For every row set $A$, $\overline A^R\subseteq\overline A^B$.
3. Across every evidence stream, valuation and menu sequence, protection for the $R$ traders implies protection for the $B$ traders.
4. The same implication holds on **one-world streams with fixed payoffs and stationary menus**.

The [proof by separation](../Rati/LogicalInduction/CompactGameDistinguish.lean) chooses a row $p$ and a question $j$ whose answer is not forced. Take $p$ as the known payoff. Permit precisely the rows where $B_j$ gives a different answer. Every finite $R$ test at $p$ has a permitted witness. Yet the single [yes or no report](../Rati/LogicalInduction/CompactGameThreshold.lean) “Does $B_j$ give its answer at $p$?” already admits an exploiter. This also tests whether adding $B$ to $R$ can ever hurt, since determining a combined language is equivalent to determining each component.

For a **payoff definition** expressed as an existing portfolio, use the [translation theorem](LOGICAL_NAMING.md). Here a concept changes what can be observed about prices. Naming a payoff and supplying a discrete test of its price impose different obligations.

## How many questions matter?

Choose the sequence of menus first. On countably many claims a [countable sublanguage](../Rati/LogicalInduction/CompactGameThin.lean) preserves every completed row on every date, hence preserves the protection decision for every choice of evidence and payoffs. A finite record that excludes a row from the completion is a witness. Countably many such records suffice.

Choose the questions first and this can fail with **just one claim**. The [sequential fan example](../Rati/LogicalInduction/CompactGameFan.lean) encodes pairs by prices

$$
x_{n,m}=\frac{1}{1+\operatorname{pair}(n,m)}.
$$

Question $f:\mathbb N\to\mathbb N$ asks whether the price is $x_{n,m}$ for some $m<f(n)$. Every question answers *no* at zero. List any countably many questions. Choose $g(n)$ at least as large as the values at $n$ of the first $n$ questions. Permit only $x_{n,g(n)}$ for all $n$. These prices approach zero while each listed question eventually says *no*. But the question $n\mapsto g(n)+1$ says *yes* everywhere on the menu. At payoff zero the restricted language permits protection and the whole language does not.

Even a countable set of **derived** questions cannot replace this language for every menu. [Each countable derived family](../Rati/LogicalInduction/CompactGameReduction.lean) is already determined by countably many original questions. The same counterexample then applies.

## Is there a most informative safe language?

Call a language greatest if it is safe and determines every separately safe yes or no question. This forces it to determine every safe language, by testing equality to individual answers. The [greatest-language theorem](../Rati/LogicalInduction/CompactGameGreatest.lean) gives an exact answer on countable claims.

| Protection available | Consequence |
| --- | --- |
| Even the numerical game fails | No safe language exists. |
| Numerical prices work, exact observations fail | Safe languages exist, but no greatest one exists. Two separately safe languages can be unsafe together. |
| Exact observations work | Reporting every price exactly is greatest. Every greatest language determines all the exact quotes. |

Here numerical and exact refer to the two completions above. The middle row follows from a uniform construction. For **any fixed sequence of menus**, there exist two codes for the prices such that

* either code on its own leaves every numerical completion unchanged, independently of evidence and payoffs,
* together they recover every price exactly.

[Assign a pair of natural numbers](../Rati/LogicalInduction/CompactPairCode.lean) to each claim-price pair. Enumerate the [countably many requirements](../Rati/LogicalInduction/CompactPairChain.lean) for dates, finite restrictions, coordinates and desired labels on **one side**. If the chosen coordinates can jointly avoid any finite list of previously used entries, [realize the required labels](../Rati/LogicalInduction/CompactPairRows.lean) there. Use unused labels on the other side to keep the pair injective.

To see why this suffices, approach a desired numerical limit by permitted rows. Along an ultrafilter each queried coordinate is [either fixed or free to avoid any finite list](../Rati/LogicalInduction/CompactGameSplitFlexible.lean). Match the fixed ones exactly and impose the desired labels on the others, still satisfying the finite precision test and the original price constraints. [Either half](../Rati/LogicalInduction/CompactGameSplit.lean) therefore preserves numerical completion. The codes can depend on the entire menu sequence. The construction gives no computability guarantee.

Run `lake build examples.LogicalConcepts examples.LogicalObservations examples.LogicalPriceGame` to check the examples.

## Can a constant answer change the result?

In the [expiry example](LOGICAL_PRICE_GAME.md#can-every-finite-horizon-be-defended-without-an-indefinite-defense) the answer to **“Is claim zero above ½?”** is *yes* on every permitted row. With this one report there is a funded trader defeating all allowed markets. Without reports, every countable family satisfying the cash condition can be protected together. This includes all the adaptive expression policies.

Why can an answer so predictable matter? The cost condition is tested at all rational inputs. Approaching the all-½ row would ordinarily constrain a trader's orders. That row answers *no*. Requiring exact agreement on the report rules out every approach from inside the menu. A trader can now choose a different expiring claim at each price even though the chosen coordinate goes to infinity as the prices approach the limit.

There is an [exact test](../Rati/LogicalInduction/CompactExpiryReports.lean) for any collection of reports on this stream. For each finite list, the answers at the all-½ row must occur together at arbitrarily late indices $j$. This is necessary and sufficient for protection. The answers need not stabilize.

More generally, let the menu on day $n$ consist of all $p_j$ with $j\ge n$, where $p_j$ converges coordinatewise to a rational row $z$. Then [`Reports.sequence_test`](../Rati/LogicalInduction/CompactGameSequence.lean) says protection on countably many claims holds precisely if one of the following applies.

* The price game is viable on the original menus.
* The game is viable with $z$ adjoined on every date, and every finite list of reports repeats its answers at $z$ arbitrarily far along the sequence.

The completion can only add $z$. An approach to any missing row can avoid each finite initial segment of the sequence, so ordinary price comparisons force that row to be $z$. Conversely, repetitions far enough along the sequence pass both the exact and numerical tests. In the expiry example constant $z$ protects all schedules, while the game on the original menus fails from every positive stake.
