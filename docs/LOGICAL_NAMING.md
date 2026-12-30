# What changes when a concept gets a price?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Price menus](LOGICAL_PRICE_MENUS.md) · [Dictionary learning](LOGICAL_DICTIONARY.md) · [Four-valued profiles](LOGICAL_PROFILES.md) · [Named observations](LOGICAL_CONCEPT_TESTS.md)

Suppose a learner already prices enough claims to value a new definition. Does a trader who can use the new name have more power?

**At the exact derived price, every trade using the new name can be translated back.** But the obligation to publish a price in a particular set can make a difference. A new name can make a market impossible even if both final truth values are permitted and the payoff was already available for trade.

## A worked separation

Use [Belnap–Dunn evidence](../Rati/LogicalInduction/FourValued.lean). A formula has two support bits. It may be supported, refuted, both or neither. Negation swaps the bits. On date $i$ publish both atom $i$ and its negation. Every individual formula eventually has both signs of support. There is no date by which all atoms do.

Consider the price menu

$$
A=\{0\}\cup[1/2,1]\cap\mathbb Q .
$$

If only positive support is quoted, this menu works for any given countable family of adaptive traders. All four observations are already expressible using those prices. Write $P(x)$ for the price of positive support for formula $x$.

| Observation of $x$ | Derived price |
|---|---|
| Positive | $P(x)$ |
| Negative | $P(\neg x)$ |
| Both | $P(x\wedge\neg x)$ |
| Neither | $1-P(x\vee\neg x)$ |

We can give every policy access to all four observations, select the base prices in $A$ and publish the derived prices above. If $P(x\vee\neg x)=3/4$, for instance, the last price is $1/4$. Requiring **every** named price to belong to $A$ forbids this quote.

Could another choice of prices fix it? **No.** At every date a later atom could still have neither sign. The eventual value of that observation is zero. A uniform menu must be dense on some interval just above zero. Here the missing interval gives one funded continuous trader with a uniform deadline for each target, even if the market maker need not enforce any of the price identities in the table.

The market also distinguishes two different quantifier orders. There is no single price path for this calendar that protects against all trading schedules, even with all prices allowed. This follows from the [unrestricted four-valued theorem](../Rati/LogicalInduction/BooleanFrontierFourValued.lean) because the calendar issues finitely many reports on each day over an infinite atom language.

[Run the example](../examples/LogicalNaming.lean) · [Derived prices and obstruction](../Rati/LogicalInduction/CompactSupportNames.lean) · [Endpoint tests](../Rati/LogicalInduction/CompactSupportPrices.lean)

### Which features of this calendar matter?

Keep the assumption that both signs are eventually forced for each atom. For an arbitrary report calendar and a nonempty set of atoms, the general tests on a common menu are as follows.

| Feature of the evidence | Additional requirement |
|---|---|
| Positive support is traded | One lies in the closure of the menu. |
| Some atom might still lack at least one sign on arbitrarily late dates | The menu is dense on an interval just below one. |
| All four observations are traded | Zero also lies in the closure. |
| All four are traded and an atom with **neither** sign remains possible arbitrarily late | The menu is also dense on an interval just above zero. |

These tests are necessary and sufficient. The last row is genuinely different from the second. If every atom has at least one sign in every possible world, structural induction shows that each formula has at least one sign as well. The claim of neither is then settled. This [atomic reduction](../Rati/LogicalInduction/CompactSupport.lean) uses the semantics of the connectives.

## The translation theorem

On date $n$ give public claim $j$ a cash component $b_{nj}$ and finitely many signed positions $a_{nji}$ in base claims. Assume the following identity on every world still live on that date.

$$
v'_j(w)=b_{nj}+\sum_i a_{nji} v_i(w).
$$

The recipe may change by date. Apply the same formula to prices. In a policy, substitute each price lookup using the recipe belonging to the date *looked up*. When an order for $q$ shares is submitted, send $q a_{nji}$ shares of each component using the recipe belonging to the date *of trade*. Cash drops out of the difference between payoff and purchase price.

The substitution respects causal ranks. An adaptive policy sees the exact translated past, and its current expressions use the translated current row. Because the live sets shrink, every old identity remains valid at every later live mark. Thus **the entire profit history is identical**. There is no approximation term and no loss in the funding guarantee.

* A finite-observation price selector in the base language gives one for the public language if all its derived prices are allowed. The construction can retain the actual base path as witness.
* A funded public attack gives a funded attack on every base market whose derived prices meet those restrictions.
* If there are suitable translations in both directions, the [entire priceability classification](../Rati/LogicalInduction/CompactLanguageEndpoint.lean) transfers. The two translations can differ. They need not compose to an identity.

The [compiler](../Rati/LogicalInduction/CompactLanguage.lean) operates on actual order syntax. [`Recipe.publish` and `Recipe.forces`](../Rati/LogicalInduction/CompactLanguagePolicy.lean) give the two directions. [`expanded_safe`](../Rati/LogicalInduction/CompactLanguageDictionary.lean) uses the same portfolio dictionary and quote map as [the unrestricted theory](../Rati/LogicalInduction/UniversalDictionaryRead.lean). The new fact is that the translation stays within the restricted strategy classes, before prices have been selected.

## Which logical assumptions are needed?

Take any set of atoms and binary connectives. Interpret negation and those connectives on a carrier $S$. Pick Boolean observations of values in $S$ to trade. A learner can use a different carrier $U$ with its own operations and observations. Let $R(s,u)$ relate semantic values to their learned representations.

The [formula theorem](../Rati/LogicalInduction/CompactDecisionFormula.lean) needs three local facts.

1. For each atom separately, some finite date suffices to relate all remaining values of that atom to its proposed representation.
2. Applying a connective on both sides preserves the relation on related arguments.
3. Related values give identical answers to every traded observation.

An induction over [`PropExpr`](../Rati/LogicalInduction/Propositional.lean) proves eventual decision for each formula. A binary node takes the later of its two children's dates. The relation need not be functional, computable, injective or a complete description of the latent truth value. There is no Boolean law or negation axiom in this implication.

This is a sufficient representation result. A learner with access to fewer contexts can need less information. Compare the [memory needed when continuations are restricted](LOGICAL_RECORDS.md). The relation and the proposed representations are inputs to the theorem. Finding them from examples is a separate learning problem.

## Exact menus for any eventually decided observations

Suppose each observed bit $j$ eventually has answer $a_j$, true or false, in every remaining world. There need be no joint surviving assignment. For the general [portfolio test](LOGICAL_PRICE_MENUS.md#the-general-price-test), replace each price $p$ of an eventually false claim by $1-p$ and measure each world's disagreement with $a_j$. A feasible position assigns at most one unit of total stake to the disagreements of any live world among positions already purchased. This is [`Decision.criterion`](../Rati/LogicalInduction/CompactDecision.lean).

With a **single menu** across the whole language, on a stream live every day, this reduces to [`Decision.fixed`](../Rati/LogicalInduction/CompactDecisionFixed.lean).

* Each answer occurring in the language must be in the closure of the menu.
* If claims with answer true remain undecided arbitrarily late, the menu must be dense on an interval immediately below one.
* If claims with answer false remain undecided arbitrarily late, it must be dense on an interval immediately above zero.

If negation flips the observed bit on both representations, any undecided atom and its negation supply the two polarities. Both intervals are then necessary whenever there is always such an atom. For a **finite** menu, protection is possible exactly when there is a common decision date and every occurring answer is itself available. This [finite-menu theorem](../Rati/LogicalInduction/CompactDecisionFinite.lean) needs no negation.

The direction of the reduction need not be known to an executing learner. The result classifies existence for a specified stream. It supplies neither the final answers from an evidence oracle nor a bound on how fast a learner could find them.
