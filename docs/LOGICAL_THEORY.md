# Logical induction in Rati

[Investigatory tree](LOGICAL_INDUCTION_TREE.md) · [Lean entry point](../Rati/LogicalTheory.lean) · [Worked examples and audit](../examples/LogicalLearningAudit.lean)

**What should a reasoner believe before a proof arrives, and what should it spend computation on?** We approached this through prices. A share in a statement pays one if the statement is true and zero otherwise. A reasoner publishes prices. Traders can make money from systematic errors, including discrepancies between related statements. We then ask which prices can withstand criticism, how to learn them, and when an extra observation or proof changes a decision.

## The central distinction

Three superficially similar promises lead to different mathematics.

| Promise | What can vary | Main result |
| --- | --- | --- |
| One market resists every trading schedule | Traders may choose their schedules after seeing the whole history. | [Three conditions on the price path](LOGICAL_UNIVERSAL.md) characterize safety. |
| A market can be chosen for any countable list of adaptive traders | The price history can depend on the list. | [An announcement game](LOGICAL_ANNOUNCEMENTS.md) characterizes protection against policies that choose an expression for today's order after reading the past. |
| A learner works across possible evidence streams | The same rule must publish prices before future evidence is known. | [A branching model](LOGICAL_BRANCHING.md) separates a safe answer on each stream from one online rule for the family. |

These distinctions matter for interpreting [Garrabrant et al.'s *Logical Induction*](https://arxiv.org/abs/1609.03543). That criterion concerns efficient traders. Several results here allow arbitrary schedules, unrestricted computation on the past or a separate expression for every date. The trader class and the order of choices are part of each theorem. For [computable rational prices with decidable consistency of finite Boolean assignments](LOGICAL_TRADERS.md), a program that sees only the date can witness any failure of unrestricted safety. This does not give a polynomial time bound.

## What the proofs establish

### Logic and evidence

The [market model](../Rati/LogicalInduction/Market.lean) takes claims, payoffs and decreasing sets of plausible worlds. A finite portfolio combines the claims. An exploit has a single bound on losses over all dates and then-plausible worlds, and no bound on gains. Different worlds may witness different gains. This lets us study Boolean claims, graded payoffs and [direct bounds on portfolios](LOGICAL_WORLDLESS.md) in a common framework.

For a fixed price path over an Archimedean ordered field, protection against **all schedules** has three exact tests.

1. At every date, each portfolio with a payoff floor on the live worlds also has a payoff ceiling there.
2. Eventually a uniform bound limits what any one-day trade can earn while risking one unit.
3. On a tail, the total absolute repricing of overnight holdings is uniformly bounded when each holding's payoff range is at most one on the worlds then live.

The third test permits a different holding each night. A succession of small revisions can therefore matter even if every individual quote converges. We also studied [which evidence admits prices](LOGICAL_RESOLUTION.md), [what additional logical operations change](LOGICAL_PROFILES.md), [when traders can find a violation by computation](LOGICAL_TRADERS.md) and [when a market can be computed](LOGICAL_COMPUTABLE_SEARCH.md).

### Computation and prediction

In a market revealing one bit a day at fair odds, [polynomial-time safety](LOGICAL_COMPLEXITY.md) is equivalent to rational martingale randomness in a uniform bit-cost model. A trader can already own many distant claims. The liability of those positions bounds their possible upside, so a fast forecaster can match the growth rate of every funded book. Conversely one new order per day suffices to trade a forecast. A single common polynomial-time interpreter misses paths that another fast trader exploits. At [odds approaching zero](LOGICAL_COMPLEXITY.md#when-the-odds-approach-zero) a gain on a world about to disappear can still separate the market criterion from settled log loss.

In [singular Bayesian models](LOGICAL_SLT.md), the optimal surviving capital on repeated successes equals the query budget for a fresh prior draw accepted by its likelihood. A single share per date tracks the logarithm of that capital to bounded error. The [settlement threshold](LOGICAL_SLT.md#a-phase-boundary-for-other-questions) depends on two pairs of volume exponents. A concept changes expected search work by exactly its prior share divided by its posterior share if conditional draws cost one. Filtering global draws by rejection eliminates the saving.

[Shared submarkets](LOGICAL_ROUTING.md) test global safety exactly for finite-range date schedules. Isolating their histories can hide a signal even with two labels. A common polynomial evaluator lets one learner compete with all the proposed partitions. Separate Bernoulli estimates gain the improvement in hindsight fit and pay an additional half-log sample size per occupied label, with an explicit error bound.

### What a trader can observe and remember

For rational prices and adaptive expression policies, [joint protection](LOGICAL_ANNOUNCEMENTS.md) is equivalent to nonempty price menus, the local floor-to-ceiling condition, and some date and positive stake from which the market can block gains above one for every finite horizon. The market may choose a different response for each horizon. At an [exact threshold](LOGICAL_ANNOUNCEMENTS.md#why-the-extra-cash-matters), defending every finite horizon can differ from defending forever.

* [One adaptive buyer](LOGICAL_INDUCTION_FRONTIERS.md#when-does-adaptivity-enlarge-the-class) can read a single earlier quote and beat a market safe against a specified countable static class. The market depends on that class. A known finite grid allows simulation by a static expression, but the smallest simulation can require exponentially many orders in the bit length of the answer.
* [A stationary interval](LOGICAL_INTERVAL.md) gives an exact boundary calculation. With both zero and one live, cash ¾ and prices in [¼, ¾], a trader needs two dates to win. Widening the interval to [⅕, ¾] lets the market defend the same stake indefinitely.
* [Moving price menus](LOGICAL_CHAINS.md) lead to a test using finite chains of solvent purchases. With convex numerical closures and suitable bounds, a single trader reading only today's prices on allowed histories can witness failure. No nesting of the menus is required.
* [Portfolio trees](LOGICAL_PORTFOLIO_TREES.md) add decisions based on expressible yes-or-no observations. If these distinguish suitable convex pieces, one finite record of each date suffices for every later decision of a witnessing trader.
* [One bit can be necessary](LOGICAL_PORTFOLIO_TREES.md#when-is-one-bit-necessary). When prices open at ¼ or ¾ and close at ½, a trader can force unbounded profit exactly when it can distinguish the opening quotes on infinitely many rounds. The trader need only carry a bit to the next close on permitted histories. With one unit at risk, forgetting every opening limits gains to seven on every permitted history.
* [Unbounded signals](LOGICAL_LAWS.md) expose a limit of this reasoning. A trader may read the price of a claim it cannot safely hold and use the number to scale another trade. Two markets can agree on all solvent portfolios and give different protection.

### Learning and concept formation

A useful concept preserves a distinction that changes a prediction or a decision. [Portfolio dictionaries](LOGICAL_DICTIONARY.md) ask when combinations of observed forecasts determine other forecasts. [History records](LOGICAL_RECORDS.md) ask which pasts the learner can merge. [Reconstruction](LOGICAL_RECONSTRUCTION.md) shows that an observer capable of identifying safe prices may still need to publish several changes together to trade safely.

We formalized [supervision by delayed labels or price revisions](LOGICAL_SUPERVISION.md), [combining experts](LOGICAL_AGGREGATION.md) and [which collections of losses suffice](LOGICAL_SCORE_BASIS.md). In the binary example, grade today's quote against the midpoint observed $a_i$ evidence bits later. Bounded cumulative absolute error relative to today's interval width characterizes safety on every path exactly when the partial sums of $4^{-a_i}$ stay bounded. That is a condition on a particular learning model. Safety alone gives no general deadline for the last large prediction error.

For [self-reference](LOGICAL_ENDOGENOUS.md), a claim can settle later according to whether its own earlier price fell below a threshold chosen from the preceding history. The construction supplies consistent evidence in this setting. It leaves broader questions about which feedback rules a learner can solve.

## What the experiments established

The initial Mathlib work tested concrete decisions under search costs. These are earlier measurements. Proof checks verify the mathematical implications of the records and the successful proofs.

| Decision | Observed result | Consequence |
| --- | --- | --- |
| [Choose a search method](LOGICAL_INDUCTION_PROTOCOL.md) | At four planned deadlines a fixed cascade and a hindsight chooser each solved 19 of 60 held-out goals. | Measure search cost at fixed coverage. |
| [Stop early](LOGICAL_RESIDUALS.md) | A trained rule kept all 81 available proofs on 265 test statements and saved 8.1% of work. It lost 15 of 30 proofs on a targeted challenge. | Reject this rule for lossless pruning. The same recorded state could conceal a rescue or a failure. |
| [Buy and reuse a lemma](LOGICAL_DECISIONS.md) | In one comparison, trying the helper before unfolding kept all six proofs for 22% less work than the reverse order. On four fresh blocks a helper raised coverage from 9 to 11 of 32. | Keep the direct fallback. Compare actual proof identities and charge setup costs. |
| [Predict which lemmas will pay](LOGICAL_ACQUISITION.md) | Two files explained an apparent gain. Later purchases lost money even when squared prediction error improved slightly. | Test the value of the decision under a new workload. |

## What remains open

The [research tree](LOGICAL_INDUCTION_TREE.md) tracks the assumptions attached to each result. We still need a general test for the information a trader must retain when the price menu has no known decomposition into distinguishable convex pieces. Longer-term questions concern efficient construction, deriving useful representations from evidence and feedback, and which losses support reliable decisions under finite computation. The current empirical results do not establish a generally safe pruning rule or a generally profitable lemma purchaser.

## Checking the results

Run `lake build examples.LogicalLearningAudit` to check the listed Lean modules and inspect every declaration's axiom dependencies. The [audit](../examples/LogicalLearningAudit.lean) allows only `propext`, `Classical.choice` and `Quot.sound`. The [research tree](LOGICAL_INDUCTION_TREE.md#what-the-first-investigation-established) links the separate training and replay records.
