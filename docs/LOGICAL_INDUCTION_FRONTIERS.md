# Which assumptions are doing the work?

[Research summary](LOGICAL_THEORY.md) · [Research tree](LOGICAL_INDUCTION_TREE.md) · [Replay and learning](LOGICAL_INDUCTION_PROTOCOL.md)

The baseline is [Logical Induction, sections 3–5](https://arxiv.org/abs/1609.03543). In the [local formulation](../Rati/LogicalInduction/Market.lean), exploitation means **bounded downside and unbounded upside** over all pairs of dates and worlds still plausible on that date. The worlds witnessing the upside may change. This choice drives several results below. “Checked” refers to linked Lean results. Proposed extensions and paper arguments have separate labels.

## B1. Choice from the past

**How much history is needed?** The [announcement game](LOGICAL_ANNOUNCEMENTS.md) gives a test for joint protection against any specified countable list of adaptive policies. On [moving convex menus](LOGICAL_CHAINS.md) satisfying the stated bounds, a single funded expression strategy that reads just today's quote on permitted histories can witness failure. For [distinguishable convex pieces](LOGICAL_PORTFOLIO_TREES.md) one finite list of bits per date suffices. The [round-trip example](LOGICAL_PORTFOLIO_TREES.md#when-is-one-bit-necessary) shows why completely forgetting the past can change the answer. These are existence results for a response to a particular list. See [two-sided prices](LOGICAL_TWO_SIDED.md) for when a single path can withstand all schedules.

**Checked result.** Fix a sequence of policies indexed by natural numbers before constructing prices. On day $n$, a [`Policy`](../Rati/LogicalInduction/AdaptivePolicy.lean) receives the first $n$ public price vectors. It emits a finite list of orders. The claims, sizes and expression syntax may depend discontinuously on that past. Only [expressions of rank at most $n$](../Rati/LogicalInduction/Features.lean) can consult today's candidate. This preserves continuity in the prices being chosen today.

For a shrinking world stream, rational payoffs bounded in $[0,1]$ on the initial worlds and exact finite joint projections, [`Adaptive.exists_market`](../Rati/LogicalInduction/Adaptive.lean) gives **one market simultaneously protected against every policy in the list**. The policy at index $k$ is evaluated on the history that this market actually publishes. No countability assumption on claims is needed for this existence result. `market_li` verifies a recursive implementation when claim equality, codes, projections, enumeration and proposal can be executed.

### Why freezing is legitimate

1. Changing today's candidate leaves every selected list through today fixed (`Policy.freeze_agree`). Today’s executed quantities still respond to that candidate. `trader_replay` and `profit_replay` compare portfolios and profits even when the candidate differs from the history used to choose the lists.
2. [`Replay.check`](../Rati/LogicalInduction/AdaptiveReplay.lean) transfers the entire [profit check](../Rati/LogicalInduction/FirmCheck.lean). It suffices that the first $n+1$ indices agree on emitted lists through $n$. Activation dates, support, earlier budget breaches, remaining balances and damping agree. A policy switching claims keeps its account.
3. At each date construct prices using the history so far, with zeroes in unpublished slots. After the run, freeze **one** static enumeration along the completed history. Every check holds for it by step 2. [`Adaptive.li_of_passes`](../Rati/LogicalInduction/Adaptive.lean) invokes the static proof and transfers protection back to the original policies. A new hindsight choice of policy at each date would evade this argument.

[The example](../examples/Adaptive.lean) reads the denominator of yesterday's price for claim zero. Correcting a proposal of ¼ to ½ switches the next purchase from claim 4 to claim 2. The exhausted unit account receives scale zero and an otherwise identical account activated today receives scale one. `no_static_buyer` shows that a single static expression list cannot duplicate these trades across all bounded histories.

### Graded payoffs and feedback

[`AdaptiveGraded`](../Rati/LogicalInduction/AdaptiveGraded.lean) removes finite projections of the **original** bounded rational payoffs for existence. It offers an auxiliary claim for each pair of a precision and an original claim. The choice of precision uses the structural volume of the lists fixed by earlier public prices. Yesterday's prices must be read from yesterday's chosen copies. `slot_agree`, `diagonal_eq` and `replay` justify this reconstruction and `readout_li` transfers protection to the unrounded payoff. Execution needs joint projections of the tagged payoffs. In the [example](../examples/AdaptiveGraded.lean) with infinitely many possible degrees, the first day uses five subdivisions. The corrected quote changes tomorrow's order size and reduces the next grid from seventeen subdivisions to nine.

[`AdaptiveTests`](../Rati/LogicalInduction/AdaptiveTests.lean) interleaves an existing enumeration with registered critics. A critic picks a linear test from past prices and scales its trade by today's positive excess. For a test valid in every plausible world that day, the cumulative weighted squared excess is bounded for that critic if each day has a plausible world. `delayed` allows later validity given a bound on interim shortfall and a uniform bound on total outstanding exposure along the realized history. Recovering the larger static suite additionally requires its witness coverage and a surviving world.

In [A2](LOGICAL_INDUCTION_PROTOCOL.md#what-a-critic-may-infer), each outcome has a first proof receipt or none. A shorter deadline cannot pay more than a longer one on the same run. [`eventually_ordered`](../Rati/LogicalInduction/SearchDeadline.lean) lets the critic choose a different comparison each day. Every fixed positive reversal size is exceeded only finitely often. The bound depends on the registered policy, and the theorem supplies no forecast accuracy or uniform finite stopping time.

### When does adaptivity enlarge the class?

The general policy interface allows arbitrary functions of previous price vectors, which may have infinitely many coordinates. `Transcript` restricts each execution to a terminating sequence of individual reads. The following two results narrow down what one such read can buy.

**Unbounded precision.** [`AdaptiveSeparation`](../Rati/LogicalInduction/AdaptiveSeparation.lean) gives one fixed buyer and one singleton world. For *each* listed static class there is a market safe against that class which this same buyer exploits. At day $n$ choose $K_n$ larger than every positive claim traded tomorrow by indices through $n$. Price the zero-payoff signal at $1/K_n$. Make claim $K_n$ free tomorrow and price every other unit payoff at one. Each static strategy can hit the free claim on only finitely many dates. Choose $K_n$ large enough that even the best profit on the signal for the first $n+1$ strategies is summably small. The buyer reads the denominator and collects one unit each day after the first. The market depends on the static class. This establishes a difference in **protection**, beyond a difference in how to express trades.

**Known finite prices per coordinate.** [`AdaptiveGrid`](../Rati/LogicalInduction/AdaptiveGrid.lean) goes the other way. Give each past date and claim its own finite set $G$ of possible quotes. A read can be compiled by adding all its branch portfolios, multiplying the branch for $q\in G$ by

$$
\prod_{u\in G\setminus\{q\}}\frac{p-u}{q-u}.
$$

This is one at $q$ and zero at the other listed prices. Induction through the transcript yields a single static strategy agreeing on every history that respects the grid, even while varying today's candidate. A class covering the compiled strategies inherits the comparison on such histories. The compilation may expand the expression enormously. Existence of a protected market constrained to a prescribed grid is a separate question.

**Exact price of the simulation.** Take $G_M=\{1/k:1\le k\le M\}$. On day one, across histories with prices in $G_M$, the buyer may name any claim from 1 through $M$. The traded support of a fixed list must contain all of them. [`orders_lower` and `exact_size`](../Rati/LogicalInduction/AdaptiveSeparation.lean) prove a lower bound of $M$ orders even for that one day, and show the compiler attains it. For $M=2^b-1$ the denominator fits in $b$ bits. The buyer emits one order. Static simulation takes exponentially many orders in $b$ before counting any arithmetic. The [executable checks](../examples/Adaptive.lean) cover all seven three-bit responses, then show the mismatch at denominator eight.

### What can we certify after a finite run?

The infinite-horizon criterion alone gives no fixed date for the last mistake. [`CheckedThrough.profit`](../Rati/LogicalInduction/AdaptiveBounds.lean) uses additional evidence that can be checked on a finite run. Assume bounded payoffs and exact finite joint projections. At each date through $N$, prices must lie in $[0,1]$ and must have passed the budgeted firm's test under the actual published past. Future prices can be arbitrary. The proof replaces them by zeros and uses causality to preserve all profits through $N$. Suppose policy $i$, counting trades from its activation at $i$, loses at most $b$ units cumulatively for every prefix and every world still plausible there. Take $b$ to be a natural number.

The account with budget $b+1$ then trades at full size. Its weight in the firm is $2^{-(i+b+2)}$. [The firm's profit](../Rati/LogicalInduction/Construction.lean) dominates this weight times the account's profit minus two, while all the daily allowances sum to less than one. Consequently the trader's profit through $N$ in any surviving world is below $3\cdot 2^{i+b+2}$.

For critic $k$ the interleaving assigns $i=2k$. If a world is plausible at $N$, the sum of the critic's selected weighted squared excesses **from activation through $N$** is

* below $12\cdot 4^k$ for immediately valid tests,
* below $3\cdot 2^{2k+b+2}+b$ for delayed tests with nonnegative interim risk and outstanding exposure bounded by $b$ at every prefix. Tests released by $N$ must be valid at release.

These bounds grow quickly for later critics. They need the actual geometric firm check. In particular, these numeric constants do not automatically transfer through the graded payoff approximation. [`SearchDeadline.count_bound`](../Rati/LogicalInduction/SearchDeadline.lean) gives fewer than $12\cdot 4^k/\varepsilon^2$ selected reversals of size at least $\varepsilon>0$ since activation. For critic zero and a reversal of at least ½, at most 47 such dates can occur in any checked prefix.

[The delayed example](../examples/AdaptiveDelay.lean) has $W_n=\{w\in\mathbb N:w\ge n\}$. World $w$ makes just claim $w$ false. The critic can ask about today's claim or revisit yesterday's. Today's claim can still be false, yet every selected claim pays one by tomorrow. Only the most recent position contributes to exposure, which is at most one. Lean proves total loss below 25 on every prefix, although **no world survives forever**. This also tests the daily existence assumption in [B3](#b3-which-parts-of-a-logic-does-the-market-need).

### Can we bound the date of the last large mistake?

**A sufficient condition.** Keep the preceding finite-check assumptions. Suppose every active policy has nonnegative daily profit in every world then plausible, through day $N$. This holds for a bank of immediately valid critics with otherwise idle accounts. Each budget copy trades at full size. [Summing over budgets](../Rati/LogicalInduction/AdaptiveRates.lean) gives policy $i$ weight $2^{-(i+1)}$. Since the other policies cannot offset its gains, it alone can receive at most the whole daily allowance $2^{-(N+1)}$ after weighting.

For an active critic $k$, [`daily_loss` and `daily_reversal`](../Rati/LogicalInduction/AdaptiveRates.lean) therefore give

$$
\mathrm{loss}_k(N)\le 2^{-(N-2k)}.
$$

The critic can still select a new comparison from the past each day. For unit-weight deadline comparisons, loss means the square of the positive short-minus-long price difference. In the [two-run example](../examples/SearchDeadline.lean), critic zero therefore sees a reversal strictly below ½ from day three onward, even as its choice changes.

**Why the extra condition matters.** [`LateReversal.no_uniform_deadline`](../Rati/LogicalInduction/LateReversal.lean) fixes one run that never finishes, one world, and one enumeration. Policy zero tests the two deadlines. Policy one buys a share of the short-deadline claim every day after activation. All others are idle or compare a deadline with itself. Quote zero everywhere except for a price of ½ on the short claim once, at any chosen positive date.

* The critic earns ¼ and the buyer loses ½. The weighted sum is $(1/2)(1/4)+(1/4)(-1/2)=0$.
* Every account stays above its loss limit, so damping never intervenes. The market passes the actual firm check forever and is protected against this enumeration.
* Each individual stream has only one reversal. Across these streams it can fall after any proposed cutoff. Even with the same checker and the same policies there is no uniform deadline.

This separates two design choices for a practical reviewer. One can check an aggregate firm containing ordinary bets and count violations over time. A separate check for immediately valid critics gives a daily rate **if both checks can be met**. Joint feasibility and the cost of finding those prices remain open.

### What can a critic see today?

A [discontinuous response to today's price](../Rati/LogicalInduction/Online.lean) can defeat the simultaneous one-day profit cap. For existence itself these results isolate the role of the permitted observation.

* On one new claim, [price questions](LOGICAL_SIGNALS.md) test which answers are dense in an interval. [Delayed and overlapping evidence](LOGICAL_SIGNAL_COST.md) changes the cost of losing part of that interval.
* With [a shared permanent risk](LOGICAL_SPREAD.md) a critic can read one quote exactly. Revealing just the reduced denominators of two quotes can defeat every market.
* [Sharing one bit from each of two prices](LOGICAL_POOLING_BITS.md) can defeat all markets when separate readers, each making finite choices from its exact quote, can be protected together. With one common calendar, [advance orders](LOGICAL_ADVANCE.md) preserve this separation exactly when the number of earlier dates that could still hold open positions is bounded. For two private digits, restrict that count to dates when both questions were sufficiently precise.
* [Giving each critic a personal horizon](LOGICAL_PERSONAL.md) preserves protection even with no common bound on the horizons. One exception can make every member of an infinite family essential. The profit ceiling needed for smaller groups can grow without bound.

### What remains open

[Clocked traders](LOGICAL_COMPLEXITY.md) now cover a binary disclosure market with exact rational arithmetic. They account for the whole order list, replaying evidence and printing quantities. One uniform polynomial interpreter cannot test all the exploitable paths.

[Learning a partition](LOGICAL_ROUTING.md) now connects this question to concept formation. A single polynomial learner can exploit every path exploited by a member of a given jointly polynomial library. Sharing only local histories can lose signals. Each occupied label pays a half-log charge for a Bernoulli parameter, up to one nat of error. The remaining computational question is how to charge for constructing and ordering the candidate partitions.

**Next fork.** Distinguish the precision of a price read from the number of reads. Extend those clocks to precision requests on arbitrary quote menus. Measure the cost of replacing branch choices by static expressions. Track the market maker's cost separately. B1 proves protection for a given enumeration. It puts no polynomial bound on producing orders or on finding a passing quote.

## B2. Delay and open positions

**Checked endpoints.** [FinitePosterior](../Rati/LogicalInduction/FinitePosterior.lean) protects all traders by conditioning strictly positive weights on finitely many latent worlds. [`bits_impossible`](../Rati/LogicalInduction/OpenFrontier.lean) rules out unrestricted protection even when each new bit settles true tomorrow. The seller there can take increasingly large stakes.

**[Proved in Lean](LOGICAL_EXPOSURE.md#the-one-sided-test).** Suppose each day $i$ has a fixed menu $S_i$ of binary claims. Each listed claim is eventually certified true, worlds shrink and every day has a plausible world. Allow *every fixed schedule* of orders on those menus with total absolute shares at most one per day. Prices lie in $[0,1]$. Define

$$
K(N,w)=\#\{i\le N:\ \exists x\in S_i,\ v_w(x)=0\},\qquad w\in W_N.
$$

**A protected market exists exactly when $K$ is uniformly bounded.** Count opportunities to trade, including repeated listings of one claim. Count them in a *single* plausible world at a time.

* If $K\le B$, quote one throughout. On days where all eligible claims are true in $w$, profit is zero. On each remaining day it is at most one. Thus cumulative upside is at most $B$.
* In any protected market, for each $\epsilon>0$ all sufficiently late eligible quotes exceed $1-\epsilon$. Otherwise select infinitely many discounted purchases, waiting until each is certified before the next. Downside is at most one and each completed purchase earns at least $\epsilon$.
* If $K$ is unbounded, construct successive blocks $k=1,2,\ldots$. Go beyond the previous block and the cutoff for $\epsilon=2^{-k}/k$. Discarding this finite prefix leaves $K$ unbounded. Choose a horizon and a plausible world there with at least $k$ distinct remaining dates offering a false claim. Short one such claim on each of those dates. The whole block risks at most $2^{-k}$ in any world at any prefix. At its chosen horizon those sales earn at least $k-2^{-k}$. Prior blocks together lose at most one. This gives bounded downside and unbounded upside.

The schedules may be chosen after fixing the whole market. The proof uses the order of quantifiers “for every market there exists a schedule.” It supplies no uniform computable seller. That gap is precisely where B1 matters.

**Controls.** [The examples](../examples/Exposure.lean) include a stream with many open claims but at most one plausible error at once. The general theorem covers graded one-sided shortfalls, varying volume and either eventual answer. With two-sided risk, [carry across days](LOGICAL_EXPOSURE.md#two-sided-errors-can-cancel) can make equal absolute forecast errors safe on one price path and exploitable on another.

**Unrestricted trading.** [The path theorem](LOGICAL_UNIVERSAL.md) separates local upside, one-day depth and cumulative movement. A finite list of bets with cancelling shares tests existence over countable languages. [A single static market](LOGICAL_CARDINALITY.md) shows why countability matters over $\mathbb Q$. With [one rule across possible histories](LOGICAL_BRANCHING.md), a quantitative mistake bound replaces the permission to optimize each path separately.

**Computable trading.** [Recognizing finite experiments](LOGICAL_TRADERS.md) can bridge the gap between a witness chosen with hindsight and a total program. With computable prices and decidable consistency of finite truth assignments, the unrestricted path criterion is exact for computable schedules. [Trading on the fresh bit](LOGICAL_SPEED.md) shows what changes when the schedule cannot compute the current quote.

## B3. Which parts of a logic does the market need?

Change one premise at a time. Preserve the timing and trader class when comparing definitions.

| Premise to weaken | Proposed replacement and decisive test |
| --- | --- |
| A fixed syntax and classical truth | [Evidence](../Rati/LogicalInduction/Evidence.lean) separates reports, models and bounded observations. [Substitution and transport](../Rati/LogicalInduction/Propositional.lean) already work across carriers. Require a translation to preserve dated evidence and joint portfolio payoffs. Try it on [four-valued support](../Rati/LogicalInduction/FourValued.lean) and [graded truth](../Rati/LogicalInduction/Lukasiewicz.lean). |
| A named world surviving forever | [`delayed_bounded_loss`](../Rati/LogicalInduction/MovingClaims.lean) already uses daily nonemptiness, an admitted test, validity at release and bounded outstanding exposure. Audit each use of a common witness in the [larger suite](../Rati/LogicalInduction/UnconditionalSuite.lean). [The delayed example](../examples/AdaptiveDelay.lean) uses the shrinking tails $W_n=\{m\in\mathbb N:m\ge n\}$, whose intersection is empty. |
| Truth entails a usable proof | Separate model validity, a finite certificate and a certificate found before the deadline. [The evidence example](../examples/Evidence.lean) exhibits the first gap. Charge the search to measure the second. |
| Explicit worlds | [Portfolio bounds](LOGICAL_WORLDLESS.md) transfer exploitation exactly. A finite-window criterion works for countable claim languages even without a scalar representation. Over the rationals one must check residual shares as well as cancellation. |
| Closure under logical operations | [Product replication](LOGICAL_PROFILES.md) turns unrestricted safety into eventual finiteness of joint payoff profiles under the stated hypotheses. An approximation with fixed positive error need not do so. |
| A unique sharp price | [A safe selector inside the spread](../Rati/LogicalInduction/InfraLI.lean) suffices for bid–ask protection. Check whether the spread makes a downstream decision vacuous. [Strict propriety fails](../Rati/LogicalInduction/TrainableInfra.lean) for the repository's worst-case interval score criterion. Evaluate width and realized decision loss explicitly. |

[Tests on the evidence itself](LOGICAL_RESOLUTION.md) separate local comparisons from cancellation across many dates. [Missing limits](LOGICAL_CARDINALITY.md) can obstruct pricing even when every finite test passes. [Stability](LOGICAL_STABILITY.md) asks what different safe prices can still disagree on.

A second framing comes from online learning. [Defensive forecasting](../Rati/LogicalInduction/DefensiveLI.lean) can turn a suitable square-root bound into protection for harmonically scaled trades. Unscaled cumulative gain may still diverge. Compare the *same* forecasts under regret, delayed relation loss and bounded-risk exploitation before claiming an equivalence.

## C1. What forces a distinction?

**Checked.** [`supports_iff`](../Rati/Bridge/ContextMarket.lean) holds a record of an expression fixed across all shrinking streams of finitely many hypotheses. Each stream gets its own market. Equal records must give equal payoffs under every continuation and hypothesis. For necessity, a singleton stream and a repeated two-leg spread suffice. For sufficiency, condition a uniform prior. [The context learner](../Rati/Condensation/ContextLearning.lean) needs representatives of every future behavior and access to vectors of hypothetical answers. Probe count alone understates that cost.

**Restricted observations.** When singleton streams are unavailable, [positive weights per terminal support](LOGICAL_RECORDS.md) replace equality on every hypothesis. There need not be a least admissible record or a common prior. With $h$ permanently plausible Boolean worlds, the minimal panel size needed to decide record feasibility from exact joint laws is within one of $\log_2 h$. The exact value is proved for all $h\le16$ and many larger sizes.

**Observing a market.** [Concepts as portfolios](LOGICAL_DICTIONARY.md) give a different test. Which earlier prices determine all the others under the safety constraint? A [probe](LOGICAL_OBSERVATION.md) may ask finitely many questions and choose the next ones from the answers. Identifying a target can be easier than [publishing safe approximations](LOGICAL_RECONSTRUCTION.md). On signed boxes the distinction leads to exact results for [a shared reader](LOGICAL_ADVICE.md) and [a computable reader](LOGICAL_EFFECTIVE.md).

### A record for choosing whether to buy

A more limited decision admits a different answer. [LemmaReuse](../Rati/Bridge/LemmaReuse.lean) compares buying one checked lemma with passing. For each state and each possible future block, retain a triple $e,s,u$ of extra solves, work saved before setup and charged uses. Give every extra solve the same prize $p$, charge an additional fee $f$ per use and pay $S$ once. Buy exactly when the expected value of $pe+s-fu$ covers $S$, with either action allowed at equality. This compares two specified protocols.

**What has to be remembered?** Require the same record to support the optimal decision for every finite rational distribution of blocks and all nonnegative rational prices. `sufficient_iff` says two states can share a record exactly when their triples agree for every continuation or both always have $e\le 0$ and $s\le 0$. The latter states can always pass. `two_suffice` reduces any obstruction to at most two continuations.

In the [checked example](../examples/LemmaReuse.lean) two histories agree on which action to take for each pure future, for every tariff. Each can earn 9 on a hit. On a miss one loses 4 and the other 12. On a fair mixture the expected gains are $5/2$ and $-3/2$. Storing only which action won discards the distinction.

`key_update` shows that the record can be updated after an action. When every state has a potentially profitable continuation, `stable_iff_sufficient` connects coverage by representatives and a stable [context table](../Rati/Condensation/ContextLearning.lean) containing the empty test to optimal buying. `width_bound` gives a memory lower bound without assuming the observed rows cover every state.

If individual goals have different values, the stronger `robust_iff` requires preserving every checked baseline proof and covering the bill. [The Mathlib block](LOGICAL_DECISIONS.md#a-natural-block-of-twelve-mathlib-statements) has an actual counterexample to deciding by counts alone. [Stopping](../Rati/Bridge/Stopping.lean) applies the stronger criterion to the short and full searches on each record, with an explicit budget for deciding.

### Which teacher can be removed?

**A weaker teacher.** [The observation theorem](LOGICAL_RECORDS.md#how-many-claims-must-be-observed-together) lets the teacher hide its full-support distribution and report exact small joint laws. For $17$ hypotheses, four observations might suffice and five always do. A finite rational feasibility problem now isolates the gap.

A teacher drawing noisy samples poses a separate question. Very rare rows can change feasibility while scarcely affecting the observed law. Bound the smallest row mass and specify a tolerated error before assigning a sample cost.

## C2. A small mathematical transfer test

Use all eight simple graphs on three named vertices as possible values of one hidden graph. Form expressions by complement, union and intersection with named edge masks. Ask about adjacency, connectivity and the effect of inserting an edge. Reveal individual edge facts later. Enumerate joint payoffs for an exact market and compare a learned table on deeper expressions and vertex permutations.

A concrete fork is whether graph isomorphism suffices as a record. Two one-edge graphs agree on connectivity. Adding the same named edge can connect one and leave the other disconnected. Restricting actions to permutation-invariant observations changes the required distinction. Derive the resulting quotient before scaling the graph size. This tests whether the allowed questions determine what counts as a concept.

## C3. A physical test and a thermodynamic question

Start with [archive calibration](SELF_CALIBRATION.md). For $n=2k+1$ let $X$ be an archive, $D$ a convention flip and $F$ the mask of physical changes. Observe $Y=X\oplus D\mathbf1\oplus F$. Exact recovery of $D$ with **at most** $k$ changes [requires injective storage](../Rati/Physics/CalibrationMemory.lean). With **exactly** $k$ changes, [one parity bit suffices](../Rati/Physics/CalibrationParity.lean).

**Proposed bridge.** Enumerate $n=3$ first. Require one quoting rule through $(M(X),Y)$ shared across feasible experiments. If identical inputs demand opposite settled answers, a common sequence of prices cannot converge to both. Use repeated unit trades in each known experiment to force convergence, or a spread when both claims are jointly listed and forced to share a price. Forbid experiment identifiers from leaking the lost archive. Test the rule with one allowed change, then exactly one.

**Conditional calculation.** Assume independent uniform $X,D$ and independent $F$ uniform on the allowed masks. In the at-most case $D\mathbf1\oplus F$ is uniform over all masks, so an injective memory has $H(M\mid Y)=n\ln2$. Retaining $D$ as well gives $H(M\mid Y,D)=\ln |{\cal F}|=(n-1)\ln2$. In the exact-count case the parity memory is determined by $(Y,D)$ and its latter conditional entropy is zero.

To interpret $k_BT H$ as an ideal reset work bound, specify a degenerate classical memory, isothermal bath, available side information and a reset protocol preserving that information. Account for the production and eventual erasure of $D$, scratch space and copies over the full cycle. The calculation alone predicts neither device heat nor energy per Lean proof.

A second physical test becomes useful if intervention choice matters. On a periodic Ising chain with zero field, the number of domain walls determines energy. Turning on a uniform field distinguishes all-up from all-down despite identical wall counts. Local flip costs also depend on the neighborhood. Test which additional observable restores predictive sufficiency before fitting a physical data set.

## D1. Receipts before reflection

Give a quote a claim identifier, exact public value and release date. Compare an authenticated past price, a claim paying the price on day $f(n)>n$ released on $f(n)+1$, and a forecast of the actual outcome. Keep raw, published and later values distinct. The [self-trust results](../Rati/LogicalInduction/UnconditionalSuite.lean) need a settlement equation. The [distillation identity](../Rati/LogicalInduction/CoTrainedLIA.lean) gives the Brier gain from imitating a later forecast when the sum of price revisions times later residuals is zero. Measure that cross term and log cases where later confidence increases and accuracy falls.

## D2. Build the stream

**[Constructed in Lean](LOGICAL_ENDOGENOUS.md).** The chosen maker, bank and proposer determine one stream recursively. The projections used at each decision agree with those of the completed stream. A strict comparison with the published quote determines a Boolean answer released later. The construction supplies a survivor even with overlapping finite delays. Uniformly interior thresholds admit summable tracking error under the proved policy hypotheses.

[The branching counterexample](LOGICAL_BRANCHING.md#does-the-adversary-need-hindsight) changes the rules of the game. A discontinuous same-day response chooses tomorrow's subinterval, and a causal trader compounds on the resulting path. A market maker's trader membership and timing conditions therefore matter to the conclusion.

## D3. Which solution does learning select?

[Reflective oracles](https://arxiv.org/abs/1508.04145) motivate a separate sequence of obligations. [The finite Lean development](../Rati/LogicalInduction/ReflectiveOracle.lean) supplies approximate rational fixed points under its assumptions. Its market-to-oracle result assumes Cauchy prices and vanishing tracking error. Establish these separately for an update rule.

Begin with contraction plus bounded error, then test $F(x)=1-x$, where exact iteration cycles away from ½ despite a unique fixed point. Damping by averaging with the previous iterate resolves that example. For $F(x)=x$ every point persists. [The truth-teller examples](../Rati/LogicalInduction/Structure.lean) likewise permit opposing self-fulfilling prices. Record existence, convergence, selection and sensitivity to initialization separately. Return to [the joint decision](LOGICAL_INDUCTION_TREE.md#j-when-to-rejoin) when changing the selected solution actually changes which evidence gets bought.
