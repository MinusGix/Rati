# What can a fast trader discover?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [SLT and sample complexity](LOGICAL_SLT.md) · [Computable traders](LOGICAL_TRADERS.md) · [Timing a sale](LOGICAL_SPEED.md) · [Lean criterion](../Rati/LogicalInduction/ForecastCriterion.lean) · [Learning partitions](LOGICAL_ROUTING.md)

Consider a market that opens a new envelope every evening. Claim $i$ pays the bit in envelope $i$. At the start of day $n$ the first $n$ bits are public and every continuation is still possible. Revealed claims trade at their payouts. Every unrevealed bit trades at one half. A trader may already hold thousands of claims due long after today.

**Which sequences make this a logical inductor against polynomial-time traders?** Exactly the ones on which no polynomial-time rational martingale grows without bound. This also characterizes sequences on which no efficient sequential predictor can gain an unbounded cumulative log-loss advantage over a fair coin.

All three tests refer to the same uniform bit-cost model. [`criterion`](../Rati/LogicalInduction/ForecastCriterion.lean) and `safe_iff_prediction` prove the equivalences in Lean. The statements quantify over one program at a time, running on every prefix. A different program chosen separately for each date could simply print the next bit.

## Why the whole portfolio reduces to a forecast

Let $H_n(i)$ be the net shares of claim $i$ after today's trades. Write

$$
q_i=H_i(i),\quad S_n=\sum_{i<n}q_i(x_i-1/2),\quad
L_n=\tfrac12\sum_{i\ge n}|H_n(i)|.
$$

The two extreme live profits today are exactly $S_n-L_n$ and $S_n+L_n$. Choose every unresolved bit against the sign of its net position, or every one in its favor. This uses the full set of plausible worlds and counts a gain even when tomorrow's evidence removes the world that supplied it.

If the trader never loses more than $B$, then $L_n\le B+S_n$. Its best funded live mark is at most $2(B+S_n)$. It can afford the bet $q_n$ on today's bit even after dropping all other open positions. These are [accounting identities and inequalities](../Rati/LogicalInduction/ForecastBook.lean), independent of any computational assumptions.

Now put $C=B+S_n$. With a little slack in $B$, the forecast for one is

$$
f(x_{<n})=\frac{C+q_n/2}{2C}.
$$

It lies in $[0,1]$ because both signs are affordable. On histories the trader never visits, clip the result to that interval. The [recovery theorem](../Rati/LogicalInduction/ForecastRecovery.lean) also covers zero capital. It only needs solvency at visited nodes and their two children. The rational constant $B$ may depend on the trader and the path. There is no algorithm here for inferring a valid bound from arbitrary source code.

In the other direction, start with one dollar. At each step multiply capital by twice the probability the predictor gave the observed bit. [One order](../Rati/LogicalInduction/ForecastOdds.lean) for $2C(2f-1)$ shares realizes both child values. In particular

$$
D_f(x_{<n})=2^n\prod_{i<n} f(x_i\mid x_{<i}).
$$

Here $f(0\mid w)=1-f(w)$ and $f(1\mid w)=f(w)$. Taking base-two logs gives $n$ minus the cumulative log loss in bits. Assigning zero probability to an observed bit wipes out this account. The market test uses an exact rational product. [The log-loss equivalence](../RatiSLT/InductionScore.lean) is also checked in Lean, in nats with an explicit guard against zero assigned probability.

[`growth_iff`](../Rati/LogicalInduction/ForecastGrowth.lean) allows **any** envelope $r(n)$. Every funded desk stays below a constant times $r(n)$ on all live worlds iff every such forecast stays below a constant times $r(n)$ on the realized prefixes. Constants can depend on the strategy. Both comparisons are at date $n$, even for an irregular envelope.

## Where the computation goes

The [program](../Rati/LogicalInduction/BitProgram.lean) and [clock](../Rati/LogicalInduction/BitEncoding.lean) are finite syntax. Data are bits, binary naturals, reduced rationals and finite trees. The history is supplied explicitly. A word of length $n$ has charge $2n+1$. An order is a list of binary claim identifiers and signed fractions. Repeated orders add. The quote of any claim is obtained by checking the public prefix.

* A fixed polynomial in input and output size pays for each instruction, including arithmetic, pairing, copying and list operations. Each call in a traversal and each loop transition is charged separately. A short loop can fail the time test by constructing huge intermediate values.
* [Rational width](../Rati/LogicalInduction/BitWidth.lean) grows at most additively under addition or multiplication. This controls the cost of replaying positions with unrelated denominators and of multiplying likelihood ratios.
* To recover $q_n$, run the desk on each prefix up to $n$ and sum the orders for claim $n$. To recover $S_n$, repeat this for earlier settlement dates. The direct [compiler](../Rati/LogicalInduction/ForecastComplexity.lean) uses quadratically many desk evaluations at most, plus polynomial work on their outputs. The reverse compiler evaluates the forecaster on the prefixes and prints one order. Polynomial time is preserved. The degree can increase.

The [tape simulation](../Rati/LogicalInduction/BitSimulation.lean) covers every finite binary control table, a tape unbounded in both directions, a framed input, a polynomial time limit and a constant multiplier per machine. A fixed fast decoder can inspect the entire final configuration. This gives one direction of comparison with conventional machines. The tariff is an explicit model. A reverse compilation to a particular Turing-machine formalism remains open.

## Why a single fast evaluator misses opportunities

[`separation`](../Rati/LogicalInduction/ForecastSeparation.lean) applies to **any** jointly polynomial-time family $F(e,w)$ of desks, including ones using the index as advice fixed throughout the run. There exists a path where every member fails to exploit and another fast rule predicts every bit correctly. The latter doubles capital every day.

The construction admits copies of desks $e\le k$ on day $k$ with proposed initial funding $k+1$. Convert each to a unit martingale, including its past performance, and weight it by $8^{-k}$. A unit martingale on the fair tree has capital at most $2^k$ then. Adding all $k+1$ entrants costs at most $2^{-k}$. Always take the child with the lower combined value. The [total stays below two](../Rati/LogicalInduction/ForecastDiagonal.lean). Every desk with a genuine loss bound has an adequately funded copy eventually. A polynomial number of weighted evaluations suffices on each input when the family has a common clock.

Two consequences separate the quantifiers.

1. [`tape_separation`](../Rati/LogicalInduction/ForecastHierarchy.lean) defeats all binary machines on any one polynomial clock with arbitrary constant multipliers and a common fast decoder. A polynomial-time rule in the metered language exploits the resulting path. This separates the *histories they can exploit*.
2. [`exists_safe`](../Rati/LogicalInduction/ForecastAvoidance.lean) applies the same path construction to a countable enumeration of all fast desks. This enumeration need not be fast. The proof gives existence without an efficient market maker.

## When the odds approach zero

For bets on the bit settling tonight, allow any fast conditional price $0<p(w)<1$. The exact test is whether a competing forecast has unbounded likelihood ratio on **either child** of the visited nodes. [`wagers_iff`](../Rati/LogicalInduction/ForecastCriterion.lean) proves this form. If both probabilities stay above a common positive constant, testing realized prefixes suffices.

Without the lower bound, [the counterexample](../examples/LogicalClock.lean) prices false at $4^{-(n+1)}$ while the outcome is always true. Every forecast has bounded realized likelihood ratio. Selling $2^n$ shares of true costs at most half a dollar in total on the surviving path. The mark on false is unbounded. Printing $2^n$ needs only $n+1$ binary digits.

The comparison is with the logical induction criterion of [Garrabrant et al.](https://arxiv.org/abs/1609.03543), resource-bounded martingales as in Lutz's *Dimension in Complexity Classes*, and the log-loss viewpoint in Hitchcock's *Fractal Dimension and Logarithmic Loss Unpredictability*. The binary disclosure model fixes a particularly simple information structure. Extending the reduction to correlated unresolved claims and pricing the cost of the market maker are separate questions.
