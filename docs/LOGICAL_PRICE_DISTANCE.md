# Can these prices come from one workload mixture?

**A corrected price can reverse a purchase even after every accounting check passes.** The same portfolio that detects the problem also quantifies the least change needed. This gives a practical test when the reasoner names the possible workloads, and a formal result about what a trader can force when the question changes every day.

## A test on two Mathlib ledgers

Take the prices in the [shared-fee example](LOGICAL_ACTIVATION.md#can-a-trader-detect-every-inconsistency-in-these-prices). The alternatives are to leave search alone, buy for signal 6 (Left), buy for 7 and 15 (Right), or buy for all three (Union). Each policy pays setup once per file that uses the lemma. Shared pays the fee that would be double-counted by adding the two separate gains. A plan's price is $1/2$ plus its net gain over Direct in raw heartbeats divided by $500{,}000$ times the number of files. Shared uses the same scale with zero offset.

Construct a candidate by taking Left and Shared from training, Right from validation and setting Union to balance the books. This is a deliberately mixed forecast, created after looking at development data. The two rows represent possible aggregate payoffs. Additional workloads can have different payoffs.

| Normalized price | Skip | Left | Right | Union | Shared |
| --- | ---: | ---: | ---: | ---: | ---: |
| Training, 103 files | 0.500000 | 0.476147 | 0.759314 | 0.762907 | 0.027446 |
| Validation, 17 files | 0.500000 | 0.422745 | 0.641192 | 0.605955 | 0.042018 |
| Mixed forecast | 0.500000 | 0.476147 | 0.641192 | **0.644784** | 0.027446 |
| Closest common mixture | 0.500000 | 0.439371 | **0.677968** | 0.654820 | 0.037481 |

All five prices lie between the corresponding observations. Both signs of the accounting test give exactly zero loss. Yet Left requires 100% training while Right requires 100% validation.

The least possible maximum change is **0.03677588**. Write $p = 46753341/150169442$, about 31.13%. Two independent checks certify this number.

1. Give weight $p$ to training and $1-p$ to validation. The largest absolute change is on Left and Right. Holding the error within that radius forces at least $p$ on training by Left and at most $p$ by Right. The nearest mixture is unique.
2. At the mixed quotes, sell $1-p$ units of Left and buy $p$ units of Right. The gross exposure is one. The profit is at least the claimed radius on **both** rows. A smaller maximum correction would leave positive guaranteed profit after the correction.

This changes a decision on a comparable scale. Union beats Right by 1.796 configured heartbeats per file in the forecast. Right beats Union by 11.574 after correction. [Lean](../examples/QuoteAudit.lean) checks the rational numbers, the switch, uniqueness, and exploitation on a constant stream of these quotes. Independent measurements of the same files gave radii 0.03677679 and 0.03676804, with the same switch both times. They test sensitivity to measurement on these files. A broader set of possible payoffs can lower the distance or remove the discrepancy entirely.

## Exactly how far outside?

For a nonempty finite table $A$ with one row per possible payoff and one column per claim, and rational prices $v$, define

$$
\delta(v) = \min_{w \in \Delta}\|v - A^\top w\|_\infty
          = \max_{\|h\|_1\le 1} \min_i h\cdot(v-A_i).
$$

A positive coefficient means selling. All variables can be rational and both bounds are attained. [`QuoteDistance.Witness`](../Rati/LogicalInduction/QuoteDistance.lean) consists of the two vectors, their common value and the inequalities proving optimality. Any feasible mixture bounds any portfolio by the sum of absolute positions times the worst quote error. For equality, apply [rational minimax](../Rati/Math/RationalMinimax.lean) to the signed single-coordinate trades. The difference of the two masses for each coordinate gives the position. These same finite-game results also yield [exact equilibria](../Rati/LogicalInduction/ExactInfra.lean) for finite rational infra-distributions with affine offsets, and the randomized minimax equality for dual Cartesian frames under full ignorance.

The [Python solver](../examples/quote_audit.py) computes the witnesses with fractions. The separate `check` routine needs only sums, inequalities and dimensions. It can validate a candidate from a different solver. The Lean example uses the same pilot ledgers as [the earlier accounting check](../examples/ActivationQuotes.lean). The general theorem does not depend on trusting the numerical optimizer.

## Can a trader know what to test in time?

The optimal portfolio can depend discontinuously on today's quote. The adaptive trader must choose the test **before** seeing that quote. Two approaches register a set of linear tests. A [third](#can-the-critic-compute-the-correction-as-it-trades) forms a portfolio by continuous updates.

* **One forecast.** Fix an estimate from the strict past and a witnessing portfolio at that estimate. Let $\varepsilon$ bound the largest error between the estimate and publication. Distance is 1-Lipschitz. The original portfolio can also lose at most $\varepsilon$ of profit. So its positive violation at publication is at least $(\delta(v)-2\varepsilon)_+$. The factor two is sharp. If the only possible payoff is $(0,1)$, estimate $(1/2,1/2)$ and publish $(0,0)$, a test selling the first claim was optimal and now sees no excess. The distance is one. See [`Sharp`](../examples/QuoteAudit.lean).
* **All relevant inequalities.** Fix a list of portfolios that works for every possible quote on this panel. Its largest positive violation is exactly $\delta(v)$. [`QuoteHull`](../Rati/LogicalInduction/QuoteHull.lean) eliminates the unknown mixture weights from signed cash and claim inequalities. A bound on the list length starts with $2k+2$ for $k$ claims and iterates $x\mapsto x+x^2$ once per listed row. The existence proof uses classical choice and can give a huge list. It establishes no polynomial running time.

A [batch trader](../Rati/LogicalInduction/AdaptiveBatch.lean) sums a finite list of trades each day. The claims, rows, tolerance and list may change with earlier prices. Only the continuous stakes depend on today's price. Let $\tau_n\ge0$ bound the distance of **each currently plausible payoff** to that day's hull along the published history. Rows may be hypothetical. Claims and world types can be infinite. Assume the plausible sets shrink and stay nonempty. Charge the square of each positive violation beyond tolerance. The aggregate is bounded by the trader's profit in every still plausible world. A violation moving between tests need never recur on a single test for that argument to work.

If this one trader does not exploit the market, there is a common finite bound on every prefix sum

$$
\sum_{n=0}^{N}(\delta_n-\tau_n)_+^2.
$$

This is [`AdaptiveHull.bounded`](../Rati/LogicalInduction/AdaptiveHull.lean). With [one forecast per day](../Rati/LogicalInduction/AdaptiveQuote.lean), replace $\tau_n$ by $\tau_n+2\varepsilon_n$. A uniformly bad forecast can make that second guarantee empty. No assumption on forecast quality enters the first result. Neither result constructs a fast protected market for all possible streams.

## What can the prover choose after publication?

An action scores a fixed cash term plus a linear combination of the panel prices with sum of absolute coefficients at most one. On each date choose any two such actions, even after reading the prices. Suppose $a$ scores at least as high as $b$. Under one common closest mixture for the entire panel, let $r$ be the score of $b$ minus the score of $a$. Each score moves by at most $\delta$, so $r\le 2\delta$. The factor two is attained by choosing the first coordinate at the tie in the example above, where the true second coordinate wins by one.

[`bounded_regret`](../Rati/LogicalInduction/AdaptiveHull.lean) gives a single bound on $\sum_{n\le N}(r_n-2\tau_n)_+^2$ for **every** such sequence of comparisons. It is at most four times the squared distance budget. The panel must still be fixed in advance. A consistent mixture can be the wrong mixture for deployment. This is a bound on regret relative to a common projection, with no claim about the next file. For a decision that must travel across different mixtures, see [the workload game](LOGICAL_ROBUSTNESS.md).

## Can the critic compute the correction as it trades?

**Yes, with one order per claim.** There is a third route between predicting a direction and listing all the tests. Fix the panel and number of updates before publication. Use today's quotes inside a continuous arithmetic expression for each stake. Assume the $k$ prices, $m$ rows and tolerance all have entries in $[0,1]$. The calculation starts afresh for each panel and uses only its data.

Start at $u_0=0$. Score row $i$ by $s_i=u_t\cdot A_i$, and give it raw weight $a_i=(1+s_i-\max_j s_j)_+$. At least one raw weight is one. Either of these rules produces a probability distribution.

* **Proportional** uses $a_i/\sum_j a_j$. The permitted reciprocal of $\max(1,\sum_j a_j)$ suffices.
* **Priority** assigns $\min(a_i,(1-\sum_{j<i}a_j)_+)$. Earlier rows get first use of the unit of mass. The row order is fixed in advance. No division by a function of the prices is needed.

Call the weighted payoff $z_t$. Clip each coordinate of $u_t$ to $[-1,1]$ and compute

$$
u_{t+1}=u_t+v-z_t-\tau\operatorname{clip}(u_t),\qquad
h_T=\frac{2}{T^2}\sum_{t<T}u_t,\qquad
\bar z_T=\frac1T\sum_{t<T}z_t .
$$

Sell $h_T$ and use $\bar z_T$ as the corrected prices. Both sums start **before** the first update. Each position has magnitude at most two. All prices in $\bar z_T$ use one common mixture. For **every** positive $T$ and payoff $y$ within uniform distance $\tau$ of the hull,

$$
(\delta(v)-\tau)_+^2
\le (\|v-\bar z_T\|_\infty-\tau)_+^2
\le \frac{\|u_T\|_2^2}{T^2}
\le h_T\cdot(v-y)+\frac{6k+2}{T}.
$$

The middle inequality follows by summing the updates. The clipping term can account for at most $\tau$ of the error in any coordinate. For the last inequality, every row used by an update is within one of the best score. Expanding the change in squared length at each step costs at most $4k$ for the squared update and $2k+2$ for comparison to $y$. [QuoteStep](../Rati/LogicalInduction/QuoteStep.lean), [QuoteEnergy](../Rati/LogicalInduction/QuoteEnergy.lean) and [QuoteAverage](../Rati/LogicalInduction/QuoteAverage.lean) prove these bounds.

On date $n$, starting at zero, choose $T=(6k+2)(n+1)(n+2)$. Then $(6k+2)/T=1/(n+1)-1/(n+2)$. **One unit of capital covers the sum of all errors.** The [adaptive critic](../Rati/LogicalInduction/AdaptiveDescent.lean) earns at least the accumulated squared excess corrections less one in every surviving world. Under the same survival and coverage conditions, non-exploitation by this critic bounds both the optimal and the computed corrections. [AdaptiveRepair](../Rati/LogicalInduction/AdaptiveRepair.lean) gives the post-publication regret bound for the returned prices as well. A small fixed step budget alone gives a daily error allowance that can add up without bound.

### What does this cost?

[QuoteCircuit](../Rati/LogicalInduction/QuoteCircuit.lean) builds legal features and runs the same arithmetic with shared intermediate vectors. Lean proves that both evaluations give the same orders. With sharing, per update the two matrix products cost $O(mk)$ arithmetic operations. The Lean program also sums the preceding raw weights separately for each row in priority mode, at $O(m^2)$ cost. The Python version tracks the remaining mass in one pass. Expanding the program as an expression tree can duplicate the earlier computation many times.

Even exact arithmetic on a tiny panel can dominate that count. [QuotePrecision](../Rati/LogicalInduction/QuotePrecision.lean) proves that if all inputs lie on a common $1/D$ grid, $D>0$, the priority state after $t$ steps has reduced denominators dividing $D^{2t}$. Portfolio denominators divide $T^2 D^{2(T-1)}$. Absolute reduced numerators are at most $2tD^{2t}$ and $2T^2D^{2(T-1)}$, respectively. [The integer implementation](../examples/quote_descent.py) uses this grid. These are bounds on represented numbers. They give no general polynomial-time construction of a logical inductor.

On the pilot, $D=875{,}500{,}000$. The table counts **bits in the reduced denominator of the Left position** at zero tolerance. The longer proportional entries were left uncomputed.

| Exact updates | 2 | 4 | 8 | 64 | 256 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Proportional | 32 | 203 | 3,579 | — | — |
| Training first | 1 | 151 | 387 | 3,664 | 14,883 |
| Validation first | 31 | 151 | 387 | 3,664 | 14,883 |

## Does the choice of error measure matter?

**It can change which lemma the prover buys.** On the pilot the unique minimum of maximum error puts **31.13%** of its weight on training. The unique minimum of summed squared errors puts **21.99%** there. The iterative critic targets the second set of prices at zero tolerance, even though its profit also controls the maximum error.

To see why, let $p$ be a feasible price vector with $(v-p)\cdot(A_i-p)\le0$ on every row. Expanding the square shows that every other mixture $z$ has squared error at least $\|v-p\|_2^2+\|z-p\|_2^2$. For either update rule at $\tau=0$,

$$
\|\bar z_T-p\|_2^2\le(k+2)/T .
$$

Apply the same energy argument to $u_t-t(v-p)$. Its increment $p-z_t$ has magnitude at most one per coordinate. The supporting inequality makes the subtracted direction harmless. [QuoteProjection](../Rati/LogicalInduction/QuoteProjection.lean) proves the rate and uniqueness in **price space** given such a certificate. Different mixtures can give the same prices.

| Correction on pilot | Weight on training | Largest price change | Right minus Union per file | With extra charge of 12.5 on Right |
| --- | ---: | ---: | ---: | ---: |
| Uniform error | 31.134% | 0.036776 | +11.574 | −0.926 |
| Squared error | 21.989% | 0.041660 | +13.349 | +0.849 |

The last two columns use configured heartbeats. One unit of price represents 500 per file. The surcharge is a **sensitivity test**, introduced after observing the two corrections. Both are coherent and both prefer Right at the original prices. A separate cost of 12.5 for handling the narrower plan makes the uniform correction prefer Union. Coherence alone cannot decide which correction to use.

### When does the choice settle?

For rows $A,B$, let $Q=\|A-B\|_2^2$ and let $\alpha=(v-B)\cdot(A-B)/Q$ be the least-squares weight on $A$. Suppose $0<Q\le1$, $0\le\alpha\le1$ and $\tau=0$. The averaged prediction has first-row weight at most

$$
\alpha+(1-\alpha)\frac{1-(1-Q)^T}{TQ}.
$$

[QuotePair](../Rati/LogicalInduction/QuotePair.lean) proves that this upper bound decreases with $T$ and that it is attained with first-row priority. The proof follows the difference of the two row scores. When at least $-1$, this difference plus one bounds the share allocated to the first row. Priority takes the full allowance until that row's score catches up.

On our pilot $Q=0.04165081$. Right's advantage declines with the training weight. [QuoteChoice](../examples/QuoteChoice.lean) uses exact fractions to prove both cutoffs for training listed first.

| Additional fee per file on Right | First $T$ at which both rules choose Right for every subsequent step | Same calculation on two remeasurements |
| --- | ---: | ---: |
| 0 | **8** | 8, 8 |
| 12.5 | **429** | 430, 432 |

For the pilot, training-first priority chooses Union on **every** earlier positive step. At zero fee the proportional rule and reversed priority already prefer Right after one step. Forecast correction, changing a decision and making money are distinct events. Exact priority iteration first earns strictly positive profit on both rows at step 105 in either order. Proportional iteration does so at step 3. [QuoteLearning](../examples/QuoteLearning.lean) also proves that either registered critic exploits a constant stream of the original mixed prices.

### Checks beyond exact iteration

At 65,536 steps use floating-point arithmetic to propose a portfolio and average weights. Convert their binary values to exact fractions and normalize the weights over the rationals. For a submitted portfolio $h$, check the floor $\min_i h\cdot(v-A_i)-\tau\|h\|_1$. It applies to any payoff within tolerance of the convex hull. Normalizing a profitable portfolio by its gross exposure gives a lower bound on $\delta$. The submitted mixture gives an upper bound.

| Pilot, training first in priority mode | Distance interval from the submission | Profit floor | Exact iteration reference $(\delta-\tau)_+^2-32/T$ |
| --- | --- | ---: | ---: |
| $\tau=0$ | [0.030661, 0.041644] | +0.002553 | +0.000864 |
| $\tau=0.01$ | [0.035764, 0.042169] | +0.001253 | +0.000229 |
| $\tau=0.05$ | [0.002386, 0.050063] | −0.000008 | −0.000488 |

Numbers are rounded for display. With tolerance 0.05 the original forecast is itself an allowed payoff. No portfolio can promise a strictly positive gain there. At zero tolerance both repetitions and all three modes return positive floors of 0.00255 at the final horizon, and prefer Right. The upper endpoints need not converge to the minimum uniform error.

[Receipt.sound](../Rati/LogicalInduction/QuoteReceipt.lean) proves the bounds from the submitted fractions. [The checker](../examples/QuoteCertificate.lean) accepted **135 snapshots** at nine horizons in 15 runs and rejected an inflated gain at step one. Each passed even the stronger inequality using the actual upper endpoint in place of $\delta$. This certifies those portfolios. It gives no bound on floating-point trajectory error.

## Run the test

From the patched repository root, the first four commands work without the archive. For the last command set `r` to the unpacked results directory.

```sh
lake build examples.QuoteChoice examples.QuoteCertificate
python3 -B examples/quote_audit.py
python3 -B examples/quote_study.py demo
python3 -B -m unittest examples.test_quote_audit examples.test_quote_descent
python3 -B examples/quote_study.py verify "$r"
```
