# Singular learning, search work and logical induction

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Computational criterion](LOGICAL_COMPLEXITY.md) · [Decision-relevant SLT](SLT_DECISIONS.md) · [Product example](../RatiSLTExamples/InductionProduct.lean) · [Learning partitions](LOGICAL_ROUTING.md)

How can the same learning problem be easy to exploit, hard to sample and worth splitting into concepts? Start with a succession of claims that turn out true. Both outcomes are live on the day of each trade. All previous outcomes have already been disclosed. In this chapter the trader can buy or sell the **next** claim.

Let $K\ge 0$ be a measurable loss on a region $S$ with finite prior mass. Write

$$
Z(s)=\int_S e^{-sK(w)}\,d\mu(w).
$$

The SLT volume law says the prior mass with $K\le\varepsilon$ has order $\varepsilon^\lambda |\log\varepsilon|^{m-1}$. It allows singular sets of optimal parameters. The population calculations below use deterministic Gibbs weights. Empirical free energies give a separate pathwise criterion.

## Empirical prices on a single stream

Observe the first $n$ iid draws and set $d_n$ to a posterior basin probability or posterior mean cost. A cost in $[0,1]$ gives a probability price. [Disclosure.quotes](../RatiSLT/Phase/Exchangeability.lean) prices every outstanding claim at $1-d_n$ and every disclosed claim at one. All entries use just the observed prefix. The first criterion allows orders in the next claim. The iid data set prices, while the disclosure process determines payouts.

For each nonnegative discount path, `Disclosure.criterion_iff` proves that `IsLogicalInductorStream` holds for the efficient next-claim traders with a uniform bound on short positions exactly when $\sum_n d_n<\infty$. The same series test decides whether any funded trader, even with advance knowledge, can earn unbounded **settled** profit. One share each day witnesses divergence. [`Dated.sharp_iff`](../RatiSLT/Disclosure/Schedule.lean) extends the sharp quote criterion to all portfolios with uniformly bounded outstanding net short exposure.

[Empirical settlement](SLT.md#13-from-empirical-posterior-risk-to-a-market-test) proves when this happens almost surely on the same growing data stream. A nonsummable lower order in probability already suffices for divergence. A summable upper order in probability can fail even for symmetric prices converging on every path. The finite-alphabet theorem controls the whole empirical process to obtain the converse under explicit conditions on the references and critical moments.

[Recurrence on one stream](SLT.md#15-which-phases-return-on-a-single-stream) shows why even a genuine empirical Bayes discount can violate the converse without the vertex hypothesis. In `Excursion.hidden_market` the discount has order $n^{-k}$ in probability for any chosen integer $k>1$. A third singular basin, invisible in probability at fixed dates, repeatedly regains almost all the posterior mass. On almost every path the discount returns near one for arbitrarily long intervals, and the same efficient one-share order earns unbounded settled profit.

The [normal-crossing experiments](../RatiSLTExamples/EmpiricalMarket.lean) separate three questions. Which basin makes the prediction? Can a trader keep accumulating gains? Where is the remaining expected cost incurred? Each can change at a different inverse temperature.

[Sublevel budgets](SLT.md#16-which-observables-admit-a-finite-budget) give a test even when a cost has no learning coefficient. At effective sample size comparable to $n^r$, $0<r<1$, choose a minimum-loss basin by smallest learning coefficient and then largest multiplicity. Inspect each tied-loss basin at precisions $e^{-k}$. Charge its cost-weighted sublevel mass at $e^{(\lambda+1/r)k} k^{1-m}$ using the winner's exponents. All these bills must stay bounded, and together they suffice. Through $r=1/2$ the references may disagree. At the endpoint [the maximal comparison](../RatiSLT/Disclosure/Critical.lean) uses one probability-one event for each family and cost, uniform over positive prior weights and schedules. At larger sublinear powers this test assumes the tied references agree almost surely. For continuous squared costs the accepted observables form ideals.

## Portfolios and settlement policy

[Trading across disclosure dates](SLT.md#17-trading-across-disclosure-dates) classifies the full bid-ask logical-inductor criterion for arbitrary finite portfolios. Once closed quotes straddle the known payout, buyers require one summable sequence that covers all ask discounts across their holding periods. Sellers require a uniform gap between open bids and one. The two tests together suffice for all portfolios.

If an empirical discount applies at issue, delaying settlement can prevent trading gains exactly when the discount tends to zero and the bid reserve stays positive uniformly at late dates. For a prescribed schedule with $e^{xk} k^{-y}$ reviews up to constant factors per block $e^k\le n^r<e^{k+1}$, replace the shifts $(1/r,0)$ in the daily sublevel bill by $(x,y)$. All wider interval markets inherit safety by [InfraLI](../Rati/LogicalInduction/InfraLI.lean). In particular, a vanishing but nonsummable discount can pass a batched test. A recurrent positive posterior share fails for every delay, even for buyers only.

## When the price predicts an actual observation

Suppose the data always show success and a candidate $w$ assigns success probability $e^{-K(w)}$. The Bayesian price at date $n$ is $p_n=Z(n+1)/Z(n)$. Set $d_n=1-p_n$. This is exactly the [posterior mean failure probability](../RatiSLT/InductionPosterior.lean).

| Quantity at horizon $n$ | Result |
| --- | --- |
| Largest surviving capital from one dollar of risk | $Z(0)/Z(n)$, attained simultaneously for all $n$ by reinvesting |
| Optimal expected draw budget for the likelihood test below | Exactly $Z(0)/Z(n)$, of order $n^\lambda(\log n)^{1-m}$ |
| Cumulative profit from buying one share per day | $\lambda\log n-(m-1)\log\log n+O(1)$ |
| Log of optimal capital minus that fixed-share profit | Converges to a finite nonnegative constant |
| Unbounded settled profit | Possible exactly when the prior gives zero mass to $\{K=0\}$ |

To see the capital bound, let $C_n$ be opening capital. Buying $q_n$ shares leaves $C_{n+1}=C_n+q_n d_n$ on success. The alternative live mark is $C_{n+1}-q_n$, so solvency forces $p_n C_{n+1}\le C_n$. Multiply these inequalities. [`Evidence.optimum`](../RatiSLT/InductionEvidence.lean) proves the sharp bound for signed real quantities. Exact reinvestment may require knowing real prices. The one-share strategy has no such requirement.

A dilation estimate for $Z$ gives $d_n=O(1/n)$. The [gap](../RatiSLT/InductionLogWealth.lean) is the sum of $-\log(1-d_i)-d_i$, eventually bounded termwise by $2d_i^2$. This transfers the free energy expansion to the profit of a price-blind trader. With a leading volume constant $c>0$, [`Volume.centered`](../RatiSLT/InductionOptimum.lean) gives the limit of the centered profit,

$$
\log Z(0)-\log\!\big(c\,\Gamma(\lambda+1)\big)
-\sum_{i\ge0}\big[-\log(1-d_i)-d_i\big].
$$

The last term depends on the whole history. The two exponents alone do not determine it.

## A phase boundary for other questions

Replace the failure probability by a measurable cost $g\ge 0$ of finite prior integral. At trade $n$ let the information scale be $n^r$, for $r>0$. Price the claim at one minus the Gibbs mean $d_n$ of $g$. Taking $g\le 1$ ensures a probability price. The profit proofs also allow larger nonnegative discounts.

Write $(\lambda_g,m_g)$ for the volume exponents of the *same loss* with prior $g\,d\mu$. Then

$$
d_n=\Theta\!\left(n^{-r(\lambda_g-\lambda)}(\log n)^{m_g-m}\right).
$$

[`Volume.threshold`](../RatiSLT/InductionThreshold.lean) gives the following exact criterion for unbounded **settled** gains.

$$
r(\lambda_g-\lambda)<1
\quad\text{or}\quad
r(\lambda_g-\lambda)=1\ \text{and}\ m_g-m\ge-1.
$$

If this holds, buying one share every day suffices. Otherwise even a trader with unlimited computation and advance knowledge cannot have both a common loss floor and unbounded settled gains. The proof combines a [series criterion](../RatiSLT/InductionSettlement.lean), the [weighted volume law](../RatiSLT/Decision.lean) and a [condensation argument](../RatiSLT/InductionSeries.lean) at the logarithmic boundary. For $g=K^a$ with $0\le K\le1$, $a\ge0$ and $\lambda>0$, the test reduces to **$ra\le1$**.

### Why a logical exploit can still exist

Bounding the number of shares sold short makes the live and settled tests equivalent. With unbounded short sales, [one polynomial-time rule](../Rati/LogicalInduction/ForecastCalendar.lean) exploits on **both sides** of the phase boundary. Buy one share on ordinary days. On day $k^3$, sell $k$ shares instead.

The block before a sale contains quadratically many purchases. For all large blocks each purchase earns at least a constant fraction of the sale-day discount. The [Gibbs comparison](../RatiSLT/InductionGibbs.lean) uses monotonicity of the unnormalized cost integral and the ordinary volume law for the denominator. It needs no weighted volume law. These purchases [cover the short loss](../RatiSLT/InductionBlocks.lean) on the surviving path. The still-possible false outcome would add $k$ to that balance. This is an exploit under the all-live-worlds definition even when all the large marks disappear the following morning.

## The query model

At fixed horizon $n$, draw a fresh candidate from the prior conditioned on $S$. Accept it with probability $e^{-nK(w)}$. The marginal chance of success is $Z(n)/Z(0)$. Each attempt costs one query. We measure the expected budget needed to make failure arbitrarily unlikely using finite plans. The requested success probability can approach one while the bound on expected work stays fixed.

In [the general search problem](../RatiSLT/InductionSearch.lean), a plan can stop, randomize or choose a different source after failure. If every available source has conditional success probability $p_i$ and expected charge $c_i$ satisfying $C p_i\le c_i$, then $C$ times the plan's success probability is at most its expected work. Repeatedly querying an attaining source matches this lower bound in the high-confidence limit. [`Evidence.exchange`](../RatiSLT/InductionQuery.lean) equates that optimal threshold with the market capital above.

The complexity statement concerns access to these sources. It does not charge for evaluating $K$ or generating continuous random parameters. Knowing the geometry can permit a much better proposal.

## Which concepts pay for themselves?

Restrict the candidate source to a measurable region $A\subseteq S$ of positive mass. Let $\alpha$ be its prior share and $\beta_n$ its posterior share. For a unit-cost sampler inside $A$, the [exact query threshold](../RatiSLT/InductionConcept.lean) is

$$T_A(n)=T(n)\frac{\alpha}{\beta_n},\qquad T(n)=Z(0)/Z(n).$$

* The concept improves work per use exactly when $\beta_n>\alpha$. A setup cost $c$ pays across $k$ uses exactly when $c\beta_n<kT(n)(\beta_n-\alpha)$.
* With only rejection from the original prior, getting a member costs $1/\alpha$ expected draws. The resulting cost per success is $T(n)/\beta_n\ge T(n)$. [`rejection_iff`](../RatiSLT/InductionReuse.lean) covers adaptive switching among arbitrary concepts, with access to the whole prior retained.
* A fixed finite library of directly sampled positive-mass concepts improves the rate by at most a constant factor. For a changing library, [`speedup_iff`](../RatiSLT/InductionReuse.lean) gives an exact test for total relative cost going to zero. Both $\alpha_n/\beta_n$ and the amortized setup cost divided by $T(n)$ must tend to zero.
* The moving regions $K\le1/n$ have [bounded local effort](../RatiSLT/InductionRegion.lean), at most $e$ eventually. With zero optimum mass this can change the order of the search cost. Designing a cheap conditional sampler remains a separate problem.

The goal here is to produce an accepted candidate. Conditioning changes its law. A system that must reproduce the original posterior needs additional coverage and correction guarantees.

## A singular family in Lean

In the [product coin](../RatiSLTExamples/ProductCoin.lean) on $[-1,1]^{d+1}$, $K(w)=(\prod_i w_i)^2$. The learning coefficient is $1/2$ and the multiplicity is $d+1$. [The application](../RatiSLTExamples/InductionProduct.lean) proves the one-share profit rate $\tfrac12\log n-d\log\log n+O(1)$ and query threshold $\Theta(\sqrt n/(\log n)^d)$. Dividing the first coordinate by $n+1$ puts every proposed candidate in the cube at loss at most $1/n$ for positive $n$. This change of proposal exploits geometric information about the model.

## A second link to binary evidence

[`ae_safe`](../RatiSLT/InductionTypical.lean) shows that independent fair observations almost surely give a path safe against **all** efficient portfolios. It uses convergence of [coherent likelihood ratios](../RatiSLT/BinaryEvidence.lean). [`safe_iff_score`](../RatiSLT/InductionScore.lean) equates pathwise safety with absence of an efficient unbounded saving in cumulative log loss, including the case of zero assigned probability.

Build `RatiSLTExamples.InductionAudit` to check the declarations behind this chapter. The computational market on rational data lives in `Rati.LogicalTheory`. The measure and asymptotic results live in `RatiSLT`.
