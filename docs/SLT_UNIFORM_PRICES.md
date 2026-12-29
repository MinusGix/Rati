# How fast can the price of a wrong prediction rise?

With one new person per period, two signs from that person, and
discount mismatch $(i+1)^{-1/8}$, consider the price $c_n=n^\delta$
for $\delta>0$. Keep all past records. The fraction of the original
decision risk left after learning is of order

$$
\min\{1,n^{\delta-1/4}\}.
$$

For example, at price $n^{1/8}$ the fraction shrinks like
$n^{-1/8}$. At price $n^{1/4}$ a positive fraction persists.
The population mean and second moment can both be learned in
this design. The increasing cost makes their precision matter.
The [limits of the value of data](SLT_VALUE_LIMITS.md) distinguish
the boundary, where a positive fraction is still saved, from
faster price growth, where the fraction saved tends to zero.

## One formula for all positive prices

Choose a sign for a new signal $x\in[-1,1]$. The losses for
$+1$ and $-1$ are $c(x-1)^2$ and $(x+1)^2$. Let $R_n(c)$
be the supremum over priors of the expected regret of the Bayes
decision after $n$ independent panels. The prior can change
with the horizon. The [no-data risk](SLT_RELATIVE.md) is
$R_0(c)=4c/(1+c)$.

Take the [power-law design](SLT_MOMENT_RATES.md) with mismatch
magnitude $(i+1)^{-\alpha}$, $\alpha>0$, and a nondecreasing
number of new people of order $(i+1)^\beta$ for $\beta\ge0$.
Each person gives at least two signs, with a common upper bound
on the number. For $k=1,2$ put $\gamma_k=1+\beta-2\alpha k$.

| Information growth | Moment error $T_{k,n}$ |
| --- | --- |
| $\gamma_k>0$ | $n^{-\gamma_k/2}$ |
| $\gamma_k=0$ | $1/\sqrt{\log n}$ |
| $\gamma_k<0$ | $1$ |

For **any** eventually positive price sequence, the
[relative and absolute rates](../RatiSLTExamples/PowerPrices.lean)
satisfy

$$
\frac{R_n(c_n)}{R_0(c_n)}\asymp
\min\left\{1,\ T_{1,n}+\frac{|c_n-c_n^{-1}|}{4} T_{2,n}\right\}.
$$

Multiply by $R_0(c_n)$ for absolute regret. This distinction
matters for prices going to zero, when even the no-data risk
vanishes. The constants are uniform in the price. No monotonicity,
upper bound or fixed positive lower bound on prices is needed.

### When does the fraction vanish?

Exactly when $2\alpha\le1+\beta$ and
$|c_n-c_n^{-1}|T_{2,n}\to0$. At prices tending to one, the first
condition suffices. At prices tending to infinity the entire
test reduces to $c_nT_{2,n}\to0$. At prices tending to zero
it reduces to $T_{2,n}/c_n\to0$.

These [strict inequalities](../RatiSLTExamples/PriceExponent.lean)
include the cost of growing the price as well as the decay in
the observable mismatch.

| Price, with $\delta>0$ | Necessary and sufficient for vanishing relative regret |
| --- | --- |
| $n^\delta$ | $4\alpha+2\delta<1+\beta$ |
| $(\log n)^\delta$ when $4\alpha=1+\beta$ | $\delta<1/2$ |

The same tests hold for the reciprocals by the formula above.
With [one sign per person](SLT_RELATIVE.md#one-sign-from-each-person)
the second moment is hidden, so no diverging price works.

## Design assumptions behind the formula

Use the finite-horizon scales $\tau_{k,n}=(1+B_{k,n})^{-1/2}$ from
the [order budget](SLT_MOMENT_RATES.md#what-the-information-budget-can-guarantee).
[UniformPrices](../RatiSLTExamples/UniformPrices.lean) proves
two separate comparisons with the formula using $\tau$ in place of
$T$. Both hold for every horizon and every $c>0$.

* The lower bound requires only bounded $I_i=m_i d_i^2$, the signal
  strength of one person's record. The lengths $m_i$ can grow.
* The upper bound requires $\omega_n(M_k)\le C_k\tau_{k,n}$ for
  $k=1,2$. The [finite-panel modulus](SLT_PANEL_RATES.md) measures
  the uncertainty in each moment. Power-law designs meet these
  bounds. Some [irregular designs](SLT_MATCHED_PANELS.md) do not.

For the upper bound compare payoff gaps and also allow ignoring
the data. Near equality the [two-moment lower bound](SLT_PREDICTION_RATES.md)
already suffices. For more extreme prices the usual gap modulus can
be far larger than the initial risk. A different pair is needed.

## A rare group can reverse the decision

Let $s=3|c-1|/(4(1+c)-|c-1|)$ and $w=1-s$. Put mass $s$ on the
same endpoint in both populations, at $+1$ if $c\ge1$ and $-1$
otherwise. For the remaining mass $w$, use an equal mixture of the
two endpoints in one population and zero in the other. The two
populations agree on all odd moments. Their payoff gaps have
[opposite signs](../RatiSLTExamples/PredictionFloor.lean) and
magnitude $|c-1|w/2$. Outside $[1/2,2]$ this is comparable to the
entire no-data risk.

Two laws mixed with a [common component](../Rati/Learning/SharedComponent.lean)
have triangular discrimination at most $w$ times the original.
When that component is positive on every record, we can also
bound discrimination by $w^2/(2s)$ times the squared distance
between densities relative to the common component.
A [binomial expansion](../RatiSLT/ReferenceBound.lean) around the
endpoint shows how moment matching improves this second bound
for weak signals.

Combining the two bounds gives the following
[total discrimination bound](../RatiSLT/RareBudget.lean) up
to a universal constant, even without bounded $I_i$.

$$
D_n \lesssim w^2\sum_{i<n,\,m_i\ge2}
 N_i\min\{w^{-1},e^{5 I_i}\}\min\{1,I_i\}^2 .
$$

For bounded $I_i$ this is at most a constant times $w^2 B_{2,n}$.
[Moving the two populations toward their midpoint](../RatiSLT/RareMargin.lean)
reduces discrimination quadratically and the stakes linearly.
The [balanced margin](SLT_BALANCED_MARGIN.md) then gives regret
at least a constant times
$\min\{R_0(c),|c-1|\tau_{2,n}\}$ for extreme prices.
[The full comparison](../RatiSLTExamples/RarePrediction.lean)
retains the uncapped record strengths when they are unbounded.
