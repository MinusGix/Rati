# How much of a price does a causal critic need to see?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Binary evidence](LOGICAL_BRANCHING.md) · [Lean examples](../examples/BranchPrecision.lean)

Suppose the price is a little below the midpoint. The trader buys. Tomorrow's evidence rules out the lower part of the interval. If the displayed number was inaccurate, the true transaction price might have been higher, and the bet might still lose. **How many days must the trader wait?**

## Who sees what?

Work in an Archimedean ordered field, with a floor operation for the rounding results. Start at $c_0=r_0=1/2$. The plausible payoffs are $[c_i-r_i,c_i+r_i]$. After trading, a bit moves the midpoint by $\pm r_i/2$ and divides the radius by four. The true price $p_i$ is used for settlement. The trader and the rule choosing the next bit see a common display $s_i$ through today. They can reconstruct the evidence they have generated. Neither sees future displays or a second, exact price tape.

A [forced exploit](../Rati/LogicalInduction/BranchDisplay.lean) uses **one** such pair for all display and price sequences satisfying the stated observation rule. The loss floor must hold at every date in every remaining world, including while a bet is open. Every online display rule on public bit prefixes and every causal response give a unique play (`play`). There is no complexity or continuity restriction here.

## A known error bound

Let $|s_i-p_i|\le\delta r_i$ with $\delta\ge 0$. A single order placed now can be guaranteed to make a strictly positive profit by date $i+L$ exactly when

$$
\delta < m_L=\frac23-\frac53\,4^{-L}.
$$

[The deadline theorem](../Rati/LogicalInduction/BranchDelay.lean) uses the initial interval for the converse. Move in the same direction for $L$ steps. The center travels at most $\frac23 r_i(1-4^{-L})$. The near endpoint is another $4^{-L}r_i$ behind it. Showing the current center and charging the least favorable allowed price proves necessity. A single stake of magnitude $1/r_i$ against the displayed half achieves the bound.

| Deadline | Maximum error as a fraction of the original width, strict |
| --- | --- |
| One day | $1/8$ |
| Two days | $9/32$ |
| Three days | $41/128$ |
| Any finite wait allowed | $1/3$ |

Repeat with one new trade every $L$ days. The [profit floor](../Rati/LogicalInduction/BranchPrecision.lean) at date $n$ is $\lfloor n/L\rfloor(m_L-\delta)-(1+\delta)$. The last term pays for the open position. Thus **strictly less than a third of the width** suffices. At equality an online display can always show the center. Along the induced path, quoting the center at date $2i+1$ for the day-$i$ transaction is safe and lies within the tolerance. This is a compatible price sequence constructed with hindsight. It need not be a common online pricing rule across histories.

## Irregular accuracy

Fix the whole nonnegative error schedule $\delta_i$ before play. Define $g_i=\max(0,2/3-\delta_i)$. A selection of dates is [separated](../Rati/LogicalInduction/BranchWindows.lean) when for each successive pair $i<j$ in it,

$$
\frac13\,4^{-(j-i)} < g_i.
$$

[`forcesAt_iff`](../Rati/LogicalInduction/BranchResolution.lean) gives the exact test. A causal pair forces exploitation **if and only if some separated selection has unbounded partial sums of $g_i$**. The proof handles the two quantifier orders explicitly.

* If the sum is unbounded, [take every third selected date](../Rati/LogicalInduction/BranchThinning.lean), choosing a residue class with unbounded total. Two extra steps cut the remaining width by at least sixteen. The [scheduled trader](../Rati/LogicalInduction/BranchScheduled.lean) earns at least $g_i/2$ by the next trade and risks at most $5/3$ while waiting. One date works for each profit target simultaneously across all compatible tapes and worlds.
* Otherwise a **single online display** has a safe completion along every history. Bias today's midpoint by $g_i r_i$ toward the previous bit. [Clip the ideal price](../Rati/LogicalInduction/BranchMask.lean) just enough to fit the allowed error. For gaps below $1/3$, a correction requires a switch. Any later switch puts at least one bit back in the original displayed direction. The resulting [distance estimate](../Rati/LogicalInduction/BranchMaskCost.lean) makes the small-gap corrections a separated set. Large-gap dates form a second separated set. Bound the two totals separately. Each correction costs at most $g_i$ in width units, so [stability](LOGICAL_STABILITY.md) preserves safety.

Thus there is no intermediate case in which one response forces unsafe prices but a trader would need hindsight to profit on every play. `causal_iff` allows the response to change when replacing the trader.

**Why the spacing matters.** In [a rational example](../Rati/LogicalInduction/BranchSparse.lean), block $k$ lasts $4^{2^k}$ days, each with gap $1/(3\cdot4^{2^k})$. Every block adds $1/3$ to the raw total. Every date beats the constant cutoff. Yet any separated selection has total at most $2/3$ over all blocks. The advantage shrinks so fast that the required wait absorbs it.

## What if the meter rounds?

A specified rounding rule gives different information from a worst-case error bound. Measure prices with $k_i$ binary fractional bits, without overflow. For $i>0$, $4^i c_i$ is an odd integer. The midpoint can be a boundary between cells at one precision and the center of a cell at the next.

| Meter | Informative dates | Criterion for one causal pair to win |
| --- | --- | --- |
| Round down | $k_i\ge 2i$ | Infinitely many informative dates |
| Round to nearest, ties up | $k_i=2i-1$ or $k_i>2i$ | Infinitely many informative dates |

At $i=1$ the left child is centered at $1/4$. With nearest rounding, one bit puts a boundary at $1/4$. Two bits center a cell there and give the same answer on every ideal quote. Three bits bound error by half the radius. In particular, the schedules $2i-1$, $2i$, $2i+1$ give **win, hide, win** on the same evidence family.

[`down_iff` and `nearest_iff`](../Rati/LogicalInduction/BranchMeter.lean) combine the [grid arithmetic](../Rati/LogicalInduction/BranchGrid.lean) with two general arguments. Arbitrarily late displays with a reliable midpoint comparison permit [trading on a subsequence](../Rati/LogicalInduction/BranchReadingWin.lean). A below-midpoint signal need only imply $p_i\le c_i+r_i/2$, and the other signal $p_i\ge c_i-r_i/2$. This does not bound the absolute rounding error. If all sufficiently late reports agree throughout the central two thirds, the [midpoint tape hides a safe market](../Rati/LogicalInduction/BranchReadingBlind.lean). These results concern observations of prices, with no polynomial bound on generating the price or computing the response.
