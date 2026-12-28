# What can six fair bits buy?

Give each reader a uniform integer from $0$ to $63$, drawn independently of each other and the two bits in [noisy parity](PARITY_MASKS.md). At flip probability $p=1/5$, use the following rule.

1. Announce **left** if the left bit is one and the left integer is below 5.
2. Otherwise announce **right** if the right bit is one and the right integer is below 6.
3. Otherwise announce **neither**. Each private record keeps the reader's full report.

The order matters when both tests pass. Six fair bits per reader implement the two random integers. [Lean checks all 20 search rounds](../Rati/Condensation/ParitySearchExample.lean) and proves

$$
\frac{21}{128}\le V(1/5)< W \le \frac{23}{128}<V_{\rm old}(1/5)
$$

in nats. Here $W$ is the actual cost of these records, $V$ is the [unrestricted minimum](PARITY_SOLUTION.md) and $V_{\rm old}$ is the better of AND and silence.

## Ask for any precision

Supply rational $0<p<1/2$ and **any positive integer** $N$. The [executable search](../Rati/Condensation/ParitySearchPlan.lean) returns four fields. `useGate` selects AND, `i` and `j` are integer cutoffs for the priority rule, and `tick` is a price quote in units of $1/(8N)$ nats. Set $N=2^k$ for a budget of $k$ independent fair bits per reader.

```lean
import Rati.Condensation.ParitySearch

open Rati.Condensation.NoisyParity.Masks.Priority.Search

#eval plan (1/5) 64
-- { useGate := false, i := 5, j := 6, tick := 90 }

#eval plan (1/5) 4096
-- { useGate := false, i := 367, j := 403, tick := 5707 }
```

Use `o.message` for the shared record and `o.lo` and `o.hi` for the quote's endpoints. Write $V_N$ for the best possible cost on those two uniform masks. For $d=$ `o.tick`, [`Search.guarantee`](../Rati/Condensation/ParitySearch.lean) proves

$$
\boxed{\quad
\frac{\max(0,d-6)}{8N}
\ \le\ V(p)\ \le\ V_N(p)\ \le\ W\ \le\ \frac{d+2}{8N}.
\quad}
$$

* The width is at most $1/N$ nats. Both minima allow all decodable records and arbitrary finite hidden randomness.
* For rational $p>p_\star$, [`uniform_strict`](../Rati/Condensation/ParitySearch.lean) proves $V(p)<V_N(p)$ at **every** finite $N$. This quantifies the [convergence with a persistent gap](PARITY_RATIONAL.md).
* This is an absolute error guarantee. A small $N$ can yield two zero cutoffs, hence silence. To decide when a uniform mask first gives **any** saving see [the size problem](PARITY_SIZE.md). The selected branch describes this finite prescription. To decide which branch is optimal with freely chosen laws use the [threshold comparison](PARITY_PEAK.md#arbitrary-precision).

The [example file](../examples/Condensation.lean) includes executable checks for the gate, silence and two positive marks. The $N=64$ computation above is also a theorem proved by kernel reduction. The universal guarantees are independent of these examples.

## Two equations for all noises

Let $B_p(x)$ and $A_p(x,y)$ be the singleton costs associated with the earlier and later marks. Let $J_p(x,y)$ be their joint cost. In terms of binary and ternary entropy,

$$
\begin{aligned}
A_p(x,y)&=\tfrac12[h(py)+(1-x)h((1-p)y)],\qquad B_p(x)=A_p(0,x),\\
z&=(1-(1-p)x)y/2,\\
J_p(x,y)&=\log 2-h(p)+A_p(x,y)+B_p(x)-H_3(x/2,z,1-x/2-z).
\end{aligned}
$$

Cap the joint cost at the agreement gate price, $C=\min\{h(p)/2,J_p(x,y)\}$. In the square $[0,1/6]^2$ there is exactly one solution of

$$
\boxed{B_p(x)=C,\qquad A_p(x,y)=C.}
$$

At the solution $(q,r)$, the common value is $V(p)$. Above the crossing this is the [equal-information pin](PARITY_PINNING.md). Below it the marks spend the gate budgets exactly, while AND itself supplies the optimal shared record. This distinction lets us use the same calculation on both sides without deciding equality at the crossing.

For any trial in the square put $D=\max\{|B-C|,|A-C|\}$. A single evaluation gives [two error bars](../Rati/Condensation/ParitySearchResidual.lean),

$$
\max(|x-q|,|y-r|)\le\tfrac{30}{11}D,\qquad
|C-V(p)|\le\tfrac{18}{11}D .
$$

The first constant comes from the difference $2/3-0.3$. Each discrepancy increases with slope at least $2/3$ in its own coordinate. The other coordinate changes it by at most $0.3$ per unit. In the second equation both $A$ and $C$ decrease as $x$ grows, so the larger individual bound suffices for the difference. The [joint estimate](../Rati/Condensation/ParitySearchJoint.lean) and [singleton estimates](../Rati/Condensation/ParitySearchSlopes.lean) include the boundary where entropy has no finite derivative.

## How to shrink the square

Start at $(1/12,1/12)$ with radius $e=1/12$. Use the signs of $B-C$ and $A-C$ at the center, each computed to absolute error at most $e/30$.

* If a measured difference is positive, move that coordinate down by $e/4$. Otherwise move it up by $e/4$.
* Make both moves from the original center and replace $e$ by $3e/4$.

For instance, a nonpositive first reading implies $x-q\le e/2$. If $x\ge q$, then $\tfrac23(x-q)\le 0.3e+e/30$. Otherwise the inequality already holds. The new interval $[x-e/2,x+e]$ therefore keeps $q$. [The same argument covers every sign pair](../Rati/Condensation/ParitySearchSquare.lean).

The computation reuses the [three rounded differences](../Rati/Condensation/ParitySearchReading.lean) from the Newton search for the peak. Starting with 12 binary places and adding one per round [suffices for both signs](../Rati/Condensation/ParitySearchError.lean). Five rounds gain just over two bits since $(3/4)^5<1/4$. For $N$ mask outcomes the [schedule](../Rati/Condensation/ParitySearchGrid.lean) uses $5\lfloor(\lfloor\log_2 N\rfloor+2)/2\rfloor$ rounds. The cost of the rational arithmetic within a round grows with precision.

Round both lower endpoints down to multiples of $1/N$. Each mark is now short by at most $7/(6N)$. For $x\le q$, $y\le r$, [the cheaper of these flags and AND](../Rati/Condensation/ParitySearchLoss.lean) costs at most

$$
V(p)+0.3[(q-x)+(r-y)].
$$

Rounding down avoids charging a large positive entropy derivative near zero. We compare the two actual prescriptions with [rounded logarithms](../Rati/Condensation/PrecisionLog.lean), then [round the quote](../Rati/Condensation/ParitySearchQuote.lean). This accounts for the asymmetric six ticks below and two above. The [record theorem](../Rati/Condensation/ParitySearchRecord.lean) also lets each reader replace the uniform integer by a suitably biased binary mask.

## Choose one mask before learning the noise

Both budget marks [increase strictly up to the crossing](../Rati/Condensation/ParitySearchRise.lean) and [decrease strictly afterward](PARITY_PEAK.md). The largest is $r_\star\approx0.147185985744097$. One common law therefore suffices for **all** computed prescriptions at resolution $N$. Each reader draws independently from that law. Only the marked subsets and gate switch need depend on $p$.

Take $m=\lfloor0.147186N\rfloor$. Leave $N-m$ units of mass idle. Split the remaining $m$ by taking its larger half, then the larger half of the remainder, until exhausted. Divide the weights by $N$. At $N=64$ this gives $(55,5,2,1,1)/64$. The four smaller weights realize every integer from 0 through 9, including the two cutoffs in the example.

The [grid construction](../Rati/Condensation/ParityReserve.lean) needs at most $k+1$ outcomes whenever $m<2^k$. For $t=m/N$ its entropy is at most $h(t)+2t\log 2$ nats. The geometric part uses [less than two bits](../Rati/Condensation/ParityGridEntropy.lean) when active. The result is [less than **0.897126 bits per reader**](../Rati/Condensation/ParitySearchReserve.lean), however fine the requested precision. This measures the entropy of the mask law. The number of fair bits needed to sample it exactly is a separate question.

There is a sharper existence statement at **all real** $0<p<1/2$. Round the true marks down, saving the search uncertainty. The best cost with the uniform masks is then less than $V(p)+0.6/N$. The [same bound](../Rati/Condensation/ParitySearchWindow.lean) holds with a common law chosen before $p$ whose entropy is below $h(r_\star)+2r_\star\log 2$. This last construction can use $m=\lfloor r_\star N\rfloor$. The rational algorithm above needs no exact real floor.

[The limiting common budget is sharp](PARITY_COMMON_MASK.md). Every smaller cap leaves a positive cost gap, already witnessed by a finite set of rational noises. At fixed resolution [the idle outcome and larger halves](../Rati/Condensation/ParityInitialOptimal.lean) minimize both entropy and size among laws supplying the entire initial grid. The [optimal weights for interval coverage](PARITY_COMMON_MASK.md#the-optimal-weights-at-finite-precision) also allow a prescribed shortfall.
