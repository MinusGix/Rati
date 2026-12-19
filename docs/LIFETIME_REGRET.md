# How much is lost over a lifetime of choices?

Imagine an experience whose first use is especially valuable. Buying it changes how much you want another. Refusing it leaves you where you were. Does forgetting how many uses you have had matter forever?

**For a depleting supply, the relevant quantity can be all the extra value left, summed over uses.** An agent can forget the exact count and lose at most that amount over its entire remaining life. If the supply replenishes, it may have to pay for the same mistake again.

## Which regret?

The [previous model](APPROXIMATE_MEMORY.md) charges for missing the best immediate action at each history the agent actually visits. Consider one valuable use worth 1 and a recurring price of $1/2$. Always declining misses an immediate gain of $1/2$ every round. Yet any alternative can collect that gain only once. After a thousand offers these benchmarks charge 500 and $1/2$ respectively.

Here we fix a common evaluation of outcomes and run **two histories**. Both receive the same external offers. Each action changes only its own world's next state. We ask for a single bound $B$ such that at every finite horizon and on every offer sequence,

$$
\text{alternative's total payoff} - \text{controller's total payoff} \le B
$$

for every alternative action sequence. This includes the best sequence in hindsight. A positive gap can shrink when the controller catches up. The bound must hold even if we stop before that happens. We never subtract infinite totals.

The controller sees the current offer and its finite register. The deterministic update can depend on its own action since it can recompute that action. It has no free clock, reward feedback, future prices, horizon or direct access to the true state. The model charges for persistent memory and allows arbitrary computations on current inputs.

## A general criterion for changing preferences

Let $s$ comprise both true world states and the register. An event $e$ specifies the offer and the alternative action. Write $F(s,e)$ for the next configuration and $g(s,e)$ for the alternative's payoff advantage this round. Both worlds can encode arbitrarily long histories, including how earlier decisions changed what matters now.

An $m$-state controller with budget $B$ exists exactly when we can choose its action and update rules and a **nonnegative potential** $V$ on the reachable configurations satisfying

$$
V(s_0)\le B,\qquad
g(s,e)+V(F(s,e))\le V(s)
$$

for every event. The potential can depend on both hidden worlds. It is a proof about the controller and supplies no information to it.

Summing the inequalities cancels the intermediate potentials. Conversely, use the supremum of all future finite-prefix advantages starting at each reachable configuration. Stopping immediately guarantees nonnegativity. Any fixed path to that configuration gives a finite upper bound on the remaining advantage. Prepending one event gives the inequality. This proves necessity even when the supremum is never attained.

[LifetimeRegret.lean](../Rati/Bridge/LifetimeRegret.lean) proves `Process.bounded_iff`. Sufficiency uses an ordered additive group. Necessity here also assumes conditional completeness for taking suprema. An invariant closed under events can replace the reachable set. The result gives a local proof obligation, which can still involve infinitely many true states.

## A sharp criterion for consumption

After $i$ purchases the next use is worth $L+r(i)$. Its quoted price is $L+p$, so the gain from taking it is $r(i)-p$. Skipping pays zero. Only purchases advance the count. Assume $r(i)\ge 0$ and $r(i)\to 0$. The baseline $L$ can stay valuable forever.

| Offers and choices | When does a uniform finite bound exist? |
|---|---|
| Arbitrary prices, finite register | Exactly when $\sum_i r(i)<\infty$. One state then suffices for some bound. |
| One fixed positive relative price per lifetime, $m$ states, nonincreasing $r$ | The optimal bound is $\sum_{i=m-1}^{\infty}r(i)$. A divergent tail rules out every finite bound. |
| Arbitrarily many fresh supplies, a new fixed positive relative price allowed each time, $m$ states, nonincreasing $r$ | Exactly when $r(m-1)=0$. |

The controller must handle all prices in the specified family, including arbitrarily small positive $p$. The second row gives the **size** of the optimal bound. It also lower-bounds the first row, where future prices can change.

### Why even a fixed price can defeat finite memory

Fix any $p>0$. Buying indefinitely eventually loses at least $p/2$ per purchase, so a controller with bounded regret against always declining must eventually stop buying. With constant input, any purchase inside a repeated cycle would recur forever. An $m$-state controller can therefore buy at most $m-1$ times, including when it inserts long pauses.

Now let the alternative buy $t$ times. The controller earns at most the first $m-1$ bonuses, while the alternative earns the first $t$ bonuses less $tp$. Choose $p$ arbitrarily small for each $t$. Thus for every $t$,

$$
\sum_{i<t}r(i)\le \sum_{i<m-1}r(i)+B.
$$

This argument needs no monotonicity. For nonincreasing bonuses the bound is sharp at fixed prices. Keep the count, buy while profitable and stop after $m-1$ purchases. An exact counter with no cutoff is optimal at every horizon. Stopping early can forgo at most the remaining bonuses.

### Changing prices separate memory from foresight

For arbitrary prices, buy exactly when $p\le 0$. This one-state controller collects the entire available baseline surplus on every round. Any advantage the alternative gains must come from its own supply of bonuses. A potential is the total bonus budget less the bonuses already consumed by the alternative.

Even unlimited memory cannot guarantee a bound smaller than $r(0)/2$ for this price family. Offer $p=r(0)/2$. If the agent refuses, stop. If it buys, follow with $t$ offers at $p=0$. An alternative that waited can now earn the first $t$ bonuses. The original agent trails by at least $r(0)/2-r(t)$. Let $t$ grow. This explains why more memory can drive regret to zero at fixed prices yet leave a positive floor against hindsight when prices vary.

[Consumption.lean](../Rati/Bridge/Consumption.lean) proves `finite_iff`, `FixedTests.tail`, `baseline_bound` and `Guarantees.foresight`. [FixedPrice.lean](../Rati/Bridge/FixedPrice.lean) proves `counter_exact` and `fixed_iff`.

## Renewal makes the same error repeatable

Suppose both consumption counts reset to zero together. The controller sees the reset and may apply any deterministic register update. Each episode has a fixed positive relative price and arbitrary length. The price may change between episodes.

At the start of each episode only the register varies. Treat a whole episode as one event, including the alternative's purchase count. Among the finitely many admissible register states choose one with the least potential. For an episode starting there the next potential cannot be lower. The potential inequality then gives $g\le 0$ for **every** episode. Starting from this register state must solve the single-supply problem exactly.

By the fixed-price bound this requires the entire tail after $m-1$ uses to be zero. Conversely, if that tail vanishes, reset the capped counter each time. These are `renewal_exact` and `renewal_iff`. This version of the [replay obstruction](APPROXIMATE_MEMORY.md#what-if-we-act-repeatedly) allows the choices inside each episode to change future preferences.

## Two checked examples

* For $r(i)=1/((i+1)(i+2))$, the tail telescopes to $1/m$ after $m-1$ purchases. Ten states suffice for lifetime regret $1/10$ at fixed prices and nine fail. Every finite register fails at zero. With changing prices one state guarantees 1 and no amount of memory guarantees less than $1/4$. With unlimited renewals no finite register has any finite bound.
* For $r(i)=1/(i+1)$, five states suffice for loss $1/10$ on a single [delayed choice](APPROXIMATE_MEMORY.md). The harmonic tail diverges. Even at fixed prices no finite register has a uniform lifetime bound, while an exact counter has zero regret.

Run `lake build examples/LifetimeRegret.lean` for the [checked examples](../examples/LifetimeRegret.lean).

The summability condition is on extra value **per use**. A billion idle years leave it unchanged. Whether a near-duplicate experience draws from the same supply, starts a new one or partially restores an old one is a separate assumption about preferences. A common evaluation of the two histories is also substantive. If a choice changes whose preferences should count, the model requires a rule for that comparison before applying the bound.

## Open question for the next session

What happens between permanent depletion and full renewal? Start with the telescoping example above and keep the price fixed within each episode. At a visible boundary, let each world's count $i$ fall to $\max(0,i-1)$, restoring one use. The register sees the boundary and must update from its own state. Can any finite register guarantee bounded lifetime regret over arbitrary sequences of prices, episode lengths and boundaries?

The two existing proofs suggest where to look. The remaining bonus can increase at a boundary, so the depletion potential needs another term. The renewal proof minimizes over register states because both true counts return to zero. Under partial recovery those counts can differ. A useful first test is to look for a repeated sequence that returns both counts and the register to their starting values while giving the alternative a positive gain. Such a sequence rules out a bound for that controller. Its absence alone would leave open the possibility of accumulating losses along a path that never returns.
