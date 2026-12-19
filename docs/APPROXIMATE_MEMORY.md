# When does finite memory keep errors small indefinitely?

Suppose the value of one more experience is $1/(n+1)$ after $n$ previous exposures. Someone offers it at an arbitrary price. To get every decision right, I must distinguish every count. If losing at most a tenth is acceptable, **five states suffice forever**. I can remember counts zero through three and treat every later offer as if the value were a tenth.

That guarantee survives a million further exposures before I make my choice. It says much less about making a million choices. And replacing the count with a continuously divisible quantity can destroy the guarantee even for a single choice.

[ApproximateMemory.lean](../Rati/Bridge/ApproximateMemory.lean) gives the general results. [FadingMemory.lean](../Rati/Bridge/FadingMemory.lean) proves the sharp bounds below. Run `lake build examples/ApproximateMemory.lean` to check the [examples](../examples/ApproximateMemory.lean).

## What should an approximation preserve?

[Exact temporal compression](TEMPORAL_COMPRESSION.md) preserves the entire comparison relation, including indifference and incomparability. Here the reader chooses one of two plans. For history $h$ and query $q$, let $d(h,q)$ be the advantage of the first plan over the second. Choosing the first is acceptable when $d\ge -\varepsilon$, and choosing the second is acceptable when $d\le\varepsilon$. We take $\varepsilon\ge 0$.

This adds a judgment about *how bad* a mistake is. An ordinal preference alone cannot supply the scale. We need only specify which answers are acceptable for each comparison. Plans may be infinite, and a gap need never be computed by subtracting two infinite totals. If preserving ties or reporting incomparability matters, specify those answers separately using [decision memory](DECISION_MEMORY.md).

For example, in the earlier balance problem auditing is best away from zero and tied at zero. Always auditing has zero regret with one state, even though reporting the ranking exactly takes unbounded memory. Give auditing advantage $+1$ away from zero and $-1$ at zero. Now **every tolerance below one requires unbounded memory**. For any two different credit counts, a common string of debits can cancel exactly one. The examples check this modification.

## The finite-memory criterion

Use all finite observation histories, deterministic updates and no free clock. Charge for persistent state. An $m$-state register works at every finite stopping time exactly when the histories can be partitioned into at most $m$ classes satisfying both conditions.

1. **Safe decisions.** For histories $h,k$ in one class, no common continuation $z$ and query $q$ force opposite answers. That would require $d(hz,q)>\varepsilon$ and $d(kz,q)<-\varepsilon$ in some order.
2. **Consistent updates.** For every event $x$, all histories in one class go to the same class on receiving $x$.

Necessity follows by running the machine on the same inputs. For sufficiency, store the class and use condition 2 to update it. Choose the first option if any history in the class forces it, and the second otherwise. Condition 1 makes this safe for every member. This last argument uses two actions. With more actions, require a common acceptable answer across the whole class.

In `delayed_iff` the reader receives the full $z$ along with the query. Condition 1 alone suffices for that handoff. For streaming, `within_iff` and `fits_iff` give the two-condition test. Nearness can fail transitivity, so merging every compatible pair need not define a partition. The criterion counts states without promising an algorithm to find the partition.

For a value $v(h)$ offered at any price $p$, set $d(h,p)=v(h)-p$. Then condition 1 is exactly

$$
|v(hz)-v(kz)|\le 2\varepsilon \qquad \text{for every common }z.
$$

If the values are further apart, their midpoint price forces opposite answers. Conversely, any forced disagreement requires that much separation (`safe_offer_iff`). This step uses an ordered field and access to all prices. With a restricted menu it can overstate the memory required.

## What if values oscillate?

Suppose each observation either increments a count or leaves it alone, and the value is $r(n)$ at count $n$. The following test (`phase_iff`) eliminates the search over machines.

**An $m$-state register suffices if and only if there are a cutoff $a\ge 0$ and a period $p\ge 1$ with $a+p\le m$ such that**

$$
i,j\ge a,\quad i\equiv j\pmod p
\quad\Longrightarrow\quad |r(i)-r(j)|\le 2\varepsilon.
$$

Necessity follows by feeding the machine a stream of increments. Among the first $m+1$ visited states there is a repeat, after which the state cycles. Conversely, store each count before $a$ and then its phase modulo $p$. Every future increment advances both counts equally. The bound compares **every** pair in a phase. A small change over one period could still accumulate over many periods.

For instance, $r(n)=(-1)^n+1/(n+1)$ oscillates indefinitely. Remember parity after a cutoff where $1/(a+1)\le 2\varepsilon$. This works at every positive tolerance. Exact memory is unbounded because no tail is periodic.

Now let the value rise linearly from zero to one in $k$ increments, then fall back to zero in $k$ more, for $k=1,2,3,\ldots$. The change over any fixed number of steps tends to zero. Yet for every proposed period $p$, choose a late ramp whose length $k$ is divisible by $p$. Its endpoints have the same phase and values zero and one. No finite register can beat $1/2$. These two examples follow directly from the phase test.

For nonincreasing $r$, `uses_iff` simplifies the test to

$$
r(m-1)\le r(j)+2\varepsilon \qquad \text{for all } j.
$$

Indeed, every state visited on a run of increments first occurred at some count at most $m-1$. Monotonicity gives the lower bound. Keeping the first $m-1$ counts and pooling the rest attains it. For $r(n)=1/(n+1)$, the optimal worst-case regret is exactly $1/(2m)$ (`marginal_iff`). No positive tolerance requires an infinite register. At zero tolerance no finite register works.

## Where repeated rounding breaks the guarantee

Consider nonnegative rational durations and $v(h)=\min(1,\sum_{x\in h}x)$. Splitting a duration into pieces leaves the exact value unchanged. The [granularity](TIME_GRANULARITY.md) question becomes harder once the agent has to remember that value.

* **One handoff.** Adding a common duration and capping at one cannot increase an existing difference (`exposure_close`). Send the bin $\lfloor v(h)/(2\varepsilon)\rfloor$ once. At any positive tolerance this uses finitely many messages and supports every future query if the suffix is supplied intact (`exposure_once`).
* **Online.** For every finite state budget, the optimal uniform regret is $1/2$ (`exposure_online_iff`). A constant estimate of $1/2$ attains it.

To see the lower bound, feed an $m$-state machine $N$ identical ticks of size $1/N$. At tick $N$ the true value is one. Its state already occurred at some tick $i<m$, when the value was at most $(m-1)/N$. Choose $N$ arbitrarily large. A midpoint offer then forces regret arbitrarily close to $1/2$ on one history. This argument covers every deterministic update rule. In the worked example, rounding to the nearest tenth after each of 100 increments of 0.01 leaves the estimate at zero.

A fixed tick of size $1/N$ permits an exact counter with $N+1$ states. A clock that directly reports accumulated duration also solves this problem. The impossibility uses a single finite register for arbitrarily fine input durations without that side information.

A useful sufficient test for other dynamics bounds the estimation error after one update by

$$
e(hx)\le \rho e(h)+\delta,\qquad \rho\ge 0.
$$

If $e(\varnothing)\le\varepsilon$ and $\rho\varepsilon+\delta\le\varepsilon$, induction gives the same budget at every horizon (`uniform_error`, `within_of_rounding`). For $\rho<1$ the budget can absorb fresh rounding of size $(1-\rho)\varepsilon$ each time. For $\rho=1$ this bound alone allows linear drift. Contraction here concerns the sensitivity of the state to past errors. It places no discount on future welfare.

## What if we act repeatedly?

Even a perfect bound on the error at each choice permits $T\varepsilon$ loss over $T$ choices. Sometimes linear loss is unavoidable.

Suppose an idle observation preserves every payoff gap, the same query can be repeated, and the choices give no feedback or change to the stream. For a fixed updatable memory, either some decoder achieves zero regret everywhere or there are two starting histories, a query and $c>0$ such that **for every decoder and every horizon $T$, at least one of the two histories loses at least $cT$** (`linear_loss`). The worse history may depend on $T$.

Indeed, failure at zero tolerance yields a merged pair with strictly opposite preferences after some common delay. Start there. On repeated idle observations the two machines continue to agree, even if they alternate answers. Each round costs the pair at least the smaller absolute gap. Half of that gap works as $c$.

The [examples](../examples/ApproximateMemory.lean) apply this to the $1/(n+1)$ model, treating offers as repeated decisions evaluated against the same exogenous exposure count. Thus every positive single-choice tolerance is achievable with finite memory, yet even sublinear worst-case total regret is impossible under these replay assumptions. If taking the offer itself consumes a use, the argument needs a new model. Comparing whole policies then requires tracking how decisions change future histories and what the agent learns.

[Lifetime regret](LIFETIME_REGRET.md) follows both purchase histories separately and gives sharp bounds for depletion and renewal.
