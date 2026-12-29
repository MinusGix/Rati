# When must safe learners agree?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Unrestricted trading](LOGICAL_UNIVERSAL.md) · [Evidence tests](LOGICAL_RESOLUTION.md) · [Learning losses](LOGICAL_SUPERVISION.md)

Take two safe markets on the same evidence. A difference of one cent matters very little on a claim that might pay anywhere between zero and one. On a claim with a possible payoff range of two cents it is half the remaining uncertainty. And two claims can be individually uncertain while their **difference** is already settled.

This note uses the [unrestricted criterion](../Rati/LogicalInduction/Universal.lean) over an Archimedean ordered field. A trader may choose its entire order schedule after seeing the price path. Evidence shrinks. A live stream has some possible world on each day. The same world need never survive all days.

See [two-sided price menus](LOGICAL_TWO_SIDED.md) for the role of contraction in converting individual responses into one market for every schedule.

## Three distinct tests

Write $W_i$ for today's worlds and $v_w(q)$ for the payoff of a finite portfolio $q$. Say its spread is at most $d$ when $v_w(q)-v_z(q)\le d$ for all $w,z\in W_i$. This works without a largest or smallest payoff. Say prices $p,p'$ are within $e$ on day $i$ when

$$
|p(q)-p'(q)|\ \le\ e\,d
$$

for every portfolio and every nonnegative spread bound $d$ that day. An exact identity has spread zero. Every finite error allowance preserves it. The test does not assign a scale to a portfolio whose range is unbounded.

| Question | Precise condition | What forces it |
| --- | --- | --- |
| Must safe prices approach one another? | For each $e>0$, all sufficiently late days pass with this $e$, simultaneously for all portfolios. | Each fixed bounded portfolio's spread tends to zero. The converse holds for a countable language or a complete field. |
| Must their total relative disagreement be finite? | Some daily bounds $e_i$ on a tail have bounded partial sums. | One common waiting time eventually halves the spread of **every** bounded portfolio. |
| Is every perturbation of a safe path within given tolerances safe? | Quantify over the entire perturbation sequence before testing the trader. | The tolerance sum is bounded on dates with a bounded nonconstant portfolio. |

The first two rows assume live evidence and at least one safe path. Otherwise a statement about every pair of safe prices can be vacuous. The third row needs no liveness assumption. [Finite cost](../Rati/LogicalInduction/UniversalSums.lean) always means nonnegative terms with bounded finite sums, including over the rationals where a limit might be missing.

## A one-day calculation

A quote respects floors if $b\le v_w(q)$ in every possible world implies $b\le p(q)$ on a live day. Net depth $K$ bounds the upside of any position with at most one unit of downside. For $K\ge0$ the [radius theorem](../Rati/LogicalInduction/UniversalRadius.lean) says

$$
\text{depth } K \quad\Longleftrightarrow\quad
\text{every quote within } 1/(K+1) \text{ respects floors}.
$$

For necessity, a portfolio with floor $b$ has spread at most $(K+1)(p(q)-b)$. This much uncertainty permits a downward move of at most $p(q)-b$. To prove the reverse implication it suffices to test shifts by $(v_z-v_w)/(K+1)$ for pairs of possible worlds. A violation raises the certified floor of the offending bet by a fixed positive amount. Repeating would eventually put the floor above an actual payoff.

An error of size $e$ therefore preserves depth $L\ge0$ whenever

$$
e+\frac{1}{L+1}\le\frac{1}{K+1}.
$$

The price at the boundary of the whole radius might itself be on a payoff endpoint. Feasibility at that endpoint gives no finite one-day capital guarantee on a nontrivial interval.

## From separate checks to simultaneous control

The crucial extra hypothesis is finite variation. On night $i$ let the position change with the date, subject only to spread at most one on $W_i$. A single bound must control the sum of the absolute overnight changes in the values of all such positions, over every finite run beginning on a tail. The [accounting proof](../Rati/LogicalInduction/UniversalVariation.lean) derives this from safety.

Suppose two paths have remaining variation budgets $V,U$ from day $i$. Fix $q$ of spread at most $d$ today. If its two prices can be observed arbitrarily close later, then

$$
|P_i(q)-Q_i(q)|\le d(V+U).
$$

Each quote can move by at most its own remaining budget times $d$ because evidence only shrinks. Apply the triangle inequality and send the observation error to zero. The [bound](../Rati/LogicalInduction/UniversalAgreement.lean) holds even at $d=0$. Both budgets can be made arbitrarily small by waiting.

With each claim bounded at some date, it suffices for each individual claim price to come arbitrarily close on arbitrarily late dates. First upgrade those visits to ordinary convergence. Then use finite support to test portfolios and the bound above to get simultaneous relative control. [`Consensus.visits_iff`](../Rati/LogicalInduction/UniversalAlignment.lean) applies this even when one path is an unverified learner. [Scalar labels](LOGICAL_SUPERVISION.md#what-can-be-read-one-claim-at-a-time) remove the need to start with a known safe reference.

## Evidence for agreement

[Resolution](../Rati/LogicalInduction/UniversalSettling.lean) means that any portfolio bounded at some date eventually has spread below any positive tolerance. If every individual claim becomes bounded, testing resolution claim by claim is equivalent. Two feasible late quotes must both lie between any bounds on the payoff, so resolution forces their ordinary difference to vanish on each fixed bounded portfolio. For safe paths the preceding argument gives uniform relative agreement, called `Consensus`.

Conversely, if a bounded distinction persists, [paired future quotes](../Rati/LogicalInduction/UniversalPersistent.lean) give a direction of bounded relative size and finite variation in which that distinction stays visible. A [small multiple](../Rati/LogicalInduction/UniversalTilt.lean) of this direction can be added to any safe path. The resulting safe path has a persistent price gap. [The construction](../Rati/LogicalInduction/UniversalConsensus.lean) uses a countable language or order completeness to realize or approximate the two systems of price cuts. It also suffices to have a [countable spanning family on arbitrarily late dates](LOGICAL_DICTIONARY.md#the-identification-theorem), by applying the dictionary theorem to the zero portfolio.

**Why that qualification matters.** Take a world consisting of a finite set $F$ of natural numbers and a common sign. Day $n$ requires $F$ to contain the first $n$ indices. Claim $x$ is any bitstream and pays

$$
\pm\sum_{j\in F}x_j2^{-(j+1)}.
$$

Symmetry protects zero prices. The first singleton retains spread one. Yet over an incomplete Archimedean field every safe path approaches zero. If today's first singleton price exceeded the remaining variation budget in magnitude, the eventual exact ratios between singletons would force simultaneous positive lower bounds on all their prices after choosing a sign. Pricing every binary subseries would then [realize every missing cut](LOGICAL_CARDINALITY.md#the-exact-boundary-is-order-completeness). The [counterexample](../Rati/LogicalInduction/UniversalSigned.lean) even permits adding a permanent all-zero world.

## Can we just check feasibility and overnight changes?

[Yes, exactly under consensus](../Rati/LogicalInduction/UniversalChanges.lean), assuming a live stream and at least one safe market. The following three tests are then equivalent to safety for **every** proposed price path, always including finite variation.

* Respect every floor on every sufficiently late day.
* Have some finite one-day depth each sufficiently late day, with the bound allowed to vary.
* [Check each floor separately](../Rati/LogicalInduction/UniversalFloors.lean) to arbitrary absolute accuracy on its own later dates.

If consensus fails, take two safe prices with a persistent gap in relative units. Move along their difference toward the boundary of the permitted prices. The [boundary construction](../Rati/LogicalInduction/UniversalBoundary.lean) gives a path with finite variation and a finite depth on every sufficiently late day, but no common depth bound. This path passes all three weakened tests and is exploitable.

On resolving evidence, [persistence and local upside](LOGICAL_RESOLUTION.md) can replace the assumption that one safe path is known to exist **when testing a proposed path**. They need not guarantee [existence in the first place](../Rati/LogicalInduction/UniversalPrefix.lean).

## When does the whole sum stay bounded?

Suppose $L$ nights reduce every current unit spread to at most $\rho<1$, uniformly after a cutoff. Take two paths with remaining variation budgets $V,U$ from that cutoff, and whose same-day quotes differ by at most one spread. For any finite window and any sequence of unit-spread holdings $H_i$, the [block estimate](../Rati/LogicalInduction/UniversalContraction.lean) gives

$$
(1-\rho)\sum_i |P_i(H_i)-Q_i(H_i)|\le L(V+U).
$$

Compare each gap with the gap $L$ days later on the same holding. Each overnight charge appears at most $L$ times. Iterating gives the estimate and a common sequence of relative error bounds with bounded sum. Halving in some common number of nights is enough.

The [converse](../Rati/LogicalInduction/UniversalPulse.lean) uses long blocks on which some payoff distinction survives. Perturb a safe quote by a small, fixed difference of two payoff vectors throughout each block. The perturbation costs variation only at entry and exit. The amplitudes can go to zero with bounded sum while the blocks last long enough to give unbounded total relative disagreement. Both paths remain safe.

In [a three-valued example](../examples/LogicalAgreement.lean), a world either pays zero everywhere or pays $+1$ or $-1$ on a single claim $j$ and zero elsewhere. The latter worlds disappear after day $j$. Zero prices are safe. Every fixed portfolio settles exactly, and all safe markets approach one another. Yet for any proposed wait $L$ starting at $m$, claim $m+L$ retains its full spread. This gives agreement without a bound on total disagreement.

## What if the errors are adversarial?

For one prescribed error path, a finite total relative error on a tail always preserves safety in both directions. An error budget $B$ costs at most $2B$ in [additional variation](../Rati/LogicalInduction/UniversalStability.lean), since an overnight difference uses two prices. The errors eventually become small enough to preserve a relaxed depth bound.

Fix a safe baseline. For a guarantee covering **every** path inside tolerances $g_i\ge0$, the [exact criterion](../Rati/LogicalInduction/UniversalRobust.lean) charges $g_i$ only on days with a bounded nonconstant payoff. When all bounded payoffs are constant, finite tolerance already forces each of their prices to remain unchanged.

If the charged sum diverges, it contains a [smaller divergent sequence](../Rati/LogicalInduction/UniversalVanishing.lean) tending to zero. Use [two paths perturbed on alternating dates](../Rati/LogicalInduction/UniversalAdversary.lean) to force excessive overnight variation on at least one path. The errors can be made uniformly as small as desired. For any $L>K$ the perturbed path can still satisfy depth $L$ on exactly the tail on which the original satisfied depth $K$.

This distinguishes a failure of training against arbitrary errors from the existence of one harmless persistent difference. [Observation](LOGICAL_OBSERVATION.md) tests whether agreement on a few prices forces agreement on every portfolio. Which errors a trader can **see** is a further question addressed by the [precision theorems](LOGICAL_PRECISION.md).
