# Can a program find a safe price?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Trader classes](LOGICAL_TRADER_CLASSES.md) · [Market selection](LOGICAL_MARKET_SEARCH.md) · [Executable orders](../examples/LogicalComputableSearch.lean)

On the stream of fresh claims, one primitive recursive trader can make finding a safe market equivalent to finding an infinite branch through a prescribed tree. The trader has a floor of $-1$ on all rational paths. Even choosing the **first** quote can fail on instances that have constant solutions.

The following distinctions matter for training a price proposer.

| What succeeds | What can still fail |
|---|---|
| A primitive recursive market passes every check through any requested finite horizon. | Every market with a computable diagonal is exploited. |
| Every input has a safe constant rational price. | Every computable first-quote rule fails on **all sufficiently large inputs**. |
| On each input a safe constant price exists among $1$ and $1/2$. | No computable rule always chooses an extendible first quote, even with the entire unit interval available. |
| Every daily order is obtained by primitive recursion on an index and a finite price list. | Neither existence nor nonexistence of a safe market need be semidecidable. |

These are different examples. Their traders read exact rational prices and may branch discontinuously on today's price. The [positive theorem for continuous current orders](LOGICAL_PRICE_MENUS.md) concerns a different class.

## What the trader can compute

On day $n$ the inputs to the order program are an instance $a$ and the chronological list $P_0(0),\ldots,P_n(n)$. The output is a finite list of claim and quantity pairs. [`Primitive`](../Rati/LogicalInduction/CompactComputableTree.lean) requires one primitive recursive program uniform in both inputs, with its shares equal to the trader's portfolio on every date. There is no time bound in this definition.

For a proposed market, read the digits

$$
d_i = \operatorname{den}(P_i(i))-1 ,
$$

using the reduced positive denominator. Conversely a proposed branch $b$ has unit rational quotes $P_i(j)=1/(b_i+1)$. The two maps preserve computability and decoding recovers the original branch.

At date $n=\operatorname{pair}(k,r)$ test the prefix of length $k$. A failed test at one length therefore triggers a trade at arbitrarily late dates. The [funded trading rule](../Rati/LogicalInduction/CompactPulse.lean) exploits exactly when activations are unbounded in time. For the resulting trader, safety is equivalent to **passing every prefix**, and also to placing zero shares everywhere.

[`safe_iff`, `solvable_iff` and `computable_iff`](../Rati/LogicalInduction/CompactComputableTree.lean) prove the pathwise, existence and effective versions. Any predicate on finite words works for the equivalences. A primitive recursive predicate gives a primitive recursive order program. Prefix closure need not be assumed. The reduction preserves computability even when the hypothesis on a proposed solution concerns only the diagonal.

## Forcing a witness at the first quote

For a test $T(a,d,s)$, accept the empty prefix, then test stage $s$ at length $s+1$ using only digit zero. [`judge_solvable` and `selector_iff`](../Rati/LogicalInduction/CompactComputableFirst.lean) give

$$
\begin{aligned}
\text{a safe market exists at }a &\iff \exists d\ \forall s,\ T(a,d,s),\\
\text{a computable opening choice exists} &\iff
\exists\text{ computable }d(\cdot)\ \forall a,s,\ T(a,d(a),s).
\end{aligned}
$$

Whenever a price can be extended, using it for the entire market also works. For instance the [worked example](../examples/LogicalComputableSearch.lean) asks for $d\ge a$. The opening price $1/(a+1)$ suffices. Now change the predicate while keeping the same interface.

### Eventual failure

The [barrier](../Rati/LogicalInduction/EffectiveBarrier.lean) $h(i)$ is approached from below by primitive recursive stages $h_s(i)$. For fixed $i$ only finitely many program and input pairs are simulated. Take the largest output seen by stage $s$ with padding $i+1$. Each column stabilizes. Any given total computable function is eventually included on its own input, so $h$ eventually strictly dominates it.

Ask for $h_s(i)\le d$ at every stage. Each instance has a constant solution. For any computable opening price rule $f$, its decoded digit is a computable function of $i$. Eventually this digit is strictly below $h(i)$. **Every continuation** of such an opening price is then exploited. The [proof](../Rati/LogicalInduction/CompactComputableBarrier.lean) requires neither a uniform running time for the proposer nor computability of the continuation.

### Failure even with two candidates

For program $i$ running on $i$, use the bit indicating whether $d=0$. Require that the program has not guessed that bit by stage $s$. At least one bit avoids the guess, including when the program never returns. The two digits $0$ and $1$ suffice. A computable first quote would give a computable sequence avoiding its own encoded program. [`binary_no_selector`](../Rati/LogicalInduction/CompactComputable.lean) rules this out.

### Neither answer can always be recognized

One fixed primitive recursive order program takes a direction bit and $i,j$. In one direction a solution means $h(i)\le j$, tested at all stages. In the other it means $j<h(i)$, with a witnessing stage encoded in the opening price. An enumeration of the positive instances would enumerate the upper cut of the barrier. An enumeration of the negative instances would do so by reversing the direction. That cut would permit a computable search for an upper bound. See [`neither_re`](../Rati/LogicalInduction/CompactComputableBarrier.lean).

## Why longer successful runs do not certify convergence

A [single detector](../Rati/LogicalInduction/CompactProfileDetector.lean) uses the bit $[P_j(j)=1]$. On date $n$, it fires if some earlier bit $j<n$ matches the output of program $j$ on $j$ within $n$ steps. A computable diagonal yields a computable bit sequence. Its own program is eventually detected, permanently.

For a requested finite horizon $N$, set bit $j$ precisely when program $j$ has returned the code for false by stage $N$. This avoids every trigger through $N$. Each binary quote increases at most once as $N$ grows. The stabilized market is safe and the detector never trades there. No computable function of $j$ can give a stage at which even the diagonal quote is guaranteed correct. The limit is legitimate, but a stopping rule that always knows it has reached the right quote would compute the forbidden diagonal.

Build and run the finite checks with `lake build examples.LogicalComputableSearch`.
