# Can every smaller group be safe?

**Yes.** In one countably infinite family, every reader risks at most one unit. Every market is exploited. Remove any reader at all and some market caps the gains of everyone left, with a single bound across dates, worlds and readers. On that market the removed reader is the only one who exploits. The orders and private questions in this comparison stay fixed.

Here is the surprising part. Give each reader a fixed number of days it can trade ahead. The numbers can grow without bound across readers. **A single market always protects them.** It takes just one exception to reverse this answer. Even if that reader gets extra reach only on powers of two, it can use the other readers to defeat every market.

The [finite menu construction](../Rati/LogicalInduction/CompactHandoff.lean) puts all deletion markets on one grid. For each proposed list of profit ceilings a finite set of observations suffices to refute the list throughout the grid.

## Which question are we asking?

Use the [two-price model](LOGICAL_ADVANCE.md#the-model). All claims are Boolean. Either all pay zero, or the reference claim pays one and only copies $j\ge n$ can still fail on day $n$. Every subset of those failures remains plausible. A mark is the cumulative value of the trades at a world still plausible on the day of evaluation. A reader exploits if its marks are bounded below but unbounded above.

A reader knows the published past. Its own private price, either the reference price or today's copy price, selects from finitely many order lists at each history. The quantities on a list are continuous expressions in all the quotes. A calendar $h$ specifies which copies it can trade, namely $j\le h(n)$ on day $n$, with $h(n)\ge n$. The reference is always available. Prices are rational in $[0,1]$. For a personal horizon $i$ the calendar is $n+i$.

Two different bounds on $h$ matter.

* **Reach** is bounded when some $H$ satisfies $h(n)\le n+H$ for all $n$.
* **Overlap** is bounded when $\#\{j<n\mid h(j)\ge n\}$ has a uniform bound. Count earlier trading dates, even if several could trade the same copy.

For each row below first specify the readers, then seek one price path on which none exploits. There is no requirement to bound their profits by one common number.

| Readers | Exactly when every such family can be protected | Lean |
| --- | --- | --- |
| Countably many on a common calendar $h$ | Bounded overlap | [`Relay.protects_iff`](../Rati/LogicalInduction/EffectiveRelayCriterion.lean) |
| Countably many with their own fixed finite horizons | Always | [`Personal.protects`](../Rati/LogicalInduction/EffectivePersonalProtection.lean) |
| One reference reader on $h$, plus finitely many with personal horizons | Bounded overlap | [`Handoff.finite_iff`](../Rati/LogicalInduction/EffectiveHandoffFinite.lean) |
| One reference reader on $h$, plus countably many with personal horizons | Bounded reach | [`Handoff.protects_iff`](../Rati/LogicalInduction/EffectiveHandoffTheorem.lean) |

For example take $h(n)=2n$ on powers of two and $h(n)=n$ otherwise. The overlap is at most one and the reach is unbounded. The first three rows permit protection and the fourth fails. In the first row the other readers have no advance permission between powers of two. In the fourth they can keep trading the same copy on the intervening days. [`sparse_fork`](../examples/LogicalAdvance.lean) checks all the calendar comparisons.

## The price of protecting a smaller group

For **every** calendar of unbounded reach the same construction gives two principals and helpers $0,1,\ldots$. Each sees only digit $n$ of one price on day $n$ to choose its list. Each has floor $-1$ on every path. [`Handoff.irreducible`](../Rati/LogicalInduction/EffectiveHandoffMinimal.lean) proves the deletion result at the top of the page. Even every proper infinite subset admits a common profit ceiling. Which market works depends on the subset.

Suppose both principals remain and $k$ is the **first missing helper**. Call a nonnegative profit ceiling $B$ feasible if some market keeps all remaining marks at most $B$. Then

$$
 B\text{ feasible}\ \Longrightarrow\ k \le 64(1+B)(3+2B),
 \qquad
 H\ge1,\ H^2\ge k\ \Longrightarrow\ 2H\text{ feasible}.
$$

So the ceiling grows on the order of $\sqrt{k}$. One can take the rational value $H=1+\lfloor\sqrt{k}\rfloor$. It makes no difference to these bounds whether all later helpers remain or none do. If either principal is missing, the constant 8 suffices. [Lean proves both estimates](../Rati/LogicalInduction/EffectiveHandoffCeilingCost.lean) without assuming that an infimum is attained.

As a concrete test, include the first million helpers, numbered from zero, and omit helper one million. [`missing_helper`](../examples/LogicalAdvance.lean) proves that 2,000 is feasible and 87 is impossible. These are bounds on possible marks. A large temporary gain might never survive settlement.

There are two distinct conclusions here. Every fixed proposed ceiling is already impossible for some **finite** group. Even allowing an individual ceiling for each reader fails for the entire countable family. The second conclusion needs an argument about one reader winning without bound. Selecting a different winner for each target would leave a gap.

## Why all personal horizons can coexist

The difficulty is choosing one price despite infinitely many different horizons. Taking their maximum loses all information. The proof runs a separate [budgeted account](../Rati/LogicalInduction/EffectivePersonalAccount.lean) for each horizon $i$ on each side. A single account combines the countably many policies of that horizon with a floor of $-3$. Activate it on day $i$. Later we may restart the simulation by suppressing all orders before a new start date. Every policy still sees the entire actual price history.

Write $\sigma_i=8^{-i}$, $w_i=\sigma_i/2$, $p_i=w_i\sigma_i$. Each side has a finite list of active accounts on day $n$. For $0\le a,b\le1/4$ and $d=a+b$, [quote](../Rati/LogicalInduction/EffectivePersonalRow.lean)

$$
 P(B)=1/2+a/8,\qquad
 P(j)=P(B)-\min(1,d\,8^{\min(j-n,n)})/8\quad(j\ge n).
$$

Resolved copies get $P(B)$. In particular $P(n)=1/2-b/8$. A change in $b$ preserves all the reference readers' private choices. A change in $a$ preserves all the current readers' choices.

Let $\chi_i$ be $2-16d/\sigma_i$ clipped to $[0,1]$. Whenever $\chi_i>0$, these quotes on the account's tradable claims coincide with its fixed-horizon quotes at parameters $a/\sigma_i,b/\sigma_i$. Give copy $j$ in $[n,n+i]$ weight $8^{j-n-i}$. Let $X_i$ be the weighted closing position, $C_i$ the negative part of the weighted opening position and $A_i,A'_i$ the opening and closing means of the marks in the two permanent worlds.

Each side maintains $A_i\le1$ and $\sum w_i C_i\le4096$. Form a reaction $R$ and a bill $G$ on each side.

$$
 R=\sum w_i\chi_i X_i,\qquad
 G=\sum p_i\chi_i(A'_i-A_i).
$$

The [account estimates](../Rati/LogicalInduction/EffectivePersonalColumn.lean) give $R\le272$ and $8G\le d(R+4376)$. At $d=1/4$ every reaction vanishes. Because each reaction is continuous as the other price varies, a [finite walk](../Rati/LogicalInduction/EffectivePersonalClearing.lean) finds rational parameters with both reactions at least $-30000$ and

$$8(G_L+G_R)+1280d\le0.$$

Restart an account if $d>\sigma_i/16$ or $A'_i\ge1$. This resets its opening mean and position to zero. Otherwise $\chi_i=1$ and the weight of each still-open copy falls by a factor of eight overnight. Summing the resulting debit bounds gives $8\sum w_i C_{i,\mathrm{next}}\le272-R<8\cdot4096$. The same invariant is ready for the next day.

Charge $p_i$ for each restart. The change in the combined bank $\sum p_i A_i$ plus all restart charges plus $32d$ is nonpositive. The bank stays above $-6$. Thus **each fixed account has a last restart**. After that start its closing position is bounded below by $-30272/w_i$. The budget and the minimum nonzero weight $\sigma_i$ bound that firm's marks above by $9+(30272/w_i+12)/\sigma_i$. The [finite prefix argument](../Rati/LogicalInduction/EffectivePersonalRestart.lean) transfers safety to the original readers. None of these last start dates or bounds needs to be uniform across horizons.

## How one exceptional calendar changes the answer

The lead reader uses $h$ and observes the reference. The current reader has horizon zero. Helper $k$ observes the reference and trades only in stage $k$. Put

$$m=k+1,\qquad \lambda=1/(512m),\qquad M=(512m)^3m,\qquad L=M+2.$$

The helper has fixed horizon $L$. [Wait for a date](../Rati/LogicalInduction/EffectiveHandoffTrial.lean) $n$ with $h(n)\ge n+L$ late enough that digit $n$ is sufficiently fine for the opening balances. The block targets copy $j=n+L-1$. There is no further requirement on $h$ in that block.

Reuse the [two continuous orders with private bits](LOGICAL_ADVANCE.md#how-two-private-readers-force-a-gain). At each slot the current reader trades $y\in[-m,1]$ in today's copy. The reference readers compute an order $x\in[-\lambda,1]$ on $j$ using the price gap multiplied by the factor below. Every order is offset against the reference. The table gives quantities before applying the respective personal capital scales.

| Slot | Factor on the later price gap | Lead | Helper |
| --- | --- | --- | --- |
| Opening | $1$ | $\max(0,x)$ | $\min(0,x)$ |
| Each of $M$ intermediate slots | $\lambda$ | $0$ | $\lambda x$ |
| Day $j$ | $m/\lambda$ | $(m/\lambda)\min(0,x)$ | $(m/\lambda)\max(0,x)$ |

A full current sale advances the stage. Otherwise a full purchase on either leg restarts the same stage in a later block. If neither has happened by the end, advance. Every continuing slot forces $x=-\lambda$. Hence the helper has already sold enough for any possible later purchase, since $M\lambda^2=m/\lambda$. The lead trades only at the opening and when the target is itself current. The [implemented policies](../Rati/LogicalInduction/EffectiveHandoffPolicy.lean) compute the schedule from the strict past. Each has its own ledger. There is no cash transfer or pooling of the private bits.

### Why a single reader must win

Write $l,r,s$ for the three current balances including the initial unit in each. Use

$$\epsilon=2^{-k-2},\quad f=\epsilon/(8(1+s)),\quad \zeta=1/(4(1+l+r)).$$

The order scales are $l^2\zeta,r^2\zeta,s^2\zeta/\epsilon$. Thresholds grow by $128m$ from one slot to the next, ending at $f/(4m)$. The [cash estimate](../Rati/LogicalInduction/EffectiveHandoffBlockCash.lean) bounds each normalized loss at every prefix by $f$. Each principal has at most one purchase at risk, and the helper has no net long position. This gives [solvency](../Rati/LogicalInduction/EffectiveHandoffSolvency.lean) throughout, including before settlement.

On a restart some normalized gain is at least $3z$ and every loss at most $z$, for $t_{\rm first}/4\le z\le f$. The [reciprocal capital calculation](../Rati/LogicalInduction/EffectiveHandoffCapitalScore.lean) lowers

$$1/l+1/r+\epsilon/s$$

by at least $\zeta t_{\rm first}/16$. An advance can raise it by at most $2\epsilon$, including replacement of the helper by a fresh one. The score stays below or equal to $4-4\epsilon$.

If the principals' possible profits were bounded by $B\ge0$, their scales would each be at least $1/(64(1+2(1+B)))$. Every advance exhibits a possible gross mark of at least $m$ times one of those scales in the world where all open copies fail. Hence the stage index stays below or equal to $64(1+B)(3+2B)$. At a fixed final stage, bounding just **that helper** would put a positive lower bound on the first threshold and force the score below zero by repeated restarts. So either a principal wins or a helper within this [finite index bound](../Rati/LogicalInduction/EffectiveHandoffEscape.lean) wins. This also proves the lower estimate on feasible ceilings.

## How to protect everyone except one

Omit a principal and [restart stage zero immediately](../Rati/LogicalInduction/EffectiveHandoffOmitBound.lean) on each block. The remaining accounts earn no positive settled cash and make at most one trade each before the block ends.

To omit helper $k$, [choose quotes](../Rati/LogicalInduction/EffectiveHandoffCeilingMarket.lean) in three cases.

1. Before stage $k$, if $l<H$, give the target a half-unit discount. Hold the current price at $1/2$ and vary the reference price until $-1<y<0$. This is possible by a [rational mesh](../Rati/LogicalInduction/EffectiveHandoffOmissionRow.lean), because the current reader's private answer stays fixed and its order moves continuously from $-m$ to one. The distant sale would cost too much, so $x=1$. Restart. The lead's gain is at most $l/8$.
2. Before stage $k$, if $l\ge H$, give today's copy zero discount and the target discount $\epsilon$. The current reader sells $m$ and the stage advances. Its scale is now at most $1/H$, so its possible gain is at most $H$ since $m\le k\le H^2$. The first threshold is at most $\epsilon^2$, limiting the helper's nominal sale to $\epsilon$. This offsets the inverse installment in its scale. The [lead allowance](../Rati/LogicalInduction/EffectiveHandoffCeilingLead.lean) $H(2-\epsilon)$ increases by $H\epsilon/2$ on the advance, enough to cover the lead's payment.
3. At stage $k$ force small current sales again. Give the target zero discount at the opening and half a unit of discount at the next slot. The second slot forces a full purchase by the helper. [The stage cannot advance.](../Rati/LogicalInduction/EffectiveHandoffOmissionStage.lean) Only the omitted helper can earn positive cash.

In any block there are at most two active dates. The lead holds no short position. Every remaining account other than the lead has opening capital at most one, nonpositive cash gains and at most $H$ of possible gain per open order. This proves the [upper estimate](../Rati/LogicalInduction/EffectiveHandoffCeilingBound.lean) of $2H$ in profit.

These are existence results in one explicit model of shared risk and delayed settlement. The menus allow discontinuous selection, and block dates and expressions can be extremely large. The theorems give no polynomial time guarantee. The square root rate is for this particular family, with its specified stage sizes and account scales.

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Common calendars](LOGICAL_ADVANCE.md) · [Private observations](LOGICAL_POOLING_BITS.md) · [Lean example](../examples/LogicalAdvance.lean)
