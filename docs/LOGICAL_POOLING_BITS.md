# What can a trader do with two bits?

A claim $B$ may pay zero or one forever. If $B$ pays zero, all copies pay zero. Otherwise the copies can independently pay zero or one until the day after their respective observation dates, when they are certified equal to $B$. At date $n$ write $b$ for the price of $B$ and $p$ for the price of copy $n$. This is the [shared-risk construction](LOGICAL_SPREAD.md) on [open bits](../Rati/LogicalInduction/OpenFrontier.lean).

**The two groups below can know everything about each other's rules and share the entire price history. Whether they can combine today's answers can change whether a market exists. The result also depends on when they can trade.**

| How today's order list is chosen | Can one market protect against every reader in a given countable family? |
| --- | --- |
| Each reader uses $b$ **or** $p$, with finitely many possible lists after each history | Yes, even with both groups present and any common finite trading horizon. [Bounded overlap](LOGICAL_ADVANCE.md) suffices |
| Each reader gets digit $n$ of $b$ **and** digit $n$ of $p$ | No. One reader defeats all unit-price markets using only $B$ and copy $n$ |
| Each reader gets digit $i_n$ and digit $j_n$ of the respective prices | Exactly when $\min(i_n,j_n)$ is bounded |
| Each reader gets one private digit, with the last listed copy on day $n$ specified by a calendar | Exactly when [the number of earlier dates reaching an open copy](LOGICAL_ADVANCE.md#the-model) is uniformly bounded after excluding dates with a shallow digit |
| Each reader uses just one price, but may search until its reduced denominator is known | No. Two separate readers suffice, each trading the same two claims |

A **trading horizon** $H$ permits orders in $B$ and in every copy $j\le n+H$ at date $n$. All earlier claims remain tradable. The continuous expressions for share quantities can use **every** current quote, including quotes of unlisted claims, in every row. The positive theorem in row three even allows arbitrary trade destinations. The [Lean comparison](../Rati/LogicalInduction/EffectiveCornerSeparation.lean) and [worked example](../examples/LogicalSpread.lean) keep the payoff model fixed.

## One digit from each side

For a unit price $x$ use digit $k$ given by $\lfloor2^{k+1}x\rfloor\bmod2$, starting at $k=0$. The two positions can follow arbitrary predetermined schedules. [`Digit.protects_iff`](../Rati/LogicalInduction/EffectiveSpreadFeedDigit.lean) applies throughout the [bounded-loss model](LOGICAL_SPREAD.md#the-experiment).

**Bounded minimum.** Suppose one position is at most $M$ each day. Set $c=2^{-(M+1)}$. Pin the price with the deeper question at $c/2$ and keep the other in $(0,c)$. Its answer is always zero. The role of the two quotes may switch every day. [`pin_at`](../Rati/LogicalInduction/EffectiveSpreadConstraints.lean) gives the required protected market.

**Unbounded minimum.** For any mesh with $N$ cells, if $2^{k+1}\ge4N$ then every cell contains an open interval yielding the opposite of any prescribed answer to digit $k$. The [calendar lemma](../Rati/LogicalInduction/EffectiveSpreadDigit.lean) selects dates where this holds for both prices at any requested sequence of resolutions. The dates can be arbitrarily far apart.

The reader chooses one of four continuous order expressions. For a particular pair of answers, round each price by a continuous staircase whose transitions are inside the gaps for the corresponding answer. On actual inputs the approximations are exact grid points with absolute error at most $1/N$. The approximate spread takes finitely many values. Place a continuous sale-to-purchase transition in a gap between those values. Every truthful input gets an extreme order.

On selected date number $n$, $1/N\le t_n/16$ suffices for every reachable stage $k\le n$, where $t_k=2^{-(k+1)}/(k+1)$. The transition can be confined to spreads between $t_k/2$ and $t_k$. Apply the [stage argument](LOGICAL_SPREAD.md#how-two-readers-coordinate) and [skip all intervening dates](../Rati/LogicalInduction/EffectiveSpreadFeed.lean). The [proof](../Rati/LogicalInduction/EffectiveSpreadFeedAttack.lean) also works for nonbinary signals with the same gaps. Two bits can do this because the order language still has continuous access to both prices. There is no bound here on the size or slope of the expressions.

## Why separate readers can be protected

Start with $H=0$. The reference readers can select from a finite set of order lists using $b$. The copy readers can do the same using $p$. The allowed choices may depend arbitrarily on previous prices and date. The choice functions may be discontinuous everywhere. There is no common bound on the number of lists.

In each group use the [budgeted firm](../Rati/LogicalInduction/EffectiveCornerFirm.lean). On any unit-price path it can lose at most three. A uniform upper bound on its marks rules out every individual exploit in the group. Each day only finitely many accounts affect its orders. [A common Lipschitz bound](../Rati/LogicalInduction/EffectiveCornerMenu.lean) exists for the finitely many selections **at that history**, with the selections held fixed.

Quote $b=1/2+a$ and $p=1/2-c$ for $a,c\in[0,1/4]$. Give all earlier copies the reference price. For either firm let $D,T$ denote its marks in the all-zero and all-one worlds before today, with primes for closing marks. The [only other possible closing mark](../Rati/LogicalInduction/EffectiveCornerBooks.lean) is $T'-x$ for the net purchase $x$ of today's copy. Self-financing gives

$$(1/2-a)D'+(1/2-c)T'+(a+c)(T'-x)
=(1/2-a)D+(1/2+a)T.$$

Maintain a nonpositive sum of the two firms' mean marks $(D+T)/2$. Since each of the four marks is at least $-3$, none exceeds $9$. At any candidate pair the first two coefficients are at least $1/4$. Solvency in all three worlds gives $D',T'\le45$. When $a+c\ge1/4$, it also gives $T'-x\le45$.

Write $x,y$ for the two firms' net purchases of today's copy and $E$ for the new sum of means. The [ledger inequalities](../Rati/LogicalInduction/EffectiveCornerLedger.lean) give

$$x,y\le120,\qquad E\le(a+c)(x+y+120),\qquad
a+c\ge1/4\ \Longrightarrow\ x,y\ge-48.$$

The essential step is choosing a price pair with $E\le0$ **and** $x,y\ge-241$.

1. Start at $(0,0)$. Here $E\le0$.
2. If $x<-241$, increase only $c$. The first firm still sees the same $b$. Its number of shares changes by at most one on a sufficiently fine mesh. Even if the other firm changes its choice, $y\le120$ keeps $E\le0$.
3. If $y<-241$, increase only $a$ for the same reason. A common rational step works in either direction. At $a+c=1/4$ neither firm can still require a step.

[The finite walk](../Rati/LogicalInduction/EffectiveCorner.lean) does not assume joint continuity. Repeat it on the actual published histories. The two permanent marks stay at most nine and the third at most $250$. [`Menu.protects`](../Rati/LogicalInduction/EffectiveCornerReader.lean) transfers the resulting bound to every reader.

## Allowing earlier trades

Now allow any fixed $H\ge0$. Each open copy $n\le j\le n+H$ receives weight $w_{nj}=8^{j-n-H}$, and resolved copies have weight zero. For $a,c$ in the same square, set the reference price to $1/2+8^{-H}a/8$ and discount each open claim from it by $(a+c)w_{nj}/8$. Today's copy costs $1/2-8^{-H}c/8$. As before, changing just one parameter leaves the opposite group's choices fixed.

Use the weighted sum of **closing holdings** as each firm's response in the walk. Each retained weight falls by a factor of eight overnight. [The carry calculation](../Rati/LogicalInduction/EffectiveCornerHorizonBooks.lean) gives the next opening position a lower bound of $-66$ when the current closing position is at least $-512$ and the permanent marks are at most nine. This uses the availability of every pattern of failures among the unresolved copies. Losing the weight of a positive holding at settlement can be charged against the firm's top mark and reserve.

The [weighted ledger](../Rati/LogicalInduction/EffectiveCornerHorizonLedger.lean) preserves the nonpositive total mean and the closing position bound. Since each unresolved weight is at least $8^{-H}$, removing that much weight from just the copies that fail in a given world gives a valid fractional loss vector. Solvency on these vectors yields the uniform bound

$$\text{each firm's profit}\ \le\ 9+524\cdot8^H.$$

[`Horizon.Menu.protects`](../Rati/LogicalInduction/EffectiveCornerHorizon.lean) is an existence result for each common finite horizon. The constants are sufficient bounds. There is no claim of optimality. The proof gives no bound uniform in $H$.

## Where the separation stops

Finite choice after each history covers any [dialogue terminating on every answer sequence](LOGICAL_SIGNALS.md#asking-until-an-answer-is-known) about one current price. On truthful sequences alone the number of possible lists can be infinite. Two readers can then search separately for the [reduced denominators](LOGICAL_SPREAD.md#just-the-denominators). Each changes the sensitivity of its continuous order to the other quote. [`Corner.not_compatible`](../Rati/LogicalInduction/EffectiveCornerGap.lean) shows why a uniform bound on those sensitivities prevents the matching construction.

[The calendar theorem](LOGICAL_ADVANCE.md) settles the question of advance trades with no fixed finite horizon. There can be arbitrarily long positions while the count of earlier trading dates reaching unsettled copies stays bounded. If this count is unbounded, two separate readers of digit $n$ on day $n$ suffice to defeat every market. With unrestricted trading destinations the existence criteria for separate and pooled digits coincide.

The [personal horizon theorem](LOGICAL_PERSONAL.md) drops the shared calendar. Countably many personal finite horizons still allow protection. One exceptional reader who can trade arbitrarily far ahead can reverse this result.

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Two prices](LOGICAL_SPREAD.md) · [Speed of exploitation](LOGICAL_SPEED.md)
