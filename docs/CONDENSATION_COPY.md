# What one free pair tells us

Both readers know the same word $X_1,\ldots,X_n$ of iid letters of law $\mu$. At each inspected position $i$ show $(X_i,Y_i)$. Could we make the second track look exactly like an independent copy **on every choice of two positions** for free?

For **any finite law with real probabilities**, a single successful pair test at any positive word length gives arbitrarily high inspection orders. Each fixed order works at every sufficiently large length. If any letter probability is transcendental, [one inspection is the exact cutoff](CONDENSATION_FRACTION.md#what-two-inspections-already-force) from length two onwards. The same deterministic map must pass every test at the chosen length and order. At a new length or order we may use a different map.

In fact, [one pair already gives a positive fraction](CONDENSATION_FRACTION.md) for every finite shared law. A single constant $L$ works for all lengths and orders with $n\ge Lr$ and $r\ge1$. For a bit the [polynomial test](CONDENSATION_BITS.md) classifies all biases $p$.

* Every bias works for single positions as soon as $n\ge 2$. Shift the word one place.
* No rational bias other than $1/2$ works for pairs. No transcendental bias works either.
* $p=1/\sqrt{2}$ works. A rule on six inputs gives a pair on 49 positions. It also gives every order $2^d$ for $n\ge 4(6^d+1)^2$. A [different construction](CONDENSATION_RATE.md) gives every order $k$ from $n\ge Lk$ for an absolute constant $L$. For a fair bit one can take $L=6$.
* A [quartic bias](CONDENSATION_CONSENSUS.md) between $0.328$ and $0.329$ works through a positive fraction even though no finite word supplies any nontrivial uniform draw.

See the [examples](../examples/Condensation.lean) in `CondensationExamples.Words`, [SquareCopy](../Rati/Condensation/SquareCopy.lean) and the [rational obstruction and fair construction](CONDENSATION_ZERO.md). All these free tests include simulation of the whole public message about the inspected states. [Independent finite private masks](../Rati/Condensation/ZeroRefinement.lean) leave the literal zero test unchanged.

[Changing the label law](CONDENSATION_ROWS.md) can break the implication from pairs to unbounded order. On one source all [positive integer cutoffs](CONDENSATION_ORDERS.md) occur. What survives for any channel is extension in length. A literal zero code on $m$ letters through a positive order gives the same order at every $n\ge4m^2$.

## A local test for a simultaneous problem

More generally ask for iid labels of another law $\kappa$ on the second track, independent of the inspected letters. [`Supplies`](../Rati/Condensation/SharedTags.lean) means a deterministic map from $n$ letters to $n$ labels passes all the tests through a given order. The [zero cost reduction](CONDENSATION_ZERO.md#the-common-word-is-the-only-source-of-free-randomness) makes this the exact question for the channel `withTag μ id κ`.

Call $f$ an **isolated draw of order $r$** if it takes $m$ iid letters, outputs law $\kappa$, and keeps that law on fixing any $r$ or fewer of its inputs. The following are [equivalent](../Rati/Condensation/SupplyOrder.lean).

1. Some positive length works at inspection order $r+1$.
2. There is one isolated draw of order $r$ on some number $m$ of inputs.
3. Every sufficiently large length works at inspection order $r+1$.

For the forward step, [fix the first letter and keep its label](../Rati/Condensation/DrawSupply.lean). The other $n-1$ letters are the inputs of the draw.

Conversely, [put the positions in a finite plane](../Rati/Condensation/InputLines.lean). Give position $(x,y)$ the line through it of slope $x$. Parallel lines through different points in the same column are distinct. Each pair of assigned lines shares at most one point. At each position use $m$ **other** points of its line as inputs. A prime field of size just above $\sqrt n$ has room for $n$ points including $m+1$ full columns when $n\ge 4(m+1)^2$.

On inspecting $r+1$ positions, at most $r$ of the inputs to any one draw can occur elsewhere in the test. Average the draw over its remaining inputs. By isolation its output has exactly the required law whatever the shared inputs were. [Repeat this averaging](../Rati/Condensation/JointDraws.lean) for the other draws to get the product law. [SpreadDraws](../Rati/Condensation/SpreadDraws.lean) verifies the overlap count including the inspected letters themselves.

## Why two positions suffice for copying

Run disjoint inner draws of order $r$, then an outer draw of order $s$ on their outputs. The [resulting draw](../Rati/Condensation/DrawCompose.lean) has order at least

$$
(r+1)(s+1)-1.
$$

Indeed, fixing fewer than $(r+1)(s+1)$ raw letters disturbs at most $s$ inner blocks. The outer draw tolerates fixing all of those outputs. For a copy, input and output laws agree. Thus an order-one draw on $m$ inputs can be nested $d$ times to tolerate $2^d-1$ fixed letters on $m^d$ inputs. Apply the plane construction. This proves [`copy_orders_iff`](../Rati/Condensation/CopyOrders.lean).

There are two useful stronger readings.

* [`copy_universal_iff`](../Rati/Condensation/RepeatOrders.lean) says the same pair test suffices for **every** label that can be drawn deterministically from some fixed block of shared letters. Make enough copies for each label and apply its sampling rule.
* For any two readers with a common letter $J$ and independent reports given $J$, suppose the law of $J$ passes the copy pair test. Then *any* requested experiment that is free for one inspection at some length is free through arbitrarily high orders. [`ExactCode.repeat_order`](../Rati/Condensation/RepeatOrders.lean) replays the single inspection using a fresh block of copies.

For a nontrivial [rational shared law](CONDENSATION_RATIONAL.md), the [pair test](../Rati/Condensation/RationalPair.lean) is equivalent to the ability to draw **some** uniform label of size greater than one from a finite word. In that case even a positive fraction is possible.

## Why transcendental biases fail

An order-$k$ free code on a word of length $n$ gives an [event on $n-1$ letters](../Rati/Condensation/RowEvent.lean) for each transition probability $q$ of the target. Its probability stays $q$ after fixing up to $k-1$ letters. For a bit source let $P(t)$ be the probability of that same event at bias $t$. It is an integer polynomial of degree at most $n-1$, with $P(0)\in\{0,1\}$.

At the actual bias $p$ we have

$$
(X-p)^k\mid P(X)-q .
$$

To see this, expand the product measure at $p$. Each term of degree less than $k$ in the perturbation tests at most $k-1$ coordinates against the centered event. Every such average vanishes. The [formal expansion](../Rati/Condensation/FlatExpansion.lean) works along any affine line from a point mass in a finite probability simplex.

For $0<q<1$, the endpoint forces $P$ to be nonconstant. If $k\ge2$, $P'$ has $p$ as a root of multiplicity at least $k-1$, so $p$ is algebraic. If $p$ has degree $D$ over $\mathbb Q$, its [minimal polynomial to power $k-1$ divides $P'$](../Rati/Condensation/FlatDegree.lean). Consequently

$$
n\ge 2+(k-1)D.
$$

For rational $q$, apply the argument directly to $P-q$ to get $n\ge 1+kD$, even at order one. [LineDegree](../Rati/Condensation/LineDegree.lean) allows other coefficient fields as well. For a shared transcendental bit, [`transcendental_bit_iff`](../Rati/Condensation/BitDegree.lean) says that **any** experiment free through pairs already works on the entire word.

## The six-input rule

Suppose $p^2=1/2$. With six independent inputs $a,b,c,d,e,f$ of bias $p$, set

$$
A=a\land b,\qquad L=d\land(c\oplus A),\qquad M=d\lor\neg A.
$$

For $(e,f)=00$ output $L$, for $11$ output $\neg L$, and otherwise output $M$.

Why does it work? Given the first four bits, the chance of output one is
$\tfrac12+(2p-1)(M-L)$, identifying bits with numbers. The difference $M-L$ indicates that $A=c\land d$. Both sides are independent fair bits. Fix any one of the first four inputs and the other side remains independent and fair. This gives output probability $p$. For either of the last two inputs use $\Pr(L)=p/2$ and $\Pr(M)=(1+p)/2$. Fixing that input to zero or one again gives $p$.

Lean [checks all twelve cases in the kernel](../Rati/Condensation/SquareSix.lean). The [checker](../Rati/Condensation/QuadraticDraw.lean) tallies word weights as integer pairs in the basis $1,z$ for odds $z=p/(1-p)$ satisfying $z^2=2z+1$. The $7\times 7$ plane supplies exactly six other positions on each line.

The [short-seed construction](CONDENSATION_RATE.md) proves a positive fraction for this same bias. [A converse](../Rati/Condensation/TagVolume.lean) rules out pairs below six positions. For any sequence of achievable orders with $r/n\to x$ and $n\to\infty$, [`square_limit_bound`](../Rati/Condensation/SquareLimit.lean) gives $x<0.220055728876719106$. The best fraction and the shortest successful rule remain open here.
