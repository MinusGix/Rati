# From one inspected pair to two

There is a sharp change in price when a public observer can bet on two positions together.

Take $n$ independent fair bit pairs with disagreement probability $0<p<1/2$. Let $R$ be the [limiting excess per pair](CONDENSATION_BLOCKS.md#the-binary-formula), in nats. The distinguished public bit $B$ is fair. Given $B=b$, the posterior puts $1-3p/2$ on $(b,b)$ and $p/2$ on the other three cells.

Ask for **one** public message. At each of the $n$ positions it must give exactly the experiment $B$. An observer with the corresponding label must be able to simulate the entire message as an observation of that pair, for every assignment of the two bits. With inspection size $k$ require [the same condition for product experiments](CONDENSATION_EXACT.md#the-quantifiers) on every tuple of at most $k$ distinct positions.

## The complete order for the bit

Write $\Delta$ for the total excess above $nR$. Put

$$
F(n,k)=
\begin{cases}
1+\log n & k=1,\\
\sqrt{nk} & 2\le k\le n.
\end{cases}
$$

For each fixed $p$ there are positive constants $c,C$ such that for **all** $1\le k\le n$,

* every exact encoding of $B$ has $\Delta\ge c F(n,k)$,
* some finite randomized encoding has $\Delta\le C F(n,k)$.

Even [dropping every requirement on public observations](CONDENSATION_LENGTH.md) leaves the order $1+\log n$ from the first line. So the jump at two positions persists if the starting point is the unrestricted optimum.

The constants work for all finite independent private masks, even if both laws change with $n$. More generally the upper bound holds for every fixed randomized readout $K$ of the bit, with $C$ allowed to depend on $K$. The matching lower bound here holds for any $K$ having the same decision sets as $B$. A [strict readout](CONDENSATION_OVERLAP.md) keeps the logarithmic order for every fixed $k$, with sharp order $k\log(en/k)$ as $k$ grows.

[`exact_finite_price` and `exact_masks_finite_price`](../Rati/Condensation/ParityFinitePrice.lean) use the [per-pair scale](../Rati/Condensation/ParityOrderScale.lean) $F(n,k)/n$. This gives the order of the optimum. The constants and exact minimum at a specified length remain separate questions.

The [square-root proof](CONDENSATION_ROOT.md) uses second moments, which a singleton view leaves free. Here is how to use that freedom.

## The likelihood of one message

Write $\mu$ for the prior and $P_b$ for the two posteriors. Set $M=D(P_b\Vert\mu)=\log 2-h(p)+R$, independent of $b$. For a realized message $s$ let $\alpha=\Pr(S=s)$ and $Q$ be the conditional law of the whole state word. Equality of the one-position experiments [forces each marginal](../Rati/Condensation/ParityOrderRoot.lean) to be a $P_{b_i}$. Write $P$ for their product. For

$$
W=\log(P/\mu^{\otimes n})-nM
$$

both $\mathbb E_Q W$ and $\mathbb E_P W$ vanish, since $W$ is a sum of letter scores. Now $\alpha Q\le\mu^{\otimes n}$ pointwise. Testing against $(1+W)_+$ gives

$$
\alpha e^{nM}\le \mathbb E_P[(1+W)_+e^{-W}].
$$

[`Agree.tilt`](../Rati/Condensation/PeakCharge.lean) uses only first moments. The right side is small because its integrand is concentrated near zero, while the spread of $W$ grows as $\sqrt n$.

### An elementary bound near the mean

The proof works for independent centered scores $f_i$ in a fixed interval $[-D,A]$ with $A>0$, uniformly bounded variance, and a fixed positive mass at $A$. Set $W=\sum_i f_i$, $W_{-i}=W-f_i$ and

$$
G(y)=-\exp(-\max\{-1-A,y\}/2).
$$

This bounded function is increasing. By centering and independence,

$$
\mathbb E[WG(W)]=
\sum_i\mathbb E[f_i(G(W)-G(W_{-i}))].
$$

Every term inside the sum is nonnegative. Condition on all letters except $i$ and keep just the contribution at $f_i=A$. Whenever $W\ge-1$, the jump from $G(W_{-i})$ to $G(W_{-i}+A)$ is at least a fixed positive multiple of $(1+W)_+e^{-W}$. This follows from $-1-A\le W_{-i}\le W+D$ and $1+W\le2e^{W/2}$.

Consequently the right side dominates a constant times $n\,\mathbb E[(1+W)_+e^{-W}]$. Cauchy–Schwarz bounds the left side by $O(\sqrt n)$. [`peak_small`](../Rati/Condensation/PeakSum.lean) gives the finite estimate. In parity the peak is attained at the favored agreement.

Thus [each message](../Rati/Condensation/ParityOrderLog.lean) satisfies

$$
-\log\Pr(S=s)\ge nM+\tfrac12\log n-O_p(1).
$$

Average and apply the [supporting inequality](../Rati/Condensation/ParityOrderSupport.lean). With $w>1/2$ as in the [finite converse](CONDENSATION_ORDER.md#what-a-named-position-costs), this gives $\Delta\ge (2w-1)\log n/(4w)-O_p(1)$. For the finitely many shorter words, the [uniform gap under refinements](../Rati/Condensation/BlockGap.lean) supplies a strictly positive lower bound.

## Buying exact singletons for logarithmic cost

Separate each pair into its agreement indicator and the orientation of its first bit relative to a hidden bit $b_i$. Under the prior the orientation is fair, independently of the indicator. Under $P_{b_i}$ the probability of agreement is still $\gamma=1-p$. On agreement the chance that the first bit equals $b_i$ becomes

$$
q=\frac{1-3p/2}{1-p}>\frac12.
$$

On disagreement the orientation stays fair. Define $J(q)=q\log(2q)+(1-q)\log(2(1-q))$. Then $M=\gamma J(q)$ and $J'(q)=\log(q/(1-q))$.

### Allocate the successes across words

Draw the agreement pattern from its exact iid law. Suppose it has $m$ agreements. For a typical count choose a uniform subset of the agreements of size

$$
l=\left\lfloor mq+8-(m-n\gamma)\frac{J(q)}{J'(q)}\right\rfloor.
$$

Favor $b_i$ exactly on this subset and use independent fair orientations at disagreements. The [typical window](../Rati/Condensation/ShellWindow.lean) is $|m-n\gamma|\le 3\sqrt{2n(1+\log n)}$. Outside it use fair orientations everywhere. For all sufficiently large $n$, the [quota](../Rati/Condensation/ShellTarget.lean) lies strictly between zero and $m$ inside the window.

Two properties of this rule matter.

1. **Information.** Given the agreement pattern, the density of the chosen layer relative to fair orientations is $2^m/\binom ml$. A [binomial mode estimate](../Rati/Condensation/ShellMode.lean) gives
   $$
   \log\frac{2^m}{\binom ml}
   \le \log(m+1)+mJ(q)+(l-mq)J'(q)+\frac{(l-mq)^2}{mq(1-q)}.
   $$
   The choice of $l$ cancels the first-order fluctuation in $m$. The two linear terms together are at most $nM+8J'(q)$, and the quadratic term is $O_p(1+\log n)$. The [density bound](../Rati/Condensation/ShellPrice.lean) holds word by word.
2. **Exact marginals.** The mean of $m-n\gamma$ vanishes. The constant eight covers rounding and the exceptional patterns, whose probability is at most $2/n^2$. Thus the [expected count](../Rati/Condensation/ShellMean.lean) of favored agreements is at least $n\gamma q$. [Mixing with fair orientations](../Rati/Condensation/ShellBalance.lean) brings the expectation to exactly $n\gamma q$. The rule is invariant under joint permutation of the positions. [Every position](../Rati/Condensation/ShellLetter.lean) therefore has the requested marginal.

Finally average over fair independent hidden bits $b_i$. For **each fixed state word** this simply runs through the fair orientations. The chosen density integrates to one at its agreement pattern, so the full source word has exactly its original iid law. [`Counts.capped`](../Rati/Condensation/ParityShellBound.lean) combines these properties.

### From word laws to one public message

One cannot simply publish the hidden word at full price. [`Capped.design`](../Rati/Condensation/Capped.lean) samples short tables and reserves a fraction $1/n$ of the original product mixture. The sample preserves the tested moments, so its error has zero such moments. A bounded [correction in the reserve](../Rati/Condensation/LiftDecomposition.lean) restores every state probability. The log of the density cap pays for the sample, and the remaining costs are $O(1+\log n)$ for singletons.

[`Mixture.capped_codes`](../Rati/Condensation/CappedCode.lean) transfers this argument to every finite randomized readout. [`log_of_bit`](../Rati/Condensation/ParityLogCode.lean) covers the remaining short lengths by increasing the constant. This proof is existential. It does not bound the computational cost of finding the tables.

## Checking the result

Run `lake build Rati.Condensation.ParityFinitePrice examples.CondensationAudit`. The [examples](../examples/Condensation.lean) state both scales without auxiliary constants from the proof.
