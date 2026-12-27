# Why any fixed information loss changes the price

Suppose an observer can pick **any two** positions in a long sequence of independent noisy pairs. One public message has to give exactly two independent copies of a prescribed experiment about those positions. The observer can also use the rest of the message to make decisions about them. It must add no information beyond those two copies.

* Give the observer the [distinguished bit](CONDENSATION_EXPERIMENTS.md#the-parity-result) $B$ at each chosen position. The extra total price above $nR$ grows like $\sqrt n$.
* Erase that bit with probability $10^{-6}$ independently at each chosen position. The price now grows like $\log n$ above $nR$.
* Hide both positions completely. The extra price still grows like $\log n$.

The erasure probability in the second example is fixed as $n$ grows. These are statements about order of growth. They give no assurance that erasure helps at a particular length. [The full table](CONDENSATION_PRICES.md) also covers readouts the bit cannot simulate.

## The theorem

The source is $n$ fair binary pairs $Z_i=(X_i,Y_i)$ with disagreement probability $0<p<1/2$, independent across $i$. Write $\mu$ for the one-pair law and $R$ for the [limiting excess in nats per pair](CONDENSATION_BLOCKS.md#the-binary-formula). Fix a finite channel $K=G\circ B$ such that $K$ cannot simulate $B$. For **every** $1\le k\le n$ the extra total price of [exact observations through order $k$](CONDENSATION_EXACT.md#the-quantifiers) is

$$
\Theta_{p,K}\!\left(k\log(en/k)\right).
$$

[`exact_strict_price`](../Rati/Condensation/ParityStrictPrice.lean) supplies an actual code for the upper bound and bounds every code from below. The same file proves `exact_strict_price_on` for information-preserving refinements, `exact_masks_strict_price` for arbitrary finite independent masks, and `Order.silent_price` when the whole message is independent of every selected subword. The constants are chosen before both lengths and both mask laws. The [converse](CONDENSATION_HIDDEN.md) and the construction below share the scale $n\omega(t)$ with $t=k/n$ and $\omega(t)=t(1-\log t)$.

For comparison, [all readouts equivalent to $B$](CONDENSATION_SINGLE.md) cost order $1+\log n$ for $k=1$ and order $\sqrt{nk}$ from $k=2$ onward. For $k=o(n)$ with $k\ge2$, the ratio of the two scales tends to zero. When $k$ is proportional to $n$, both scales are linear.

## Which letters can pay for an adjustment?

At a fixed output $y$ put $a_y=\min_b G(y\mid b)$. Under a fair input the following masses reproduce the [full joint distribution of the state and the output](../Rati/Condensation/ParityOverlapChannel.lean).

| Private mark at output $y$ | Mass | Law of the state |
| --- | ---: | --- |
| Hidden | $a_y$ | $\mu$ |
| Fixed at $b$ | $(G(y\mid b)-a_y)/2$ | $P_b$ |

Here $P_b$ is the posterior of $Z$ given $B=b$. It puts mass $1-3p/2$ on $(b,b)$ and $p/2$ on each other cell. Its divergence from $\mu$ is $M=I(X;Y)+R$. The mean share of **hidden agreements** is

$$
\gamma=(1-p)\sum_y a_y.
$$

If $\gamma=0$, the two rows of $G$ have disjoint supports and the output determines the bit. Thus $\gamma>0$ for every strict readout. For erasure probability $\varepsilon$ this gives $\gamma=(1-p)\varepsilon$. For a flip probability $\varepsilon\le1/2$ it gives $\gamma=2(1-p)\varepsilon$.

[`Marked.present`](../Rati/Condensation/MarkedChannel.lean) restricts the public alphabet to positive-probability outputs and samples each private mark using a common finite tape law. At the end an injection restores the original output names, including channels with unused symbols.

## How a count replaces a likelihood fluctuation

Let $m$ count the hidden agreements in a word and let $L$ be the sum of $\log(P_b(Z_i)/\mu(Z_i))$ on the fixed letters. Put

$$
q=\frac{1-3p/2}{1-p},\quad
J(q)=q\log(2q)+(1-q)\log(2(1-q)),\quad
s=\log\frac{q}{1-q}>0 .
$$

Conditional on agreement, a correct forecast is favored with probability $q$ under $P_b$. Both $P_b$ and $\mu$ have disagreement probability $p$, and $(1-p)J(q)=M$.

First [trim the public words](../Rati/Condensation/TrimMean.lean) to retain enough expected hidden agreements. Inside each retained word [trim the joint law of private marks and states](../Rati/Condensation/ParityOverlapWindow.lean) to ensure

$$
m\ge \gamma n/4,\qquad
|L+mJ(q)-nM|\le D n \sqrt{\omega(t)}.
$$

Each trim keeps mass $1-t$ and after normalization preserves every marginal through order $k$. The inner trim uses three additive tests, one for $m$ and two for the centered log likelihood. [`balance_scores`](../Rati/Condensation/TrimScores.lean) gives a single weight satisfying all the tests. We use this construction for sufficiently small $t$.

Predict the fixed bit on fixed letters. Start with fair independent forecasts on hidden ones. On the hidden agreements impose exactly

$$
j=\left\lceil mq+\frac{nM-L-mJ(q)}s\right\rceil
$$

correct forecasts. For small enough $t$, $0<j<m$. The conditional density of this layer relative to the fair forecasts is $2^m/\binom mj$ on the layer and zero elsewhere. It averages to one for each retained state and mark word. The resulting gain $L+mJ(q)+(j-mq)s$ lies between $nM$ and $nM+s$. [The count bound](../Rati/Condensation/ShellShift.lean) gives

$$
L+\log\frac{2^m}{\binom mj}
\le nM+s+\log(m+1)+\frac{(j-mq)^2}{mq(1-q)}.
$$

This is the key saving. The count absorbs the fluctuation in the linear term. The remainder is quadratic in the shift and costs only $O_{p,K}(n\omega(t))$ because $m$ is proportional to $n$. The bound includes rounding and the normalization of the trim.

## Why both readers can use the forecasts

For any individual position, let $\ell$ be the log likelihood of its state under the posterior indexed by its forecast, relative to $\mu$. On an agreement the [letter identity](../Rati/Condensation/ParityOverlapLetter.lean) is

$$
\ell+s\,\mathbf 1_{\{\text{reader's forecast is wrong}\}}=\log(2q).
$$

On a disagreement $\ell=0$. The hidden forecast there [stays fair](../Rati/Condensation/ParityOverlapCount.lean) after conditioning on the count. For fixed marks the two disagreement orientations have equal probability in the preserved one-letter marginals. Sum the identity, use $\sum_i\ell_i\ge nM$, and average over the trimmed word and the forecasts. For **each** reader separately,

$$
s\,\mathbb E[\text{mistakes}]
\le n[(1-p)\log(2q)+ps/2-M]=snp.
$$

[`Chosen.loss`](../Rati/Condensation/ParityOverlapLoss.lean) bounds the conditional loss by a sum of letter scores. [`Marked.forecasts`](../Rati/Condensation/MarkedForecast.lean) integrates that bound using just singleton tests.

## What actually becomes public?

A row of the message specifies a public label word. The state law in that row has the prescribed product marginals through order $k$. Nothing requires those marginals to survive after revealing a private forecast. This distinction permits the count adjustment.

1. [Split the forecasts into lists](../Rati/Condensation/ForecastList.lean) of size at most $\binom nk 4^k+3$. Match the state tests and the two mean losses in each list. The mean over lists stays unchanged pointwise. Each list defines one row. Its conditional entropy for each reader is at most $nh(p)$ plus the log of the list size, by conditioning on the list index and using the [word prediction inequality](../Rati/Condensation/WordPrediction.lean).
2. [Split the public rows into short lists](../Rati/Condensation/LabelSample.lean) preserving label moments, then sample whole lists. The likelihood ceiling bounds the entropy of this index by $nM+O_{p,K}(n\omega(t))$. The full state marginal has a small sampling error with all low-order moments zero.
3. [Correct in the reserve](../Rati/Condensation/LabelReserve.lean). The two trims left mass $1-(1-t)^2\le2t$. Its share can depend on the public word. The mean density bound inside each word leaves room for the centered correction. The source law is now exact on **all** $n$ positions. The reserve can afford to give the full label word and charge both readers the full binary word length.
4. [Check the resulting observation](../Rati/Condensation/LabelRows.lean). For a selected tuple, conditioning on the whole message gives exactly the posterior from the selected labels. Their joint law with the selected states gives the required channel. The [price calculation](../Rati/Condensation/LabelPrice.lean) charges for the entire message and both private descriptions.

For larger $t$ the [square-root construction](CONDENSATION_ROOT.md) fits within a fixed multiple of the same budget. [`Overlap.upper`](../Rati/Condensation/ParityOverlapPrice.lean) joins the ranges. To check the result run `lake build Rati.Condensation.ParityStrictPrice`. The [worked examples](../examples/Condensation.lean) include changing masks and exact silence.
