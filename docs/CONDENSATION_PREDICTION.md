# How much does a better forecast cost?

At the one-pair crossing a gate costs about **0.21897 nats** per pair and lets a third party guess either parity with **7.95% error**. Encoding many independent pairs together gives two ways to improve that trade.

| Budget to hold fixed | Limiting result at the crossing |
| --- | --- |
| Same error as the gate | 0.160441875547 nats per pair |
| Same cost as the gate | 5.7119504011% error |
| Least possible cost | 0.064654651040 nats per pair, with best possible error 15.8955682874% |

Lean encloses [the first two numbers](../Rati/Condensation/ParityDistortionNumbers.lean) and [the least cost](../Rati/Condensation/ParityBlockNumbers.lean). The last row asks for the most accurate shared message at that cost. Other equally economical sequences can [hide every individual bit](CONDENSATION_DECISIONS.md#why-the-two-prediction-errors-agree).

**When nobody knows $p$**, choose any error fraction $0<c\le 1$. [One deterministic table per length and fraction](PARITY_ARCHIVE.md#every-fraction-of-the-noise) gives each reader mean forecast error at most $cp$ using only the public record. Its total excess is within $4.43+4\log(n+1)$ nats of $nR_p(cp)$ uniformly over noise and independent private masks. It also preserves every statistical test of the noise. For $c\le 1/2$ the constant improves to $3.43$. At gate accuracy this [saves over one eighth](PARITY_ARCHIVE.md#matching-the-gate-with-the-noise-unknown) at the crossing at length 1,000. For zero error, publishing the words reaches the optimum exactly.

## What the error means

Each source pair consists of two fair bits $X,Y$ with $\Pr(X\ne Y)=p$, where $0<p<1/2$. A single encoder sees both words. Each reader gets the shared message **and** a private record and always recovers its own word exactly. Cost is the [largest entropy excess](CONDENSATION_FRONTIERS.md#why-the-optimum-changes-shape) across the two readers and their union, divided by the number of pairs.

A forecaster gets **only the shared message**, including its information about other positions. Allow two different guesses at each position. The loss is the expected fraction of mistakes averaged over the two words. Write $R_p(t)$ for the least limiting cost at mean error at most $t$. As usual $h$ denotes binary entropy in nats.

## The curve

Set $d=(1-\sqrt{1-2p})/2$. It lies strictly between $p/2$ and $p$. The complete answer is

$$
R_p(t)=
\begin{cases}
h(p)-h(t), & 0\le t\le d,\\
h(t)-(1-p)h\!\left(\dfrac{t-p/2}{1-p}\right)-p\log 2, & d\le t\le p,\\
R_p(p), & t\ge p.
\end{cases}
$$

Here $R_p(p)$ is the [unconstrained value](CONDENSATION_BLOCKS.md#the-binary-formula). [`cost_iff`](../Rati/Condensation/ParityDistortion.lean) proves that error budget $t\ge0$ and cost budget $v$ are attainable exactly when $R_p(t)\le v$. Attainability allows arbitrarily small slack per letter at every sufficiently large length. The [curve](../Rati/Condensation/ParityDistortionShape.lean) is continuous, strictly decreasing and strictly convex on $[0,p]$. Each cost between $R_p(p)$ and $h(p)$ has a unique best error.

There are two different ways to generate a pair from a forecast.

* **Two guesses.** Up to $d$, take two fair guesses which disagree with probability $(p-2t(1-t))/(1-2t)^2$. Flip each independently with probability $t$ to generate the actual bits. Conditional on the guesses the actual bits are independent. At $d$ the required disagreement of the guesses falls to zero. See [the product construction](../Rati/Condensation/ParityDistortionProduct.lean).
* **One guess.** From $d$ to $p$, take one fair bit $B$. Given $B=b$, assign probability $1-t-p/2$ to $(b,b)$, $t-p/2$ to $(1-b,1-b)$ and $p/2$ to each disagreeing pair. This keeps the disagreement probability fixed as the target error increases. See [the table](../Rati/Condensation/ParityDistortionTable.lean). At $t=p$ the three smaller entries coincide.

These are joint laws used to design the code. The encoder starts with the actual words. Sampling independent guesses in reverse at every position would charge too much for the shared randomness. The [cover](../Rati/Condensation/BlockUpper.lean) chooses one shared word while retaining every additive test in expectation.

## Why an entropy constraint gives the same curve

For $0\le t\le p$, impose just one constraint on the common message $S$ of a length-$k$ code,

$$
\frac{H(X^k\mid S)+H(Y^k\mid S)}{2k}\le h(t).
$$

Even allowing slack tending to zero gives the same minimum $R_p(t)$. Neither a separate error cap for each reader nor a particular decision rule is needed for this lower bound. The attaining codes meet **both** entropy caps separately and both readers have a forecast making exactly $kt$ expected mistakes. Rates here are averages over positions. See [`prediction_iff_entropy`](../Rati/Condensation/ParityDistortionRefinement.lean).

To see the converse, sample a position, adjoining both prefixes and the position to $S$ to get an auxiliary $Q$. Put $m=(H(X\mid Q)+H(Y\mid Q))/2$. The mean of the first two tension coordinates is
$$
m+h(p)-H(X,Y\mid Q).
$$
The total cost per letter bounds this quantity from above. On the first branch, use $H(X,Y\mid Q)\le 2m$. On the second, the [sharp posterior inequality](../Rati/Condensation/ParityDistortionBound.lean) gives a supporting line in $m$ with equality only for the two indicated posterior tables. The same [kernel inequality](../Rati/Condensation/ParityKernelNorm.lean) handles the unconstrained optimum. A binary prediction bound completes the implication from error to entropy. The matching construction shows that these two different constraints have the same optimum. A particular message satisfying the entropy budget need not have small forecast error.

**Connection to source coding.** The classical [Gray–Wyner and tension regions](https://arxiv.org/pdf/1206.1282#page=12) give another way to read this calculation. On the diagonal of [Lei Yu's binary formula, Theorem 1 and equation (4)](https://arxiv.org/pdf/2212.14696#page=3), use $\alpha=\beta=1-h(t)/\log 2$ in bits. The inverse entropy parameters are $a=b=t$. The change of region is $2t(1-t)=p$. For $t\le p$, convert the common rate to nats and add $h(t)-\log 2$ to get the excess here. This is a comparison with that result. The Lean proof works directly with finite records, exact recovery and their entropy costs.

## A price per mistake

Suppose a mistake costs $w\ge0$ nats, so the objective is $R_p(t)+wt$. Put $u=(e^w-1)/(e^w+1)$. The optimal target in $[0,p]$ has the closed form

$$
1-2t=\max\left\{1-2p,\ u,\ \frac{2u(1-p)}{p+\sqrt{p^2+4u^2(1-p)}}\right\}.
$$

The square-root term solves $u x^2+p x=u(1-p)$ for $x\ge0$. The [rule](../Rati/Condensation/ParityDistortionRule.lean) varies continuously with the price. For $w>0$ every optimal choice of budgets has this same error. At zero price it chooses the most accurate point on the flat part.

* Up to $w_0=\log((2-3p)/(1-p))$ the best target stays at $p$.
* Next the square-root term wins. The price of lowering $t$ is $\log\frac{t(1-t-p/2)}{(1-t)(t-p/2)}$.
* At $w_1=\log((1-d)/d)$ the error is $d$. For larger prices $t=1/(1+e^w)$.

The [two slopes agree](../Rati/Condensation/ParityDistortionSplit.lean) at $d$. There is a corner at $p$. The price $w_0$ gives the [sharp linear bound](../Rati/Condensation/ParityDistortionPrice.lean) $R_p(t)>R_p(p)+w_0(p-t)$ for $0\le t<p$.

## Finite lengths and masks

At $t=0$ sharing both words meets the bound exactly at every length. For $0<t\le p$ the [finite construction](../Rati/Condensation/ParityDistortionCode.lean) has total cost at most
$$
kR_p(t)+16\log(k+1)+1+\log\log(1+4^k).
$$
The overhead is paid once per word. Both forecasts and both entropy guarantees use the same label. [`Code.masked`](../Rati/Condensation/ParityDistortionRefinement.lean) carries this guarantee to any two independent finite private masks, including whole mask words. The code then recovers the masks too.

**Every positive error budget leaves a strict gap at each fixed positive length.** [`uniform_gap`](../Rati/Condensation/ParityDistortionWords.lean) puts the positive margin before all choices of private masks, extensions, message alphabets and forecasts. The result allows any finer reports that retain the original words without increasing mutual information. The proof has two steps.

1. If a shared label varies within a reader's observation class, [occasionally changing its value](../Rati/Condensation/StrictDecision.lean) improves the mean information bound by a term of order $-\varepsilon\log\varepsilon$. Every fixed decision loss changes by only order $\varepsilon$.
2. [Choose a deterministic forecast on each source fibre](../Rati/Condensation/DecisionGap.lean) by minimizing a sum of conditional surprisals and a priced decision loss. There are only finitely many such forecasts on the original words. A common strict margin persists when both observations are refined.

Consequently [`improve_family`](../Rati/Condensation/ParityDistortionDominance.lean) allows a **single** lower error and lower cost per pair for all sufficiently long words, compared with **every** short code meeting a fixed positive mean error budget. The new error is met separately for both readers. The old budget concerns their average. For optimal one-pair records [`dominates` and `optimal_floor`](../Rati/Condensation/ParityDistortionDominance.lean) beat even the better reader on every optimum, including both kinds at the tie.

In the one-pair comparison there is also a direct answer for the **first** improvement. [Two pairs suffice](CONDENSATION_TWO.md) for every $0<p<1/2$ with the same binary mask law on both sides. The two-pair code uses at most five labels.

The general strict margin is existential. These results do not give the exact constrained minimum at an arbitrary finite length. They also leave open the one-pair cost of a general prediction budget, and which forecasts occur along sequences of exact finite compression minimizers. The [worked examples](../examples/Condensation.lean) are in `CondensationExamples.ParityWords`.
